"""Build the static, annotated Letter from the original manuscript. No network access."""
from argparse import ArgumentParser
from hashlib import sha256
from html import escape
from pathlib import Path
import io
import json
import re
import subprocess as sp

from annotations import CONTENTS, NOTES

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PAPER = ROOT / "paper"
TEX = (PAPER / "gravity.tex").read_text(encoding="utf-8")
BIB = (PAPER / "gravity.bib").read_text(encoding="utf-8")
MARKER = "ZZZENDPASSAGEZZZ"
ALT = {
    "boundary": "On log axes, the lower limit falls as the peak clock gradient rises. All 1,604 models lie above the excluded region. A vertical dashed line marks a peak of one.",
    "profiles": "The example star crosses the unit clock slope twice. The three regular sequences shown in gray approach unity from below.",
}


def ensure(ok, reason):
    if not ok:
        raise ValueError(reason)


def pandoc(content, source, target, *options):
    r = sp.run(["pandoc", "-f", source, "-t", target, "--wrap=none", *options],
               input=content, capture_output=True, text=True, encoding="utf-8", check=True)
    ensure(not r.stderr.strip(), r.stderr)
    return r.stdout


def passages():
    """Split only at the abstract, blank lines, numbered displays and figures."""
    body = TEX.split(r"\maketitle")[1].split(r"\bibliography")[0]
    body = re.sub(r"\\begin\{(equation|align|figure)\}.*?\\end\{\1\}",
                  lambda m: "\n\n" + m.group(0) + "\n\n", body, flags=re.S)
    blocks = [TEX.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0].strip()]
    blocks.extend(s.strip() for s in re.split(r"\n\s*\n", body.strip()) if s.strip())
    ensure(len(blocks) == len(NOTES), "Review annotations after a change of structure.")
    mapping, eq, fig, p = {}, 0, 0, 0
    content = []
    pos = 0
    for i, original in enumerate(blocks):
        start = TEX.index(original, pos)
        pos = start + len(original)
        before = TEX.count("\n", 0, start) + 1
        after = TEX.count("\n", 0, pos) + 1
        passage, filename = original, ""
        if i == 0:
            anchor, label = "abstract", "Abstract"
        elif original.startswith((r"\begin{equation}", r"\begin{align}")):
            eq += 1
            anchor, label = f"eq-{eq}", f"Eq. ({eq})"
        elif original.startswith(r"\begin{figure}"):
            fig += 1
            passage = re.search(r"\\caption\{(.*)\}\s*\\label", original, re.S)[1]
            filename = re.search(r"figures/([a-z]+)\.pdf", original)[1]
            anchor, label = f"fig-{fig}", f"Figure {fig}"
        else:
            p += 1
            anchor, label = f"p-{p}", f"Passage {p}"
        for tag in re.findall(r"\\label\{(.*?)\}", original):
            ensure(tag not in mapping, f"Duplicate label {tag}")
            mapping[tag] = anchor
        if original.startswith(r"\emph{"):
            ensure(CONTENTS[i].rstrip(".") == original[6:].split("---")[0].rstrip("."),
                   "A section heading has changed.")
        page = 1 if i <= 13 else 2 if i <= 38 else 3 if i <= 59 else 4
        title, note, view, lean, appendix = NOTES[i]
        content.append(dict(id=anchor, label=label, page=page, src=original,
                            lines=[before, after], title=title, note=note, view=view, lean=lean,
                            appendix=appendix, passage=passage, figure=filename))
    ensure((eq, fig, p) == (21, 2, 45), "Expected all numbered displays, figures and paragraphs.")
    return content, mapping


def bibliography(cited):
    records = {r["id"]: r for r in json.loads(pandoc(BIB, "biblatex", "csljson"))}
    links = dict(re.findall(r"@\w+\{(\w+),[^\n]*?\\href\{(https:[^}]+)\}", BIB))
    ensure(len(cited) == 22 and set(records) == set(cited), "Check the bibliography.")
    rows = []
    for i, key in enumerate(cited, 1):
        r = records[key]
        authors = []
        for a in r["author"]:
            name = a.get("literal") or " ".join(x for x in (
                a.get("given"), a.get("dropping-particle"), a.get("family")) if x)
            if name == "others":
                name = "et al."
            authors.append(name)
        year = r["issued"].get("date-parts") or [["accessed 2026"]]
        where = " ".join(filter(None, (r.get("container-title") or r.get("publisher"),
                                       r.get("volume"), r.get("page", "").replace("-", "–"))))
        url = ("https://doi.org/" + r["DOI"] if "DOI" in r else
               "Verification.pdf" if key == "SM" else r.get("URL") or links[key])
        ensure(url.startswith("https://") or url == "Verification.pdf", url)
        correction = ""
        if key == "Hinderer2008":
            ensure(links[key].startswith("https://doi.org/10.1088/"), "Missing erratum.")
            correction = (f'. <a href="{escape(links[key])}" rel="noopener noreferrer" '
                          'target="_blank">Erratum, Astrophys. J. 697, 964 (2009)</a>')
        rows.append(f'<li id="ref-{i}"><span>{escape(", ".join(authors))} ({year[0][0]}).</span> '
                    f'<a href="{escape(url)}" rel="noopener noreferrer" target="_blank">{escape(r["title"])}</a>'
                    + (f'. <span>{escape(where)}</span>' if where else "") + correction + "</li>")
    return "\n".join(rows)


def figures():
    """Render the two unchanged single-page PDF plots at high pixel density."""
    import pypdfium2
    for name in ALT:
        with pypdfium2.PdfDocument(PAPER / "figures" / (name + ".pdf")) as pdf:
            ensure(len(pdf) == 1, "Expected a single plot.")
            page = pdf[0]
            bitmap = page.render(scale=6)
            stream = io.BytesIO()
            bitmap.to_pil().save(stream, "PNG", optimize=True)
            yield HERE / (name + ".png"), stream.getvalue()


def read_edition():
    content, mapping = passages()
    # Pandoc parses the same macros as the Letter. Normalize the old font switch for texmath.
    preamble = TEX.split(r"\begin{document}")[0]
    body = ("\n\n" + MARKER + "\n\n").join(b["passage"] for b in content)
    doc = preamble + "\n\\begin{document}\n" + body + "\n\\end{document}\n"
    converted = pandoc(doc.replace(r"\rm max", r"\mathrm{max}").replace(r"\rm N", r"\mathrm{N}"), "latex", "html5",
                       "--math-method=mathml")
    ensure('class="math ' not in converted and converted.count('<math display="block"') == 21,
           "Conversion of an equation failed.")
    ensure(converted.count('<math display="inline"') == body.count("$") // 2,
           "Check inline math conversion.")
    out = converted.strip().split(f"<p>{MARKER}</p>")
    ensure(len(out) == len(content), "Pandoc merged or dropped a passage.")
    cited = []

    def cite(match):
        links = []
        for key in match[1].split():
            if key not in cited:
                cited.append(key)
            n = cited.index(key) + 1
            links.append(f'<a href="#ref-{n}" aria-label="Reference {n}">{n}</a>')
        return '<span class="cite">[' + ", ".join(links) + ']</span>'

    def xref(match):
        dest = mapping[match[1]]
        return f'<a class="crossref" href="#{dest}">{dest.split("-")[-1]}</a>'

    cards, options = [], []
    for i, (item, raw) in enumerate(zip(content, out, strict=True)):
        uid = item["id"]
        block = re.sub(r'<span class="citation" data-cites="([^"]+)">.*?</span>',
                       cite, raw.strip())
        block = re.sub(r'<a href="#(?:eq|fig):[^"]+" [^>]*data-reference="([^"]+)">.*?</a>',
                       xref, block)
        ensure("data-reference" not in block and "data-cites" not in block, "A reference was lost.")
        ensure(block.startswith("<p>") and block.endswith("</p>"), "Unrecognized passage " + uid)
        block = block[3:-4]
        # Browsers treat a TeX grouped thousands separator as punctuation by default.
        block = re.sub(r"<mn>(\d)</mn><mo>,</mo><mn>(\d{3})</mn>", r"<mn>\1,\2</mn>", block)
        block = block.replace("</mfrac><mfrac>", '</mfrac><mspace width="0.22em"></mspace><mfrac>')
        block = block.replace("<mtable>", '<mtable displaystyle="true">')
        block = re.sub(r"</math>([.,])", "</math>\u2060"+r"\1", block)
        filename = item.pop("figure")
        item.pop("passage")
        if filename:
            html = (f'<figure><img src="guide/{filename}.png" alt="{escape(ALT[filename])}">'
                    f'<figcaption><strong>{item["label"]}.</strong> {block}</figcaption></figure>')
            cls = "illustration"
        elif uid.startswith("eq-"):
            n = uid.split("-")[1]
            html = (f'<div class="equation"><div class="display" role="group" aria-label="Equation {n}" '
                    f'tabindex="0">{block}</div><span class="eq-label">({n})</span></div>')
            cls = "numbered"
        else:
            html = ("<h2>Abstract</h2>" if i == 0 else "") + "<p>" + block + "</p>"
            cls = "abstract" if i == 0 else "text"
        if i in CONTENTS:
            options.append(f'<option value="{uid}">{escape(CONTENTS[i])}</option>')
            cls += " section-start"
        label = f'{item["label"]} · {item["title"]}'
        cards.append(f'<div class="passage {cls}" id="{uid}" data-page="{item["page"]}">'
                     f'{html}<button type="button" class="annotate" aria-label="{escape(label)}" '
                     'aria-controls="margin" aria-expanded="false">'
                     '<svg aria-hidden="true"><use href="#note"/></svg></button></div>')
    options.append('<option value="references">References</option>')
    index = (ROOT / "index.html").read_text(encoding="utf-8")
    top = index.split("<body>")[1].split("</header>")[0].strip() + "</header>"
    for tab in ("star", "proof", "review"):
        top = top.replace(f'href="#{tab}"', f'href="index.html#{tab}"')
    top = top.replace('href="letter.html"', 'href="letter.html" aria-current="page"')
    page = (HERE / "letter-template.html").read_text(encoding="utf-8")
    meta = dict(re.findall(r"\\(title|author|date|email)\{([^{}]+)\}", TEX))
    data = {k.upper(): escape(v.replace("'", "’")) for k, v in meta.items()}
    data.update(HEADER=top, EDITION=sha256(TEX.encode()).hexdigest(),
                PASSAGES="\n".join(cards), OPTIONS="\n".join(options),
                REFERENCES=bibliography(cited),
                JSON=json.dumps(content, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c"))
    for name, value in data.items():
        page = page.replace(f"@@{name}@@", value)
    ensure("@@" not in page, "Unfilled template field.")
    ensure(len(re.findall('class="cite"', page)) == TEX.count(r"\cite{"), "Lost a citation.")
    ensure(len(re.findall('class="crossref"', page)) == TEX.count(r"\ref{"), "Lost a cross-reference.")
    return page.encode("utf-8")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the released edition without writing")
    check = parser.parse_args().check
    pages = [(ROOT / "letter.html", read_edition()), *figures()]
    for path, data in pages:
        if check:
            ensure(path.read_bytes() == data, f"Review stale file {path.name}")
        else:
            path.write_bytes(data)
    print("Letter HTML agrees with the source. 69 passages, 21 equations, 2 figures and 22 references.")


if __name__ == "__main__":
    main()
