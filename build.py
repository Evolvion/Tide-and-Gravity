"""Rebuild the Letter and verification appendix, or compare them in a temporary directory."""
from argparse import ArgumentParser
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "paper"
DOCUMENTS = (("gravity", "Tide-and-Gravity.pdf", 4), ("appendix", "Verification.pdf", 13))
FIGURES = ("boundary", "profiles")


def contents(path):
    """Compare page streams and referenced figures, ignoring trailer IDs and timestamps."""
    pdf = PdfReader(path, strict=True)
    by_page = []
    for page in pdf.pages:
        boxes = tuple(page.mediabox)
        pics = page["/Resources"].get("/XObject", {})
        pictures = [(k, v.get_object().get_data()) for k, v in pics.get_object().items()] if pics else []
        by_page.append((boxes, page.get_contents().get_data(), pictures))
    return pdf.metadata.title, pdf.metadata.author, by_page


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--figures", action="store_true", help="regenerate both plots from archived data")
    parser.add_argument("--only-cached", action="store_true", help="use only Tectonic's local TeX cache")
    parser.add_argument("--check", action="store_true", help="compare instead of installing the rebuilt files")
    opt = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    env = dict(os.environ, SOURCE_DATE_EPOCH="1798243200", PYTHONDONTWRITEBYTECODE="1")
    with TemporaryDirectory() as folder:
        root = Path(folder)
        work = root / "paper"
        shutil.copytree(PAPER, work)
        outputs = {}
        if opt.figures:
            for path in ("light_profile.csv", "results/peaks.csv.gz"):
                dest = root / "validation" / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / "validation" / path, dest)
            for name in FIGURES:
                path = Path("figures") / (name + ".pdf")
                (work / path).unlink(missing_ok=True)
                sp.run([sys.executable, "-B", name + ".py"], cwd=work, env=env, check=True)
                outputs[work / path] = PAPER / path
        for name, output, pages in DOCUMENTS:
            args = ["tectonic", "--untrusted", "--keep-logs"]
            if opt.only_cached:
                args.append("--only-cached")
            result = sp.run([*args, name + ".tex"], cwd=work, env=env, text=True,
                            stdout=sp.PIPE, stderr=sp.STDOUT)
            if result.returncode:
                raise SystemExit(result.stdout)
            log = (work / (name + ".log")).read_text(errors="replace")
            problems = [line for line in log.splitlines() if re.search(
                r"Overfull \\[hv]box|Missing character|undefined (references|citations)|"
                r"(Citation|Reference).*undefined|multiply defined|^!", line, re.I)]
            if problems:
                raise SystemExit("\n".join(problems))
            path = work / (name + ".pdf")
            pdf = PdfReader(path, strict=True)
            if len(pdf.pages) != pages or pdf.metadata.author != "Jan Vorel":
                raise SystemExit(f"Review pagination or authorship of {output}.")
            print(f"{output}   {pages} pages   {pdf.metadata.title}")
            outputs[path] = ROOT / output
        if opt.check:
            for source, target in outputs.items():
                if contents(source) != contents(target):
                    raise SystemExit(f"Rebuilt content differs from {target.name}.")
            print("Rebuilt page streams and figure data agree.")
        else:
            for source, target in outputs.items():
                shutil.copyfile(source, target)


if __name__ == "__main__":
    main()
