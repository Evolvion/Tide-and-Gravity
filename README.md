# A Sharp Lower Bound on Interior Gravity from a Star’s Tidal Deformability

**Jan Vorel** · [jan.vorel@evolvion.com](mailto:jan.vorel@evolvion.com) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25658866) · 26 December 2026 · [Cite this paper](#cite-this-paper)

[**Interactive website**](https://evolvion.github.io/Tide-and-Gravity/) · [Annotated Letter](https://evolvion.github.io/Tide-and-Gravity/letter.html) · [Letter PDF](Tide-and-Gravity.pdf) · [Verification appendix](Verification.pdf) · [Lean proof](lean/README.md) · [Reproduce the results](#what-to-check-first)

**Can a tide tell us that light can orbit inside a star?** A star that barely deforms under an external tide must have a sufficiently strong gravitational field somewhere inside it. The paper finds the sharp lower limit on that strength, even when the radius is unknown.

The field strength is the fractional change in clock rate per fractional change in areal radius, $g=d\ln\zeta/d\ln r$. For regular, static, spherical perfect fluids in general relativity, each cap $0<G\le2$ gives a strict bound on every static electric tide of order $\ell\ge2$.

$$
g_{\max}\le G \quad\Longrightarrow\quad \Lambda_\ell > L_{*,\ell}(G).
$$

For the quadrupole, $\Lambda_2\le2.4002094496$ forces a circular light orbit inside the fluid. If $R>3M$, there must be at least two distinct interior orbits. This is a sufficient test. The converse fails.

<p align="center">
  <img src="guide/profiles.png" width="540" alt="The blue stellar profile crosses the light-orbit slope of one at 0.7731 and 0.9610 of the stellar radius. Three comparison profiles approach one from below.">
</p>

*Figure 2 from the Letter.* The blue curve is a radially stable example with subluminal sound speeds. The other curves illustrate how regular stars approach the bound. Whether causal, radially stable stars can approach it arbitrarily closely remains open.

## What is verified

| Question | Where to check |
| --- | --- |
| What assumptions enter the theorem? | [Appendix S1](Verification.pdf) and [the Lean inputs](lean/TidalGravity/MetricTide.lean) |
| Why can different layers never cancel the gap? | Equation (14), appendix S3 and [the shell identity](lean/TidalGravity/Shell.lean) |
| How is the interior linked to the exterior tide? | [Surface matching](lean/TidalGravity/Matching.lean) and [the main statements](lean/TidalGravity.lean) |
| What establishes stability of the example? | [Lean sign criterion](lean/TidalGravity/Radial.lean) and separate [interval calculation](validation/light/causal.cpp) |
| What do the numerical examples show? | [1,604 stellar models](validation/peak/) and [GW170817 sample counts](validation/gw170817/record.json) |

Lean starts from the stellar and tidal equations. Appendix S13 lists its precise scope. The numerical enclosures and observational calculations have their own checks. The [citation file](CITATION.cff) records the manuscript title and author.

## Read and comment

Open the [star simulator](https://evolvion.github.io/Tide-and-Gravity/), [nine-step proof guide](https://evolvion.github.io/Tide-and-Gravity/index.html#proof) or [Lean source viewer](https://evolvion.github.io/Tide-and-Gravity/index.html#review) in a browser. No sign-in or software installation is needed. The simulator integrates the two-slope example numerically. S10 gives the separate interval calculation at central pressure 2.

Select a paragraph, equation or figure in [the Letter](https://evolvion.github.io/Tide-and-Gravity/letter.html) to see its explanation and proof links. **Email a comment** prepares a draft with a passage reference. Review it and press Send in your mail app, or copy it to webmail. Private notes stay out of the draft unless you add one yourself.

**My notes** uses browser storage for this manuscript edition at the current address. Export your notes to Markdown before switching browsers, addresses or editions. If storage is unavailable, export before closing or reloading the page.

### Run the website locally

The site uses static HTML, CSS and JavaScript. GitHub Pages serves the files at the root of `main` unchanged. For offline use, download the repository and open `index.html` directly in a modern browser. To serve the same files on your own computer, run the following commands.

```sh
git clone https://github.com/Evolvion/Tide-and-Gravity.git
cd Tide-and-Gravity
python3 -m http.server 8745 --bind 127.0.0.1
```

With the server running, visit [the local guide](http://127.0.0.1:8745/). Running the formal proof or regenerating the numerical evidence uses the separate tools described below.

## What to check first

1. **Proof.** From `lean/`, run `lake exe cache get` on a new installation, then `make formal`. The pinned project checks the theorem from the stellar equations. It does not call Python or read any data. See the [proof guide](lean/README.md) for the assumptions, audits and replay.
2. **Snapshot.** Run `python3 -B checks/verify.py` from the repository root. Python 3.10+ suffices. This checks file hashes, the Lean module list, the S8 table, weak-field ratios and archived sample summaries. It does not compile Lean or rerun stellar models.
3. **Calculations.** Follow the commands below for the two-slope example, 1,604-star grid and binary application. Lean checks the radial sign criterion. The numerical enclosure of the two signs for this star uses separate interval code.

## Reproduce the calculations

Use a Python 3.12 environment with `python3 -m pip install -r requirements.txt`. Run with assertions enabled. The interval calculation needs a C++17 compiler and FLINT with Arb headers discoverable by `pkg-config --cflags --libs flint`. The tested version was FLINT 3.6.0. Set `CXX` if needed.

```sh
python3 -B checks/verify.py --theory
python3 -B theory/limits.py 2 1
python3 -B validation/light/verify.py
```

The first command checks the algebra, bounds and both calculations of the continuous two-slope star. The next two display the detailed threshold and interval result. The radial conclusion uses the [zero-frequency sign proof](lean/TidalGravity/Radial.lean) in S9 and the enclosure in S10. It applies to the specified barotropic radial problem. The counterexample to the converse at central pressure 1.4 is numerical.

### Stellar grid

Use the [LALSuite 8.0.2 distribution](https://pypi.org/project/lalsuite/8.0.2/#files). The wheel is a data archive for this analysis on any platform. The code only reads the compressed tables. The grid consists of the fixed pressure list in `validation/pressures.csv` and the intermediate pressures defined in S12. The two integrations use the same material model. Their numerical agreement does not certify individual stars.

```sh
python3 -B checks/verify.py --wheel /path/to/lalsuite-8.0.2-cp313-cp313-manylinux_2_28_x86_64.whl
```

This regenerates the first calculation in a temporary directory, compares it with `validation/results/peaks.csv.gz` and runs the second solver. For a fresh CSV, run `python3 -B validation/peak/audit.py --wheel /path/to/wheel --output new-peaks.csv` with an unused output name. The grid has no stability or causality selection.

### GW170817

Download the original compressed low-spin PhenomPNRT posterior from [LIGO-P1800061-v11](https://dcc.ligo.org/LIGO-P1800061/public/) and the GW170817 HDF5 file in [LIGO-P1800370-v5](https://dcc.ligo.org/LIGO-P1800370/public/). Keep the first file compressed. The second provides `IMRPhenomPv2NRT_lowSpin_posterior` and `IMRPhenomPv2NRT_lowSpin_prior`. These are two analyses of one event. S11 specifies the weights, physical assumptions and interpretation.

```sh
python3 -B checks/verify.py --gw /path/to/low_spin_PhenomPNRT_posterior_samples.dat.gz /path/to/GW170817_GWTC-1.hdf5
```

This recalculates the entire [sample record](validation/gw170817/record.json) from exact saved decimal and binary entries. The externally sourced raw files are excluded from this directory. Each is checked by SHA-256 before use.

| Input | SHA-256 |
| --- | --- |
| LALSuite wheel | `a1fcdb80d4f8a7ce0cd6059164fefc3ac5c0dcdfbf2fab2c752da1b5852ead8a` |
| P1800061 gzip | `c641b776bc4a65fc101d84989b8f12597d2936031219c65d69a5c824d69c464a` |
| P1800370 HDF5 | `eff59472991bb0f0fa8c1e58057093ce07b82eb4c112364e3578ba16fe54eca9` |

## Rebuild the paper

The Letter and appendix are two files for the same article. The sources are [gravity.tex](paper/gravity.tex), [gravity.bib](paper/gravity.bib) and [appendix.tex](paper/appendix.tex). Tectonic 0.17.0, ReportLab and pypdf were used for this snapshot. The first run may fetch TeX packages. With a populated TeX cache add `--only-cached`.

```sh
python3 -B build.py --figures --check
```

This builds both plots and both PDFs in temporary storage and compares page streams, figure data and author/title metadata with the supplied copies. Other TeX engines, fonts or library versions can change the streams. Run `python3 -B build.py --figures` to install rebuilt copies in a working tree. `SHA256SUMS` records the supplied edition and deliberately stays unchanged on rebuild. Keep an unmodified copy to check the original hashes.

## Check the interactive edition

The browser files are at the root and in [guide/](guide/). The prebuilt pages need no build step. To compare them with the paper and Lean sources, install Pandoc 3.11 and the Python packages in [guide/requirements.txt](guide/requirements.txt). The last command uses Node.js 24 and its standard library.

```sh
python3 -B guide/sources.py --check
python3 -B guide/letter.py --check
node guide/test.js
```

Omit `--check` to rebuild the Lean source bundle or the HTML Letter with its two figures. After manuscript edits, check the explanations in `guide/annotations.py` and PDF page mapping in `guide/letter.py` against the rebuilt pages before regenerating. The browser calculations are numerical illustrations. The source viewer displays the checked files and does not run Lean.

## Cite this paper

Vorel, J. (2026). A Sharp Lower Bound on Interior Gravity from a Star’s Tidal Deformability. Zenodo. Preprint. [https://doi.org/10.5281/zenodo.25658866](https://doi.org/10.5281/zenodo.25658866)

```bibtex
@misc{vorel2026gravity,
  author = {Vorel, Jan},
  title = {{A Sharp Lower Bound on Interior Gravity from a Star's Tidal Deformability}},
  year = {2026},
  month = dec,
  publisher = {Zenodo},
  note = {Preprint},
  doi = {10.5281/zenodo.25658866},
  url = {https://doi.org/10.5281/zenodo.25658866}
}
```

This DOI identifies the archived Letter and verification appendix. If you also use the code, record the Git commit you ran.
