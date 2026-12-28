"""Check the first-paper snapshot. Optional recalculations use only local inputs."""
from argparse import ArgumentParser
from collections import Counter
import csv
from fractions import Fraction
import gzip
import hashlib
import json
import math
from pathlib import Path
import re
from statistics import median
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "validation"
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "theory"))
from limits import response, root


def files():
    lines = (ROOT / "SHA256SUMS").read_text().splitlines()
    known = set()
    for line in lines:
        digest, name = line.split("  ", 1)
        assert not Path(name).is_absolute() and ".." not in Path(name).parts
        assert name not in known, name
        known.add(name)
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name
    # Compare the source list on disk with the modules covered by the Lean audit.
    src = ROOT / "lean"
    modules = {"TidalGravity"} | {"TidalGravity." + p.stem for p in (src / "TidalGravity").glob("*.lean")}
    audit = (src / "Audit.lean").read_text().split("let mut seen")[0]
    assert set(re.findall(r"`(TidalGravity[\w.]*)", audit)) == modules
    for name in modules:
        assert "lean/" + name.replace(".", "/") + ".lean" in known
    print(f"Matched {len(lines)} file hashes and {len(modules)} modules in the audit list.")


def thresholds():
    # S8 gives lower endpoints with an absolute rounding allowance of 10^-8.
    values = {
        "1/4": ("388.88010241", "1080.30436090", "2627.16915904"),
        "1/2": ("25.97451521", "25.36474643", "21.46415608"),
        "1": ("2.40020944", "1.00638767", "0.35373042"),
        "2": ("0.28312976", "0.06661483", "0.01205360"),
    }
    text = (ROOT / "paper/appendix.tex").read_text()
    for cap, row in values.items():
        assert "$" + cap + "$ & " + " & ".join(row) in text
        for ell, value in enumerate(row, 2):
            lo, hi = response(ell, Fraction(cap))
            assert Fraction(value) < lo <= hi < Fraction(value) + Fraction(1, 10**8)
    lo, hi = response(2, Fraction(1))
    assert Fraction("2.40020944961962586") < lo <= hi < Fraction("2.40020944961962587")
    # Ratios to the Newtonian floor after Eq. (18), with directed endpoints.
    c_lo, c_hi = [(5 * y - 19) / 12 for y in root(Fraction(17))]
    assert Fraction("0.13462734400") < c_lo <= c_hi < Fraction("0.13462734401")
    for g, rounded in ((Fraction(1, 4), "2.82"), (Fraction(1), "17.83")):
        lo, hi = response(2, g)
        mid, half = Fraction(rounded), Fraction(1, 200)
        assert mid - half < g**5 * lo / c_hi <= g**5 * hi / c_lo < mid + half
    # Invert the decreasing boundary at the illustrative value in S11.
    assert response(2, Fraction("0.215695085615"))[0] > 720
    assert response(2, Fraction("0.215695085625"))[1] < 720
    print("S8 table, optical bracket, Newtonian ratios and inverse at 720 agree with integer enclosures.")


def archived():
    with gzip.open(DATA / "results/peaks.csv.gz", "rt") as f:
        rows = list(csv.DictReader(f))
    assert len({r["eos"] for r in rows}) == 146
    assert Counter(r["group"] for r in rows) == {"fixed": 802, "between": 656, "endpoint": 146}
    assert Counter(r["kind"] for r in rows) == {"stationary": 1571, "surface": 33}
    strong = [r for r in rows if float(r["max_g"]) > 1]
    assert len(strong) == 14 and all(r["group"] == "endpoint" and not int(r["causal_segments"]) for r in strong)
    assert sum(float(r["Lambda"]) <= 2.4002094496 for r in strong) == 4
    assert sum(float(r["g_floor"]) > float(r["surface_g"]) for r in rows) == 267
    inverse = [float(r["g_floor"]) / float(r["max_g"]) for r in rows]
    assert [round(f(inverse), 4) for f in (min, median, max)] == [.7775, .8639, .9438]
    assert round(min(float(r["Lambda"])/float(r["Lambda_star"]) for r in rows), 4) == 1.2262
    record = json.loads((DATA / "gw170817/record.json").read_text())
    for name, count, hits, unweighted in (("P1800061", 3952, [3715, 2115, 1, 0], 3694),
                                         ("P1800370", 8078, [7392, 3994, 2, 0], 7330)):
        result = record["releases"][name]
        assert result["n"] == count and result["T"]["cap_hits"]["sharp"]["0.21"] == unweighted
        assert [result["T_over_W"]["cap_hits"]["sharp"][s] for s in ("0.21","0.25","0.5","1")] == hits
    prior = record["P1800370_prior"]
    assert prior["n"] == 7109
    assert [prior["cap_hits_T_over_W"]["sharp"][s] for s in ("0.21","0.25","0.5","1")] == [897,352,5,0]
    print("S11 sample counts and S12 grid summaries agree with the archived results.")
    return rows, record


def run(script, *args):
    print("Checking", script, flush=True)
    return sp.check_output([sys.executable, "-B", ROOT / script, *args], cwd=ROOT, text=True)


def stars(wheel, rows, folder):
    path = folder / "peaks.csv"
    run("validation/peak/audit.py", "--wheel", wheel, "--output", path)
    with path.open() as f:
        for a,b in zip(rows, csv.DictReader(f), strict=True):
            for key in ("eos", "group", "target", "kind", "causal_segments", "floor_above_surface"):
                assert a[key] == b[key], (a["eos"], key)
            for key in ("mass", "radius", "max_g", "C", "Lambda", "g_floor"):
                assert math.isclose(float(a[key]), float(b[key]), rel_tol=1e-8), (a["eos"], key)
    print(run("validation/peak/compare.py", wheel).rstrip())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--theory", action="store_true", help="run the analytic and two-slope checks")
    parser.add_argument("--wheel", type=Path, help="recompute the 1,604-star grid from the specified LALSuite wheel")
    parser.add_argument("--gw", type=Path, nargs=2, metavar=("LOW_GZ", "GWTC_H5"),
                        help="reproduce GW170817 counts from both public files")
    opts = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    files()
    thresholds()
    rows, record = archived()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        if opts.theory:
            for script in ("theory/checks.py", "theory/flux.py", "validation/peak/thresholds.py",
                           "validation/light/verify.py"):
                print(run(script).strip().splitlines()[-1])
            profile = folder / "profile.csv"
            run("validation/light/light.py", "--csv", profile)
            with profile.open() as a, (DATA / "light_profile.csv").open() as b:
                for x,y in zip(csv.DictReader(a), csv.DictReader(b), strict=True):
                    for key in ("r_R", "g"):
                        assert abs(float(x[key])-float(y[key])) < 1e-7
            print("Figure 2 profile agrees with the independent radial integration.")
        if opts.wheel:
            stars(opts.wheel.resolve(), rows, folder)
        if opts.gw:
            output = run("validation/gw170817/check.py", *[p.resolve() for p in opts.gw])
            assert json.loads(output) == record
            print("Recomputed all GW170817 results, including the prior.")
    print("PASS  All requested snapshot checks. Use make formal in lean/ for the proof.")


if __name__ == "__main__":
    main()
