"""Replay the named results and their transitive dependencies in external kernels.

Run after make formal, with the Lean toolchain pinned in this directory.
The generated export is local and temporary.
"""
from pathlib import Path
import json
import os
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
HEADS = [line.split()[-1] for line in (HERE / "Audit.lean").read_text().splitlines()
         if line.startswith("#print axioms ")]
HEADS += ["TidalGravity.Field.clock_cap_iff", "TidalGravity.Field.optical_monotone",
          "TidalGravity.Profile.Regular.optical_rate"]
# Include the foundational constants expected by the pinned Lake checker.
BASIC = """
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam
outParam Quot Quot.mk Quot.lift Quot.ind
""".split()


def main():
    if len(HEADS) != len(set(HEADS)) or "TidalGravity.mainBound" not in HEADS:
        raise SystemExit("Check the theorem list in Audit.lean.")
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")
    env.pop("LEAN_PATH", None)
    root = Path(sp.check_output(["lean", "--print-prefix"], cwd=HERE, env=env, text=True).strip())
    with TemporaryDirectory() as work:
        path = Path(work) / "results.ndjson"
        print(f"Exporting {len(HEADS)} target declarations and their dependencies", flush=True)
        with path.open("wb") as stream:
            sp.run(["lake", "env", "leanexport", "TidalGravity", "--", *BASIC, *HEADS],
                   cwd=HERE, env=env, stdout=stream, check=True)
        config = Path(work) / "nanoda.json"
        config.write_text(json.dumps({
            "use_stdin": False, "export_file_path": str(path),
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True, "num_threads": 2,
            "nat_extension": True, "string_extension": True,
        }))
        for exe, args in [("lean4lean", ["--import", path]), ("nanoda_bin", [config])]:
            sp.run([root / "bin" / exe, *args], cwd=work, env=env, check=True)
            print(f"{exe} accepted the export", flush=True)


if __name__ == "__main__":
    main()
