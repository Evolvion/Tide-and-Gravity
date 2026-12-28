"""Check compactness, quadrupole and radial sign of the two-slope example."""
from pathlib import Path
import os
import shlex
import subprocess as sp
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
HEADERS=HERE

def main():
    flags=shlex.split(sp.check_output(["pkg-config","--cflags","--libs","flint"],text=True))
    with TemporaryDirectory() as td:
        exe=Path(td)/"light"
        sp.run([os.environ.get("CXX","c++"),"-O3","-std=c++17","-fno-fast-math",
                "-ffp-contract=off","-I",HEADERS,HERE/"causal.cpp","-o",exe,*flags],check=True)
        sp.run([exe],check=True)

if __name__=="__main__":
    main()
