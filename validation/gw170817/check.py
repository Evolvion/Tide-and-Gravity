"""Verify the binary implications with exact saved samples and rigorous series bounds.
Python 3.10+ and h5py. See the project README for the two input files.
"""
from bisect import bisect_right
from fractions import Fraction as F
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from statistics import median
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

HASHES = {
    "P1800061": "c641b776bc4a65fc101d84989b8f12597d2936031219c65d69a5c824d69c464a",
    "P1800370": "eff59472991bb0f0fa8c1e58057093ce07b82eb4c112364e3578ba16fe54eca9",
}
KEY = "IMRPhenomPv2NRT_lowSpin_posterior"
PRIOR = "IMRPhenomPv2NRT_lowSpin_prior"
COLUMNS = ("m1_detector_frame_Msun", "m2_detector_frame_Msun", "lambda1", "lambda2")
CAPS = ("0.2", "0.21", "0.215", "0.216", "0.22", "0.25", "0.266", "0.5", "0.523", "1")
TIDES = ("720", "388.9", "388.88", "388.6", "300", "22")
SCALE = 10**8


def fixed(k):
    return f"{k // SCALE}.{k % SCALE:08d}"


def decimal_box(low, high):
    """Outward decimal brackets of width 1e-8. Fail if an endpoint is ambiguous."""
    j = low * SCALE // 1
    assert 0 < low <= high < F(j+1, SCALE)
    return [fixed(j), fixed(j+1)]


def square_root(x):
    k = isqrt(x * 10**60 // 1)
    return F(k, 10**30), F(k+1, 10**30)


def exterior(g, el, eh):
    # Euler integral about its midpoint. The next-term ratio is below r <= 1/4.
    r = (g/(1+g))**2
    total, power = F(0), F(1)
    for k in range(1, 56, 2):
        total += power / (k*(k+2)*(k+4))
        power *= r
    dl = 3*total/(1+g)
    dh = dl + 3*power/((1+g)*57*59*61*(1-r))
    assert 0 < el <= eh and 0 < dl <= dh and dh*eh < 1
    mult = (1+2*g)**2/(15*g**5)
    return mult*el/(1-dl*el), mult*eh/(1-dh*eh)


@lru_cache(None)
def regular_limit(g):
    """Sharp quadrupole threshold. This tail bound is used only through G=1."""
    assert 0 < g <= 1
    a, w, v = 1+2*g-g*g, 1+g, 1+2*g
    mu, x = 2*a/w, g*g/v
    lo, hi = square_root(w*w+16*a)
    p, P = (w+lo)/(2*mu), (w+hi)/(2*mu)
    u = w/mu
    t = T = s = S = F(1)
    m = M = F(0)
    N, scale = 45, 10**30
    for j in range(N):
        t *= x*(p+j)*(p+F(3,2)-u+j)/((1+2*P-u+j)*(1+j))
        T *= x*(P+j)*(P+F(3,2)-u+j)/((1+2*p-u+j)*(1+j))
        t, T = F(t*scale//1, scale), F(-(-T*scale//1), scale)
        assert 0 <= t <= T
        s += t
        S += T
        m += (1+j)*t
        M += (1+j)*T
    # After degree N the true ratio <= x. The difference is affine in j.
    assert 1+2*p-u-P*(P+F(3,2)-u)+F(N,2) > 0
    S += T*x/(1-x)
    M += T*x*(N+1-N*x)/(1-x)**2
    return exterior(g, 4*w-mu*(P+M/s), 4*w-mu*(p+m/S))


def inverse(tide, curve):
    """Adjacent directed grid points bracketing the inverse, saturated at G=1."""
    if tide <= curve(F(1))[0]:
        return ["1", "1"]
    assert tide > curve(F(1))[1]
    lo, hi = 0, SCALE
    while hi-lo > 1:
        k = (lo+hi)//2
        a, b = curve(F(k, SCALE))
        if tide <= a:
            lo = k
        else:
            assert tide > b
            hi = k
    assert lo > 0
    return [fixed(lo), fixed(hi)]


def read(path, tag, key=KEY):
    assert sha256(path.read_bytes()).hexdigest() == HASHES[tag], "Unexpected input digest"
    if tag == "P1800061":
        with gzip.open(path, "rt", encoding="ascii") as f:
            names = next(f).split()
            for line in f:
                row = dict(zip(names, line.split(), strict=True))
                yield tuple(F(row[c]) for c in COLUMNS)
    else:
        import h5py
        with h5py.File(path, "r") as f:
            data = f[key]
            assert all(data.dtype[k].kind == "f" and data.dtype[k].itemsize <= 8 for k in COLUMNS)
            for row in data[...]:
                yield tuple(F(float(row[c])) for c in COLUMNS)


CURVES = {"sharp": regular_limit}


def count(a, g, curve):
    lo, hi = curve(F(g))
    k = bisect_right(a, lo)
    assert k == bisect_right(a, hi)
    return k


def summarize(series):
    a = sorted(series)
    n = len(a)
    report = {}
    for p in (50, 90, 95, 99):
        rank = (p*n+99)//100
        value = a[rank-1]
        entry = dict(rank=rank, tide=decimal_box(value, value))
        for name, curve in CURVES.items():
            entry[name] = inverse(value, curve)
            assert curve(F(entry[name][0]))[0] >= value
        report[str(p)] = entry
    mid = median(a)
    return dict(median_tide=decimal_box(mid, mid), upper_ranks=report,
                cap_hits={name: {g: count(a,g,f) for g in CAPS} for name,f in CURVES.items()},
                tide_hits={t: bisect_right(a, F(t)) for t in TIDES})


def analyze(rows, prior=False):
    by_T, normalized, split = [], [], []
    for m, n, a, b in rows:
        assert m >= n > 0 and 0 < min(a,b) <= max(a,b) <= 5000
        q, eta = n/m, m*n/(m+n)**2
        w1 = 16*(1+12*q)/(13*(1+q)**5)
        w2 = 16*(12+q)*q**4/(13*(1+q)**5)
        W = 1+(1-4*eta)*(3+124*eta)/13
        assert w1+w2 == W >= 1
        # Independently use the symmetric mass formula for T.
        T = F(8,13)*((1+7*eta-31*eta**2)*(a+b)
                     +(m-n)/(m+n)*(1+9*eta-11*eta**2)*(a-b))
        assert T == w1*a+w2*b and min(a,b) <= T/W <= max(a,b)
        by_T.append(T)
        normalized.append(T/W)
        split.append(min(a,b))
    if prior:
        z = sorted(normalized)
        return dict(n=len(z), cap_hits_T_over_W={
            name: {g: count(z,g,f) for g in CAPS} for name,f in CURVES.items()})
    return dict(n=len(rows), distinct=len(set(rows)), T=summarize(by_T),
                T_over_W=summarize(normalized), min_component=summarize(split))


def main(paths):
    if len(paths) != 2:
        raise SystemExit("python3 -B check.py low.dat.gz GW170817_GWTC-1.hdf5")
    tables = {tag: list(read(Path(path), tag)) for tag, path in zip(HASHES, paths)}
    prior = list(read(Path(paths[1]), "P1800370", PRIOR))
    assert regular_limit(F("0.216"))[1] < 720
    assert F("388.88") < regular_limit(F("0.25"))[0] < regular_limit(F("0.25"))[1] < F("388.9")
    assert regular_limit(F("0.523"))[0] > 22
    grid = TIDES
    result = dict(sha256=HASHES, hdf5_datasets=[KEY, PRIOR],
                  curves={name:dict(values={g: decimal_box(*f(F(g))) for g in CAPS},
                                    inverse={t: inverse(F(t), f) for t in grid})
                          for name,f in CURVES.items()},
                  four_column_overlap=len(set.intersection(*(set(a) for a in tables.values()))),
                  releases={tag: analyze(rows) for tag, rows in tables.items()},
                  P1800370_prior=analyze(prior, prior=True))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main(sys.argv[1:])
