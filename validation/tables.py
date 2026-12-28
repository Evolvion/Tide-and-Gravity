"""Read the pinned LALSuite data and prepare the stellar grid."""
import collections
import csv
import gzip
import hashlib
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
WHEEL = 'a1fcdb80d4f8a7ce0cd6059164fefc3ac5c0dcdfbf2fab2c752da1b5852ead8a'
INPUT = 'd77f6043b39d75fcf3b125b19d92bc70b5afff37fd7d17cc5f4ec5e70096777d'
LIGHT = 2.99792458e10
CONV = (LIGHT/100)**2/6.67430e-11 * 1e-18


def check_file(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f'Unexpected file digest for {path.name}')


def grid():
    path = HERE/'pressures.csv'
    check_file(path, INPUT)
    out = collections.defaultdict(list)
    with path.open() as file:
        for r in csv.DictReader(file):
            name, tag, pc = r['eos'],r['target'],float(r['pc'])
            out[name].append(('endpoint' if tag=='max' else 'fixed', tag, pc))
    for stars in out.values():
        for (_,t,p),(_,s,q) in zip(stars[:],stars[1:]):
            if s!='max' and abs(float(s)-float(t)-.2)<1e-8:
                stars.append(('between', t+'-'+s, math.sqrt(p*q)))
    return out


def rows(content):
    result=[]
    dropped=0
    for line in gzip.decompress(content).decode('latin1').splitlines():
        v=line.replace(',',' ').split()
        if not v or v[0].startswith('#'):
            continue
        try:
            float(v[0])
        except ValueError:
            continue
        if len(v)==2:
            p,e=float(v[0])*CONV,float(v[1])*CONV
        elif len(v)==9:
            p,e=float(v[3])/(LIGHT**2*1e15),float(v[2])/1e15
        else:
            raise ValueError('column count')
        if p<=0 or (result and p<=result[-1][0]*(1+1e-13)):
            dropped+=1
            continue
        if not math.isfinite(p+e) or e<=0:
            raise ValueError('invalid table value')
        result.append((p,e))
    return result,dropped


def interpolate(raw,per):
    p0,e0=raw[0]
    yield (0.,e0-p0)
    for (p,e),(q,f) in zip(raw,raw[1:]):
        n=max(1,math.ceil(math.log10(q/p)*per))
        yield p,e
        for j in range(1,n):
            yield p*(q/p)**(j/n), e*(f/e)**(j/n)
    yield raw[-1]
