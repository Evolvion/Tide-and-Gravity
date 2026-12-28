"""Reproduce the 1,604-star peak audit with Python 3.10+ and C++17.

python3 -B audit.py --wheel /path/to/lalsuite.whl --output /tmp/peaks.csv
Uses the named wheel as data only. No external Python packages or downloads.
"""
import argparse
import collections
import csv
import importlib.util
import math
import os
from pathlib import Path
from statistics import median
import subprocess as sp
import sys
import tempfile
import zipfile

HERE=Path(__file__).resolve().parent
KEYS='mass radius C Lambda max_g rpeak_R ppeak_pc zpeak residual first_peak_g first_peak_r_R last_peak_g last_peak_r_R min_knot_slope over_grid'.split()
COUNTS='nmax nmin steps extra_splits depth'.split()
sys.dont_write_bytecode=True


def series(a,b,c,z):
    # Positive Gauss series and its logarithmic derivative z F'/F.
    v=F=1.
    m=0.
    for i in range(1,1500):
        v*=z*(a+i-1)*(b+i-1)/(i*(c+i-1))
        F+=v
        m+=i*v
        if i*v<2.e-18*F:return F,m/F
    raise ArithmeticError('series convergence')


def limit(G):
    # Constant-g singular solution, quadrupole. Evaluate directly without
    # a flux evolution, using the positive branch in the appendix.
    if not 0<G<=2:raise ValueError(G)
    a=1+2*G-G*G
    mu=2*a/(1+G)
    n=(1+G+math.sqrt((1+G)**2+16*a))/2
    rho=n/mu
    sig=(1+G)/mu
    w=G*G/(1+2*G)
    _,der=series(rho,rho+1.5-sig,1+2*rho-sig,w)
    Y=n+mu*der
    gap=4+4*G-Y
    d=series(1,3,6,2*G/(1+2*G))[0]/(5*(1+2*G))
    assert gap>0 and d*gap<1
    return (1+2*G)**2*gap/(15*G**5*(1-d*gap))


def floor(L):
    a,b=.02,2.
    assert limit(a)>L>limit(b)
    for _ in range(48):
        m=(a+b)/2
        if limit(m)>L:a=m
        else:b=m
    return (a+b)/2


def parse(line):
    kind,*vals=line.split()
    row=dict(kind=kind)
    row.update(zip(KEYS,map(float,vals[:len(KEYS)]),strict=True))
    row.update(zip(COUNTS,map(int,vals[len(KEYS):]),strict=True))
    return row


def rows(exe,tables,wheel):
    grid=tables.grid()
    with zipfile.ZipFile(wheel) as z:
        files={f.split('EOS_')[-1].split('.dat')[0]:f for f in z.namelist()
               if 'LALSimNeutronStarEOS_' in f and f.endswith('.dat.gz')}
        assert len(files)==146 and set(files)==set(grid)
        for eos in sorted(grid):
            data,dropped=tables.rows(z.read(files[eos]))
            law=list(tables.interpolate(data,40))
            stars=grid[eos]
            payload=[f'{len(law)} {len(stars)}']+[f'{p} {e}' for p,e in law]+[str(p) for _,_,p in stars]
            proc=sp.run([exe],input='\n'.join(payload)+'\n',text=True,capture_output=True)
            if proc.returncode:raise ArithmeticError((eos,proc.stderr))
            lines=proc.stdout.splitlines()
            assert len(lines)==2*len(stars)
            for i,(tag,target,pc) in enumerate(stars):
                u,v=map(parse,lines[2*i:2*i+2])
                causal=all(q-p <= (1+1e-8)*(f-e) for (p,e),(q,f) in zip(law,law[1:])
                           if p < pc)
                out=dict(eos=eos,group=tag,target=target,pc=pc,dropped=dropped,
                         causal_segments=int(causal),**{k:v[k] for k in KEYS[:4]})
                for k in ('kind',*KEYS[4:],*COUNTS):
                    out[k]='' if not v['nmax'] and k in KEYS[9:13] else v[k]
                out.update(surface_g=out['C']/(1-2*out['C']),Lambda_star=limit(v['max_g']),
                           g_floor=floor(out['Lambda']))
                out['Lambda_ratio']=out['Lambda']/out['Lambda_star']
                out['g_ratio']=out['max_g']/out['g_floor']
                out['g_excess']=out['max_g']-out['g_floor']
                out['g_floor_over_peak']=out['g_floor']/out['max_g']
                out['floor_above_surface']=int(out['g_floor']>out['surface_g'])
                for k in KEYS[4:7]:out['coarse_'+k]=u[k]
                out.update(coarse_kind=u['kind'],coarse_nmax=u['nmax'],coarse_nmin=u['nmin'],
                           coarse_steps=u['steps'],coarse_dg=abs(u['max_g']-v['max_g']),
                           coarse_dr=abs(u['rpeak_R']-v['rpeak_R']),
                           coarse_dLambda_rel=abs(u['Lambda']/v['Lambda']-1))
                yield out


def summary(data):
    print('rows',len(data),'tables',len(set(r['eos'] for r in data)))
    for k in ('kind','causal_segments','nmax','nmin','depth'):
        print(k,dict(collections.Counter(r[k] for r in data)))
    print('coarse/fine count or class differences',
          sum(any(r[k]!=r['coarse_'+k] for k in ('nmax','nmin','kind')) for r in data))
    for k in ('steps','extra_splits'): print('sum',k,sum(r[k] for r in data))
    for k in ('min_knot_slope','over_grid'):
        print(k,'min',min(r[k] for r in data),'max',max(r[k] for r in data))
    for k in ('coarse_dg','coarse_dr','coarse_dLambda_rel','residual'):
        r=max(data,key=lambda d:abs(d[k]))
        print('max absolute',k,'%.6g'%abs(r[k]),r['eos'],r['target'])
    for name,pred in (('all',lambda r:True),
                      ('causal',lambda r:r['causal_segments']==1),
                      ('fixed',lambda r:r['group']=='fixed'),
                      ('ordinary 1.4',lambda r:r['target']=='1.4'),
                      ('endpoint',lambda r:r['group']=='endpoint')):
        group=[r for r in data if pred(r)]
        print(name,len(group),'above one',sum(r['max_g']>1 for r in group),
              'Lambda<=sharp(1)',sum(r['Lambda']<=limit(1) for r in group))
        frac=[r['g_floor_over_peak'] for r in group]
        print('  floor/peak min, median, max',*(f'{u:.8f}' for u in (min(frac),median(frac),max(frac))),
              'floor above surface',sum(r['floor_above_surface'] for r in group))
        for k in ('max_g','Lambda_ratio','g_ratio','g_excess'):
            lo=min(group,key=lambda r:r[k]); hi=max(group,key=lambda r:r[k])
            print(' ',k,'%.10g'%lo[k],lo['eos'],lo['target'],'to',
                  '%.10g'%hi[k],hi['eos'],hi['target'])
    for g in (.216,.25,.266,.5,.523,1.,2.):
        print('Lambda_star',g,'%.12g'%limit(g))
    for L in (22.,300.,388.9,720.):
        print('G_floor',L,'%.12g'%floor(L))


def main():
    if not __debug__:raise RuntimeError('Assertions required')
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--wheel',type=Path,required=True)
    arg.add_argument('--validation',type=Path,default=HERE.parent)
    arg.add_argument('--output',type=Path,required=True)
    opt=arg.parse_args()
    spec=importlib.util.spec_from_file_location('primary_table_reader',opt.validation/'tables.py')
    tables=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tables)
    tables.check_file(opt.wheel,tables.WHEEL)
    with tempfile.TemporaryDirectory() as folder:
        exe=Path(folder)/'peak'
        sp.run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-Wall','-Wextra',
                '-fno-fast-math','-ffp-contract=off',HERE/'peak.cpp','-o',exe],check=True,
               env=dict(os.environ,TMPDIR=folder))
        data=list(rows(exe,tables,opt.wheel))
    assert len(data)==1604
    summary(data)
    for r in data:
        assert r['Lambda_ratio']>1 and r['g_ratio']>1
        assert r['residual']<1.e-8 and r['coarse_dg']<1.e-6
        assert r['kind'] in ('stationary','surface','knot')
        assert all(r[k]==r['coarse_'+k] for k in ('nmax','nmin','kind'))
    with opt.output.open('x',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=data[0].keys(),lineterminator='\n')
        writer.writeheader()
        writer.writerows(data)
    print('PASS  numerical checks only')


if __name__=='__main__':main()
