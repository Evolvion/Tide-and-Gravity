"""Recheck the peak table using the scalar flux in the paper.
Pass the pinned LALSuite wheel. The input archive is read as data only.
"""
import csv
import gzip
import math
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import zipfile
from statistics import median

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import tables
from audit import limit

def deform(C,Y):
    # The midpoint expansion of the vacuum Euler integral has ratio < 1/4 here.
    g=C/(1-2*C)
    r=(g/(1+g))**2
    assert 0<r<0.44
    d=3/(1+g)*math.fsum(r**j/((2*j+1)*(2*j+3)*(2*j+5)) for j in range(64))
    e=4*(1+g)-Y
    return (1+2*g)**2*e/(15*g**5*(1-d*e))

def reproduce(wheel,exe):
    tables.check_file(wheel,tables.WHEEL)
    with gzip.open(HERE.parent/'results/peaks.csv.gz','rt') as f:
        ref={(r['eos'],r['group'],r['target']):r for r in csv.DictReader(f)}
    assert len(ref)==1604
    with zipfile.ZipFile(wheel) as z:
        files={f.split('EOS_')[-1].split('.dat')[0]:f for f in z.namelist()
               if 'LALSimNeutronStarEOS_' in f and f.endswith('.dat.gz')}
        assert len(files)==146
        for eos,stars in tables.grid().items():
            data,_=tables.rows(z.read(files[eos]))
            law=list(tables.interpolate(data,40))
            body=[f'{len(law)} {len(stars)}']+[f'{p} {e}' for p,e in law]+[str(p) for _,_,p in stars]
            out=sp.run([exe],input='\n'.join(body)+'\n',text=True,capture_output=True,check=True)
            lines=out.stdout.splitlines()
            assert len(lines)==2*len(stars)
            for i,(tag,target,pc) in enumerate(stars):
                r=ref.pop((eos,tag,target))
                assert pc==float(r['pc'])
                a,b=(tuple(map(float,v.split())) for v in lines[2*i:2*i+2])
                g,s,c,y=b
                tide=deform(c,y)
                assert tide>limit(g) and 0<g<2 and 0<s<=1
                assert (float(r['g_floor'])>c/(1-2*c))==bool(int(r['floor_above_surface']))
                yield (abs(g-a[0]),abs(tide/deform(*a[2:])-1),abs(g-float(r['max_g'])),
                       abs(s-float(r['rpeak_R'])),
                       abs(tide/float(r['Lambda'])-1),float(r['g_floor'])/g,int(r['floor_above_surface']))
    assert not ref

if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=2:raise SystemExit('python3 -B compare.py /path/to/lalsuite.whl')
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'flux'
        sp.run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-Wall','-Wextra','-ffp-contract=off',
                '-fno-fast-math',HERE/'flux.cpp','-o',exe],check=True)
        a=list(reproduce(Path(sys.argv[1]),exe))
    assert len(a)==1604
    labels=['refinement |g|','refinement Lambda rel','peak vs raw','peak radius fraction vs raw',
            'Lambda vs raw rel']
    cols=list(zip(*a))
    for label,col in zip(labels,cols):
        print(f'{label:30s} {max(col):.4g}')
    print('inverse fraction',min(cols[-2]),median(cols[-2]),max(cols[-2]),'above surface',sum(cols[-1]))
    assert all(max(a)<tol for a,tol in zip(cols,[1e-7,1e-6,1e-7,1e-6,1e-6]))
    assert sum(cols[-1])==267 and 0.8638<median(cols[-2])<0.864
    print('PASS  numerical comparison of 1604 flux integrations')
