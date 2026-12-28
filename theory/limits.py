"""Rigorous plateau responses by integer-root bounds and positive series.

Usage: python3 -B limits.py, or python3 -B limits.py 7 3/2
where the two arguments are electric order and positive rational cap <= 2.
Python 3 only. No Euler integrals or fitted decimal coefficients.
"""
from fractions import Fraction as F
from math import isqrt, prod
import sys
if not __debug__:
    raise RuntimeError("Enable assertions")
S=10**62

def ceil(t):
    return -((-t)//1)

def root(t):
    m=isqrt((t*S**2)//1)
    assert m*m<=t*S**2<(m+1)**2
    return F(m,S),F(m+1,S)

def series(a,b,c,z):
    # For F(a,b;c;z), 0<b<=c. Bound both F and z F' by summing
    # positive terms and bounding both tails by a geometric series.
    assert 0<a and 0<b<=c and 0<z<=F(4,5)
    n=max(440,ceil(10*a))
    lo=hi=sl=sh=S
    wl=wh=0
    for j in range(n):
        ratio=z*(a+j)*(b+j)/((j+1)*(c+j))
        lo=lo*ratio//1
        hi=ceil(hi*ratio)
        sl+=lo
        sh+=hi
        wl+=(j+1)*lo
        wh+=(j+1)*hi
    r=z*(1+a/n)
    assert r<1
    tail=hi*r/(1-r)
    return F(sl,S),(sh+tail)/S,F(wl,S),(wh+n*tail)/S

def response(l,g):
    assert isinstance(l,int) and l>=2 and 0<g<=2
    A=1+2*g-g*g
    C=g/(1+2*g)
    alpha=2*A/(1+g)
    w=C*g
    L=(l-1)*(l+2)
    nl,nh=[(1+g+s)/2 for s in root((1+g)**2+4*L*A)]
    rl,rh=nl/alpha,nh/alpha
    h=(1+g)/alpha
    bl,bh=rl+F(3,2)-h,rh+F(3,2)-h
    cl,ch=1+2*rl-h,1+2*rh-h
    fl,_,dl,_=series(rl,bl,ch,w)
    _,fh,_,dh=series(rh,bh,cl,w)
    # Raw metric slope immediately outside the surface, including its jump.
    yl=nl+alpha*dl/fh-2-2*g
    yh=nh+alpha*dh/fl-2-2*g

    # Exterior growing and decaying bases (r/M)^k(1-z)F_k(z), z=2M/r.
    z=2*C
    a=fg=F(1)
    dg=F(0)
    for j in range(l-2):
        a*=z*(2-l+j)*(-l+j)/((j+1)*(-2*l+j))
        fg+=a
        dg+=(j+1)*a
    yg=l+2*g-dg/fg
    fl,fh,dl,dh=series(F(l+3),F(l+1),F(2*l+2),z)
    den=[(y+l+1-2*g)*f+d for y in (yl,yh) for f in (fl,fh) for d in (dl,dh)]
    assert fg>0 and yg>yh>=yl and min(den)>0
    fac=fg/(prod(range(1,2*l,2))*C**(2*l+1))
    return fac*(yg-yh)/max(den),fac*(yg-yl)/min(den)

def display(l,g):
    lo,hi=response(l,g)
    d=10**14
    j=lo*d//1
    assert j<lo*d<=hi*d<j+1, "Increase precision or reduce display digits"
    print(f"{l:2}  {str(g):>5}  {j//d}.{j%d:014d} < Lambda* < printed lower value + 1e-14")

if __name__=="__main__":
    if len(sys.argv)==3:
        display(int(sys.argv[1]),F(sys.argv[2]))
    else:
        for l in (2,3,4,7):
            for g in map(F,("1/4","1/2","3/4","1","3/2","2")):
                display(l,g)
