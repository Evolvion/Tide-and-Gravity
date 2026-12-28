"""Outward enclosures of selected quadrupole cap thresholds. Standard library only.
This script checks the analytic curve. It does not enclose numerical stars.
"""
from fractions import Fraction as Q
from math import isqrt

scale=10**45


class I:
    def __init__(self,l,r=None):
        self.lo=l
        self.hi=r if r is not None else l
        assert type(self.lo)==type(self.hi)==int and self.lo<=self.hi
    def __add__(a,b):
        b=iv(b)
        return I(a.lo+b.lo,a.hi+b.hi)
    __radd__=__add__
    def __sub__(a,b):
        b=iv(b)
        return I(a.lo-b.hi,a.hi-b.lo)
    def __rsub__(a,b):return iv(b)-a
    def __mul__(a,b):
        b=iv(b)
        assert min(a.lo,b.lo)>=0
        return I(a.lo*b.lo//scale,-((-a.hi*b.hi)//scale))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=iv(b)
        assert a.lo>=0 and b.lo>0
        return I(a.lo*scale//b.hi,-((-a.hi*scale)//b.lo))
    def __rtruediv__(a,b):return iv(b)/a
    def sqrt(a):return I(isqrt(a.lo*scale),isqrt(a.hi*scale)+1)
    def widen_above(a,b):return I(a.lo,a.hi+b.hi)


def iv(a):
    if isinstance(a,I):return a
    p=Q(a)*scale
    return I(p//1,-((-p)//1))


def series(a,b,c,z):
    a,b,c,z=map(iv,(a,b,c,z))
    term=s=iv(1)
    m=iv(0)
    N=320
    for j in range(N):
        term=term*z*(a+j)*(b+j)/((j+1)*(c+j))
        s+=term
        m+=(j+1)*term
    # From order N onward consecutive terms have ratio <= q < 1.
    q=z*(1+a/N)*(1+b/N)
    assert q.hi<scale
    tail=term*q/(1-q)
    st=s.widen_above(tail)
    mt=m.widen_above(tail*(N+1/(1-q)))
    return st,mt/st


def curve(G):
    v=1+2*G
    a=v-G*G
    mu=2*a/(1+G)
    n=(1+G+((1+G)*(1+G)+16*a).sqrt())/2
    rho=n/mu
    sig=(1+G)/mu
    _,u=series(rho,rho+iv('1.5')-sig,1+2*rho-sig,G*G/v)
    gap=4+4*G-n-mu*u
    d=series(1,3,6,2*G/v)[0]/(5*v)
    return v*v*gap/(15*G*G*G*G*G*(1-d*gap))


def main():
    if not __debug__:raise RuntimeError('Assertions required')
    rows=[('.21569','720','721'),('.2157','719','720'),
          ('.216','715.72463','715.72464'),('.25','388.88010','388.88011'),
          ('.26629','300','301'),('.26630','299','300'),
          ('.5','25.97451','25.97452'),('.52326','22','22.01'),
          ('.52327','21.99','22'),('1','2.40020944961','2.40020944962'),
          ('2','.28312976264','.28312976265')]
    for g,l,h in rows:
        L=curve(iv(g))
        assert iv(l).hi<L.lo<=L.hi<iv(h).lo
        print(f'{l} < Lambda_star({g}) < {h}')
    print('PASS  outward fixed-point arithmetic and geometric tails')


if __name__=='__main__':main()
