"""Independent radius integration of the continuous two-slope light-ring example.

Use log radius, regular raw metric fields and vacuum hypergeometric functions.
Mass units absorb sqrt(4*pi*e_ref). This is a floating-point cross-check.
"""
from math import exp, log
from scipy.integrate import solve_ivp
from scipy.special import hyp2f1

P_JOIN=(1-1e-4)/(80-1.01)


def ratio(C,y):
    """Decaying divided by growing amplitude in units of R**5."""
    z=2*C
    g,yg=1-z,2+z/(1-z)
    d0,yd0=1-z,-3+z/(1-z)
    a,b,c=5,3,6
    F=hyp2f1(a,b,c,z)
    Fp=a*b/c*hyp2f1(a+1,b+1,c+1,z)
    d,yd=d0*F,yd0-z*Fp/F
    return (yg-y)/(y-yd)*g/d


def star(pc,rtol=1.e-11,step=.03,profile=None):
    if pc<=P_JOIN:
        raise ValueError("This test assumes both phases")
    r0=1.e-6
    ec=1+1.01*pc
    p0=pc-r0**2*(ec+pc)*(ec/3+pc)/2
    # z=m/r, p, H/r^2 and its log-radius derivative, displacement and pressure
    ini=(ec*r0**2/3,p0,1.,0.,1.,-3*(ec+pc)/1.01)
    x0=log(r0)
    roots=[]
    mins=[]
    sections=[]
    for base,slope,edge in ((1.,1.01,P_JOIN),(1.e-4,80.,0.)):
        def rates(x,w):
            r2=exp(2*x)
            z,p,h2,d2,xi,dp=w
            e=base+slope*p
            E,P=r2*e,r2*p
            f=1-2*z
            g=(z+P)/f
            a=(1+P-E)/f
            b=(5*E+9*P+(E+P)*slope-6)/f-4*g*g
            k=(E+P)/f
            return (E-z,-(e+p)*g,
                    d2,-(4+a)*d2-(4+2*a+b)*h2,
                    (g-3)*xi-dp*slope/(e+p),
                    xi*(e+p)*(4*g+g*g-2*P/f)-dp*(g+k))
        def boundary(x,w):
            return w[1]-edge
        def ring(x,w):
            return 3*w[0]+exp(2*x)*w[1]-1
        boundary.terminal=True
        boundary.direction=-1
        sol=solve_ivp(rates,(x0,3.),ini,method='DOP853',rtol=rtol,atol=rtol*1.e-6,
                      max_step=step,events=(boundary,ring),dense_output=profile is not None)
        if sol.status!=1:
            raise RuntimeError(sol.message)
        if profile is not None:
            sections.append((exp(sol.t[-1]),sol.sol))
        x0=sol.t[-1]
        ini=sol.y[:,-1].copy()
        ini[1]=edge
        roots.extend(map(exp,sol.t_events[1]))
        mins.append(min(sol.y[-2]))
    R=exp(x0)
    if profile is not None:
        # A fixed radial grid keeps the figure independent of the solver's
        # adaptive step choices. Include the phase boundary itself.
        (r_join,core),(_,mantle)=sections
        grid=sorted([j/1000 for j in range(1,1001)]+[r_join/R])
        for fraction in grid:
            r=fraction*R
            z,p=(core if r<=r_join else mantle)(log(r))[:2]
            profile.append((fraction,(z+r*r*p)/(1-2*z)))
    C,_,h2,d2,xi,dp=ini
    # The surface has nonzero density. The interior join has none of this jump.
    electric2=ratio(C,2+d2/h2-1.e-4*R**2/C)
    return dict(C=C,Lambda2=electric2/(3*C**5),displacement=min(mins),residual=-dp,
                rings=tuple(r/R for r in roots))


def export(filename):
    """Samples for the review figure, using the very same stellar integration."""
    import csv
    rows=[]
    star(2.,rtol=1.e-12,step=.008,profile=rows)
    with open(filename,'w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('r_R','g'))
        out.writerow(('0','0'))
        for r,g in rows:
            out.writerow((format(r,'.12g'),format(g,'.12g')))


def main():
    from argparse import ArgumentParser
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--csv')
    args=parser.parse_args()
    if args.csv:
        export(args.csv)
    low=star(2.,rtol=2.e-10,step=.05)
    high=star(2.,rtol=1.e-12,step=.008)
    print(high)
    assert len(high['rings'])==2 and high['displacement']>0 and high['residual']>0
    assert 0.32034 < high['C'] < 0.32035 and 2.24041 < high['Lambda2'] < 2.24042
    for field in ('C','Lambda2'):
        assert abs(low[field]/high[field]-1)<2.e-8
    another=star(1.4)
    assert len(another["rings"])==2 and 3.395 < another["Lambda2"] < 3.405
    print("Counterexample to the converse",another)

if __name__=="__main__":
    main()
