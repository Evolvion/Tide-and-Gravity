"""Exact check of the all-electric-order field-cap reduction from raw TOV.
Run with Python and SymPy.  No numerical sign search.
"""
import sympy as S
if not __debug__: raise RuntimeError("Enable assertions")


def zero(v):
    assert not v.has(S.Float)
    assert S.cancel(v)==0


u,P,E,Y,L,k=S.symbols('u P E Y L k')
# u=m/r, E,P contain 4 pi r^2. Y is the raw D log H at this point.
f=1-2*u
s=u+P
g=s/f
q=(E+3*P)/s
du=E-u
dP=2*P-(E+P)*g
dE=2*E-k*(E+P)*g
dy=-Y**2-Y*(1+P-E)/f+(L+2-5*E-9*P-(E+P)*k)/f+4*g*g
def D(F):
    return sum(S.diff(F,y)*dy0 for y,dy0 in ((u,du),(P,dP),(E,dE),(Y,dy)))


h=1/(f*(1+g)**2)
x=(g/(1+g))**2
W=Y-q+2+2*g
# Actual flux U = F/sqrt(f).
F=s*s*W
zero(1-h-x-2*P/(f*(1+g)**2))
zero(D(h)/(1+g)-2*h*(h+2*x-1))
zero(D(W)-L/f-W*(3-2*q+(2+(E+P)/s)*g-W))
zero((D(F)+du*F/f)/(1+g)-L*x*f*(1+g)-F+F**2/(x*f**2*(1+g)**3))
print('PASS  raw metric, TOV and projected flux identities for symbolic L')


h,x,U,m,z=S.symbols('h x U m z',positive=True)
def rate(x,u):
    return L*x/S.sqrt(h)+u-h**S.Rational(3,2)*u*u/x
M=z*m/h**S.Rational(3,2)
zero(rate(z,M).subs(L,m*(m-1)/h))
zero(rate(z,U)-rate(x,U)-(z-x)*(L/S.sqrt(h)+h**S.Rational(3,2)*U**2/(x*z)))
zero((2*h*L/(2*m-1)-3*m).subs(L,m*(m-1)/h)+m*(4*m-1)/(2*m-1))
V=S.symbols('V',positive=True)
zero((rate(z,U)-U*rate(z,V)/V)/V+(L*z/(S.sqrt(h)*V)+h**S.Rational(3,2)*U/z)*(U/V-1))
print('PASS  contact monotonicity, root slope and sharp-sequence contraction')


G,r,t=S.symbols('G r t',positive=True)
g=G*r**2/(t+r**2)
k=2/G-1
f=S.Symbol('f')
df=2*((1+k*g*g)*f-1)/(1+g)
def Dr(F):return r*S.diff(F,r)+df*S.diff(F,f)
u=(1-f)/2
P=g*f-u
E=u+Dr(u)
zero(Dr(P)-2*P+(E+P)*g)
X=u/g
zero(Dr(X)-g*((k-1+(3*k+1)*g)*X-k)/(1+g))
a=G**2/(1+G)**2
h0=1-2*a
delta=(1+2*G-G**2)
zero(h0-delta/(1+G)**2)
zero((1+2*G)/(1+G)**2-(1-a))
print('PASS  generalized regular family and limiting section')
