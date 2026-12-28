"""Exact identities for the cap-limit note. Requires SymPy."""
import sympy as s
if not __debug__:
    raise RuntimeError("Enable assertions")
R = s.Rational

def zero(expr):
    rem = s.cancel(expr)
    assert rem == 0, s.factor(rem)

G,u,f,b,t,L=s.symbols('G u f b t L')
g=G*u
k=2/G-1
A=1+2*G-G**2
m=2*A/(1+G)
C=G/(1+2*G)
v=G**2/(1+2*G)
z=(1-f)/2
P=g*f-z
df=2*((1+k*g*g)*f-1)/(1+g)
def D(a):
    return s.diff(a,u)*2*u*(1-u)+s.diff(a,f)*df
dz=-df/2
E=z+dz
zero(D(P)-2*P+g*(E+P))
X=z/g
zero(D(X)-g*((k-1+(3*k+1)*g)*X-k)/(1+g))
zero(3*z-E-(2*g*z+k*g*g*f)/(1+g))
zero(2*E-D(E)-(g*(5-3*k*g)*dz+k*g*g*f*(5-(1+2*k)*g))/(1+g))
y=1-u
V0=(1-G)*(1+2*G)+(4-2*G+4*G**2)*y+2*G*(1-G)*y*y
V1=(1-G)*(1+4*G)+(4*(1-G)**2+2*G**2)*y+2*G*(1-G)*y*y
zero((2*E-D(E)-g*(E+P))/(g*f)-2*u*(V0*z+P*V1)/(g*f*(1+g)**2))
xc=s.symbols("xc")
zc=g*xc
fc=1-2*zc
central=s.cancel(((2*E-D(E))/(g*(E+P))).subs(f,fc)).subs(u,0)
zero(central-5*(2-G+2*G*xc)/(G*(1+2*xc)))
print('PASS regular fluid, density and sound-speed identities')

Q=(E+3*P)/(g*f)
K=3-2*Q+(2+(E+P)/(g*f))*g
zero(Q-(4-(2*u+1/f)/(1+g)))
Ksimple=-6+4*g+(3/f+2*u*(2-g))/(1+g)
zero(K-Ksimple)
zero(df.diff(u)-2*(G*(1-f)+G*(2-G)*f*u*(2+g))/(1+g)**2)
gap=(Ksimple.subs(u,1)-Ksimple)*(1+G)*(1+g)/(1-u)
zero(gap-(1-u)*(4*G**2-G+4)-u*(3+(2*G-1)**2*(G+1))-3*G*(1+2*g-1/f))
print('PASS regularized drift comparison')

f0=(1-v*t)/A
z0=G*(2-G)/(2*A)
P0=G**2/(2*A)
zt=z0+(C-z0)*t
Et=z0+(m+1)*(C-z0)*t
Pt=P0*(1-t)
zero((1-f0)/2-zt)
zero(m*t*f0.diff(t)-df.subs({f:f0,u:1}))
zero(P.subs({f:f0,u:1})-Pt)
zero(E.subs({f:f0,u:1})-Et)
zero(K.subs({f:f0,u:1})-(1+G+3*m*v*t/(2*(1-v*t))))
V=s.cancel((2*Pt-m*t*Pt.diff(t))/(2*Et-m*t*Et.diff(t)))
zero(V.subs(t,0)-G/(2-G))
zero(V.subs(t,1)-G*(G+1)/(G**2-G+2))
zero(V.subs(G,2)-(R(9,2)/t-3))
zero(V.subs(G,1)-1)
zero((5-3*G)**2/4-4*(2-G)-(9*G**2-14*G-7)/4)
print('PASS singular annulus, speeds and radial test')

# W=w^rho F. Divide the linear tidal equation by m^2 w^(rho+1)/(1-w).
w,rho,sigma,F,F1,F2=s.symbols('w rho sigma F F1 F2')
p1=rho*F+w*F1
p2=rho**2*F+(2*rho+1)*w*F1+w*w*F2
tide=((1-w)*p2-(sigma*(1-w)+3*w/2)*p1-rho*(rho-sigma)*F)/w
a,beta,c=rho,rho+R(3,2)-sigma,1+2*rho-sigma
zero(tide-(w*(1-w)*F2+(c-(a+beta+1)*w)*F1-a*beta*F))
zero(3+2*G-(1+G+3*m*v/(2*(1-v)))-(2-G)*(2*G+1)/(1+G))
print('PASS all-order Gauss reduction and vacuum sign comparison')

# Special quadrupole endpoints. Check the derivative of each antiderivative.
def integrate01(expr):
    ant=s.integrate(expr,t)
    zero(ant.diff(t)-expr)
    return s.expand_log(ant.subs(t,1)-ant.subs(t,0),force=True).simplify()
for h,d in [(R(1,2),24*s.log(2)-R(33,2)),
            (s.S.One,27*s.log(3)/16-R(7,4)),
            (s.S(2),75*s.log(5)/512-R(21,128))]:
    z=2*h/(1+2*h)
    zero(s.expand_log(integrate01(6*(1-z)*t*t*(1-t)**2/(1-z*t))-d,force=True))
i=t**10*(1-t*t)**2/(1+4*t*t)**6
j=i*(1-t*t)/(1+4*t*t)
ang=s.atan(2)
e2=25*(10292625*ang-11384426)/(17915625*ang-19764698)
zero(8-16*integrate01(j)/integrate01(i)-e2)
# At G=1/2, c=b+1. The factor of the jth coefficient of F in
# b F + w F' cancels the b/(b+j) from the hypergeometric coefficients.
j,beta=s.symbols('j beta')
zero((j+beta)*beta/(beta+j)-beta)
print('PASS quadrupole G=1/2 and G=2 reductions')

# S2. Reduce the 3-dimensional Ricci transformation with the two static
# equations. A and B here stand for a Hessian entry of ln zeta and the
# corresponding product of first derivatives, respectively.
eps,p,gij,Hess,grad,grad2=s.symbols('eps p gij Hess grad grad2')
rij=Hess+grad+4*s.pi*(eps-p)*gij
laplacian=4*s.pi*(eps+3*p)-grad2
rhat=rij-Hess+grad-(laplacian+grad2)*gij
zero(rhat-(2*grad-16*s.pi*p*gij))
# The radial minus tangential Ricci curvature in areal radius rho.
h,x=s.symbols('h x', positive=True)
dh=2*h*(h+2*x-1)
radial=dh/h**2
angular=1-1/h+dh/(2*h**2)
zero(radial-angular-2*x/h)
# rho^2 R^theta_theta = -16 pi r^2 p = -4 P.
zero(angular+4*((1-h-x)/(2*h)))
# S5. With D zeta = g zeta, D(zeta p)/zeta has a fixed sign.
zero(g*p-(eps+p)*g+eps*g)
print('PASS conformal Ricci and pressure identities')

# S3, S8. Newtonian quadrupole, starting from the modified potential of
# Yip and Leung (2017), equations (21)-(25). Set Y = 2 + D log(H/m).
y,j,t=s.symbols('y j t')
n0=(1+s.sqrt(17))/2
cN=(4-n0)/(3*(1+n0))
zero(n0**2-n0-4)
zero(cN-(5*s.sqrt(17)-19)/12)
Y=y+2
DY=6-4*j-(1+2*j)*y-y*y
zero(DY-(4+(3-2*j)*Y-Y**2))
zero(DY.subs({j:3,y:-1}))
zero(DY.subs({j:1,y:n0-2}))
V=(4-t)/(1+t)
zero(V.subs(t,3*cN)-n0)
DV=s.diff(V,t)*5*t*(j-1)
zero(DV-DY-(3-2*j-V-Y)*(V-Y)-j*(V**2-V-4))
zero((4-V)/(1+V)-t)
e0=4-n0
d0=s.integrate(6*t**2*(1-t)**2,(t,0,1))
zero(d0-R(1,5))
zero(e0/(15*(1-d0*e0))-cN)
print('PASS Newtonian comparison, sharp coefficient and GR weak-field limit')
