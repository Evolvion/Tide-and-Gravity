// Independent check of Figure 1. Integrate the projected tidal flux in
// enthalpy. The pressure calculation in peak.cpp uses the raw metric tide.
// Input: the same piecewise linear equation of state and central pressures.
#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
struct State { double V, u, U; }; // 4 pi r^2 in scaled units, m/r, flux U of Eq. (7)
struct Matter { double p,e; };
void require(bool ok){if(!ok) throw runtime_error("unphysical or unresolved integration");}
double field(State y, Matter m) {return (y.u+y.V*m.p)/(1-2*y.u);}
double slope(State y, Matter m) {
    double g=field(y,m);
    return (1+g)*(y.V*m.e-y.u)+2*y.V*m.p-g*(y.u+y.V*m.p);
}
State rate(State y,Matter m) {
    const auto [v,u,U]=y;
    double f=1-2*u,g=field(y,m),q=1+g,x=(g/q)*(g/q),r=1/(sqrt(f)*q);
    require(g>0 && f>0 && U>0);
    return {2*v/g,(v*m.e-u)/g,q/g*(4*x/r+U-r*r*r*U*U/x)};
}
State step(State y,State k,double t){return {y.V+t*k.V,y.u+t*k.u,y.U+t*k.U};}
struct Edge {
    Matter low,high;
    double k,depth;
    Edge(Matter l,Matter h):low(l),high(h) {
        k=(h.e-l.e)/(h.p-l.p);
        depth=log1p((1+k)*(h.p-l.p)/(l.e+l.p))/(1+k);
        require(depth>0 && k>0);
    }
    Matter at(double a)const {
        if(a<=0) return low;
        if(a>=depth) return high;
        double dp=(low.p+low.e)*expm1((1+k)*a)/(1+k);
        return {low.p+dp,low.e+k*dp};
    }
    State move(State y,double a,double b)const {
        double t=a-b;
        Matter mid=at((a+b)/2);
        State k1=rate(y,at(a)),k2=rate(step(y,k1,t/2),mid);
        State k3=rate(step(y,k2,t/2),mid),k4=rate(step(y,k3,t),at(b));
        return step(step(step(step(y,k1,t/6),k2,t/3),k3,t/3),k4,t/6);
    }
};
void run(const vector<Matter>& law,double pc,int n) {
    auto t=lower_bound(law.begin(),law.end(),pc,[](Matter a,double p){return a.p<p;});
    require(t>law.begin() && t!=law.end());
    Matter l=*(t-1),c={pc,l.e+(t->e-l.e)*((pc-l.p)/(t->p-l.p))};
    Edge seg(l,c);
    double tau=min(.02*seg.depth,1.e-8/(n*n));
    double a=seg.depth-tau,V=2*tau/(c.e/3+pc);
    double u=V*(c.e/3-seg.k*(c.e+pc)*tau/5),s=u+V*seg.at(a).p;
    State y={V,u,s*s/sqrt(1-2*u)};
    double best=field(y,seg.at(a)),vpeak=V;
    auto visit=[&](State z,Matter m) {
        if(double v=field(z,m);v>best) {best=v;vpeak=z.V;}
    };
    for(;;) {
        while(a>0){
            double b=max(0.,a-min(seg.depth/n,.018*tau/n));
            require(a>b);
            State z=seg.move(y,a,b);
            if(slope(y,seg.at(a))>0 && slope(z,seg.at(b))<0) {
                double left=a,right=b;
                for(int j=0;j<39;j++){
                    double m=.5*(left+right);
                    if(slope(seg.move(y,a,m),seg.at(m))>0) left=m;
                    else right=m;
                }
                visit(seg.move(y,a,left),seg.at(left));
            }
            visit(z,seg.at(b));
            y=z;tau+=a-b;a=b;
        }
        if(--t==law.begin())break;
        seg=Edge(*(t-1),*t);
        a=seg.depth;
    }
    double Y=y.U*sqrt(1-2*y.u)/(y.u*y.u);
    cout<<setprecision(17)<<best<<" "<<sqrt(vpeak/y.V)<<" "<<y.u<<" "<<Y<<"\n";
}
int main(){
    int n,m;
    while(cin>>n>>m) {
        vector<Matter> law(n);
        for(auto& a:law)cin>>a.p>>a.e;
        for(int i=0;i<m;i++){
            double pc;cin>>pc;
            for(int j:{2,5})run(law,pc,j);
        }
    }
}
