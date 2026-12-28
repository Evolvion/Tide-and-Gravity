// Primary polygonal law supplied by tables.py. Independent variable is
// the fractional linear pressure drop on one polygon edge. No flux state.
#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using std::max;
using std::min;
void check(bool pass,const char* msg){if(!pass)throw std::runtime_error(msg);}
struct Node {double p,e;};
struct State{
    double x,h,y; // 4 pi r^2 in density units, m/(r x), raw D log H
    State operator+(const State& b)const{return {x+b.x,h+b.h,y+b.y};}
    State operator*(double a)const{return {x*a,h*a,y*a};}
};
struct Point {
    State w;
    Node n;
    double g, N;
    Point(const State& a,Node v):w(a),n(v){
        const double f=1-2*a.x*a.h;
        check(f>0 && a.h>0 && a.x>0 && std::isfinite(a.y),"bad metric state");
        g=a.x*(a.h+v.p)/f;
        N=(1+g)*v.e+(2-g)*v.p-(1+2*g)*a.h;
    }
};
struct Edge {
    Node lo,hi;
    double dp,de;
    Edge(Node l,Node h):lo(l),hi(h),dp(h.p-l.p),de(h.e-l.e){
        check(dp>0 && de>0 && l.e>0 && l.p>=0,"nonmonotone material");
    }
    Node node(double t)const{
        if(t<=0)return hi;
        if(t>=1)return lo;
        return {lo.p+(1-t)*dp,lo.e+(1-t)*de};
    }
    State rhs(double t,State a)const{
        const auto [p,e]=node(t);
        const auto [x,h,y]=a;
        const double f=1-2*x*h, s=h+p, g=x*s/f, v=dp/((e+p)*g);
        return {2*v*x, v*(e-3*h),
                v*(-y*y+((6-x*(5*e+9*p))-(1+x*(p-e))*y)/f+4*g*g)-de/s};
    }
    // Fifth-order Dormand-Prince step. Each stage stays on the same edge.
    State step(double t,const State& v,double d)const{
        State a=rhs(t,v);
        State b=rhs(t+d/5,v+a*(d/5));
        State c=rhs(t+3*d/10,v+(a*(3./40)+b*(9./40))*d);
        State k=rhs(t+4*d/5,v+(a*(44./45)+b*(-56./15)+c*(32./9))*d);
        State l=rhs(t+8*d/9,v+(a*(19372./6561)+b*(-25360./2187)
                               +c*(64448./6561)+k*(-212./729))*d);
        State m=rhs(t+d,v+(a*(9017./3168)+b*(-355./33)+c*(46732./5247)
                            +k*(49./176)+l*(-5103./18656))*d);
        return v+(a*(35./384)+c*(500./1113)+k*(125./192)+l*(-2187./6784)
                  +m*(11./84))*d;
    }
};
struct Search {
    Point best;
    int steps=0,splits=0,maxdepth=0, maxima=0,minima=0;
    double largest_residual=0;
    double grid_max=0,min_knot_slope=std::numeric_limits<double>::infinity();
    double first_peak=0,first_x=0,last_peak=0,last_x=0;
    const char* kind="grid";
    explicit Search(Point x):best(x){}
    void candidate(Point v,const char* type){
        if(v.g>best.g){best=v;kind=type;}
    }
    void edge(const Edge& seg,double t,double t1,Point left,Point right,int depth=0){
        // Diagnostic ranges use floating-point endpoints, not outward enclosures.
        // On this edge x increases, h and p decrease. Dg = x N/f.
        const double Xl=left.w.x, Xr=right.w.x;
        const double hl=min(left.w.h,right.w.h), hr=max(left.w.h,right.w.h);
        const double el=right.n.e, er=left.n.e, pl=right.n.p, pr=left.n.p;
        const double gl=Xl*(hl+pl)/(1-2*Xl*hl);
        const double gr=Xr*(hr+pr)/(1-2*Xr*hr);
        check(gl>0 && gr>=gl && gr<2,"field range");
        maxdepth=max(depth,maxdepth);
        if((1+gl)*el+(2-gr)*pl>(1+2*gr)*hr ||
           (1+gr)*er+(2-gl)*pr<(1+2*gl)*hl){
            check((left.N>0)==(right.N>0),"screen lost root");
            return;
        }
        // At any root of N, DN/(e+p)=2-g+g^2-kg(1+g)+4(1-g)p/(e+p).
        // If that expression has one strict sign, there is at most one root.
        const double k=seg.de/seg.dp;
        const double sl=pl/(el+pl), sr=pr/(er+pr);
        const double dl=2-gr+gl*gl-k*gr*(1+gr)+4*min((1-gr)*sl,(1-gr)*sr);
        const double dr=2-gl+gr*gr-k*gl*(1+gl)+4*max((1-gl)*sl,(1-gl)*sr);
        if(dl>0 || dr<0){
            if((left.N>0)==(right.N>0))return;
            const bool falling=left.N>0;
            check((falling && dr<0)||(!falling && dl>0),"wrong crossing direction");
            if(!falling){++minima;return;}
            ++maxima;
            double lo=t,hi=t1;
            for(int j=0;j<52;j++){
                const double u=(lo+hi)/2;
                Point m(seg.step(t,left.w,u-t),seg.node(u));
                if(m.N>0)lo=u;else hi=u;
            }
            const double u=(lo+hi)/2;
            Point m(seg.step(t,left.w,u-t),seg.node(u));
            const double residual=std::abs(m.N/(m.n.p+m.w.h)); // |D log g|
            largest_residual=max(largest_residual,residual);
            if(maxima==1){first_peak=m.g;first_x=m.w.x;}
            last_peak=m.g;last_x=m.w.x;
            candidate(m,"stationary");
            return;
        }
        const double u=(t+t1)/2;
        check(depth<32 && u>t && u<t1,"unresolved stationary candidate");
        ++splits;
        Point m(seg.step(t,left.w,u-t),seg.node(u));
        grid_max=max(grid_max,m.g);
        edge(seg,t,u,left,m,depth+1);
        edge(seg,u,t1,m,right,depth+1);
    }
};
// Positive exterior series, with the reset already applied to y.
double love(double C,double y){
    const double z=2*C,f=1-z;
    double term=1,F=1,M=0;
    for(int j=1;j<=1000;j++){
        term*=z*(j+2)/(j+5);
        F+=term;M+=j*term;
        if(j*term<2.e-18*F)break;
    }
    const double yg=2+z/f, yd=-3-z/f-M/F;
    check(yg>y && y>yd,"tidal branch");
    return f*f*(yg-y)/(3*std::pow(C,5)*F*(y-yd));
}
void run(const std::vector<Node>& p,double pc,int refine){
    size_t i=1;
    while(i<p.size() && p[i].p<pc)++i;
    check(i<p.size(),"central pressure off table");
    Node top=p[i];
    if(pc<top.p)top={pc,p[i-1].e+(top.e-p[i-1].e)*((pc-p[i-1].p)/(top.p-p[i-1].p))};
    const Edge core(p[i-1],top);
    const double H=top.e+pc, h0=top.e/3,A=h0+pc,k=core.de/core.dp;
    const double v0=min(core.dp*.015,H*1.e-7/(refine*refine*(1+k)));
    double t=v0/core.dp;
    const double alpha=2/(H*A);
    const double beta=.5*((1+k)/H+(k/5+1)/A-2*alpha*h0);
    const double V=alpha*v0*(1+beta*v0);
    Point pos({V,h0-k*v0/5,2-V*(h0+11*pc+H*k)/7},core.node(t));
    Search search(pos);
    while(i>0){
        Edge e(p[i-1],top);
        while(t<1){
            auto n=e.node(t);
            const double depth=(pc-top.p)+t*e.dp;
            const double dt=min({1.,.09*depth/e.dp,.065*(n.e+n.p)/(e.dp+e.de)})/refine;
            const double end=t+dt>1-2.e-15?1.:t+dt;
            check(end>t && ++search.steps<2000000,"step underflow");
            Point post(e.step(t,pos.w,end-t),e.node(end));
            search.edge(e,t,end,pos,post);
            search.grid_max=max(search.grid_max,post.g);
            if(end==1 && i==1) search.candidate(post,"surface");
            if(end==1 && i>1) search.min_knot_slope=min(search.min_knot_slope,
                                     std::abs(post.N/(post.n.p+post.w.h)));
            pos=post;t=end;
        }
        top=p[--i];t=0;
    }
    const double C=pos.w.x*pos.w.h;
    const double R=std::sqrt(pos.w.x/(4*std::acos(-1.)))*29979245800./std::sqrt(6.67430e-8*1.e15)/1.e5;
    const double M=C*R*1.e5*std::pow(29979245800.,2)/(6.67430e-8*1.98841e33);
    const double y=pos.w.y-pos.n.e/pos.w.h;
    const auto& peak=search.best;
    // At a continuous EOS knot, g and Dg are continuous even if the sound
    // speed jumps. Exclude a stationary knot numerically. A rounded grid
    // value can tie an endpoint or a stationary value in the final bits.
    check(search.min_knot_slope>1.e-13,"near-stationary knot");
    check(search.grid_max<=peak.g+5.e-13,"grid peak exceeds event list");
    std::cout<<search.kind;
    for(double a:{M,R,C,love(C,y),peak.g, std::sqrt(peak.w.x/pos.w.x),peak.n.p/pc,
                  peak.w.x*peak.w.h,search.largest_residual,search.first_peak,
                  std::sqrt(search.first_x/pos.w.x),search.last_peak,
                  std::sqrt(search.last_x/pos.w.x),search.min_knot_slope,
                  peak.g-search.grid_max})std::cout<<" "<<a;
    std::cout<<" "<<search.maxima<<" "<<search.minima<<" "<<search.steps
             <<" "<<search.splits<<" "<<search.maxdepth<<"\n";
}
int main(){
    std::ios::sync_with_stdio(false);
    std::cout<<std::setprecision(17);
    try{
        int edges,stars;
        while(std::cin>>edges>>stars){
            std::vector<Node> data(edges);
            for(auto& row:data)check(bool(std::cin>>row.p>>row.e),"EOS input");
            for(int j=0;j<stars;j++){
                double pc;check(bool(std::cin>>pc),"pressure input");
                run(data,pc,3);run(data,pc,6);
            }
        }
        check(std::cin.eof(),"unexpected input");
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
