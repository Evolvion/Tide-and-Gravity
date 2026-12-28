#include "proposal.hpp"
#include <flint/arb_hypgeom.h>
// Regular-centre polynomial residuals in s=pc-p. Core and mantle have linear laws.
namespace radial {
constexpr int N=5;
template<class T>using V=array<T,N>;
using Y=V<B>;
using J=V<Y>;
B logB(B x){B y;arb_log(y.v,x.v,prec);return y;}
B expB(B x){B y;arb_exp(y.v,x.v,prec);return y;}
B larger(B a,B b){return a.upper()>b.upper()?a.upper():b.upper();}
struct Material {
    P s,p,e;
    B dt,k,wc;
    Material(B pc,B w0,B base,B kap,B left,B right):dt(left-right),k(kap),wc(w0){
        test(dt>0,"step");
        p=P(left);p.set(1,-dt);s=P(pc)-p;e=P(base)+P(k)*p;
    }
    bool centre()const{return arb_is_zero(s[0].v);}
};
template<class T>
V<T> rates(T s,T p,T e,T k,T wc,const V<T>& y){
    auto [S,h,R,v,c]=y;
    T X=s*S,U=h+p,H=e+p,f=1-2*X*h,K=f/(S*H*U),g=X*U/f;
    T w=wc+s*R;
    return {(2*K-1)*S,K*(e-3*h),
            -R-((4+g-2*p/U)*v+(1+H/U)*w)/H,
            K*(k*w-3*v)-k*s*v/H,
            K*(4/f+c*(3-2*(e+3*p)/U+(2+H/U)*g-c))};
}
J grad(const Material& d,const Y& y,bool point=false){
    B s=point?d.s[0]:d.s.box(),p=point?d.p[0]:d.p.box(),e=point?d.e[0]:d.e.box();
    J mat;
    for(int k=0;k<N;k++){
        V<Der<B>> u;
        for(int i=0;i<N;i++)u[i]={y[i],B(k==i)};
        auto f=rates<Der<B>>(s,p,e,d.k,d.wc,u);
        for(int i=0;i<N;i++)mat[i][k]=point?f[i].d:(k==i?f[i].d.upper():mag(f[i].d));
    }
    return mat;
}
Y initial(B pc,B ec,B wc){
    B h=ec/3,U=h+pc,H=ec+pc;
    return {2/(H*U),h,-(4-2*pc/U)-(1+H/U)*wc/H,H,1};
}
V<P> propose(const Material& d,Y start,int deg){
    using proposal::tape;
    using proposal::Symbol;
    using proposal::eval;
    test(deg<=proposal::N,"degree");
    tape.clear();tape.reserve(200);
    V<Symbol> y;
    for(int i=0;i<N;i++)y[i].get()[0]=start[i].mid();
    auto f=rates<Symbol>(Symbol(d.s),Symbol(d.p),Symbol(d.e),Symbol(P(d.k)),Symbol(P(d.wc)),y);
    bool centre=d.centre();
    J j;
    if(centre)j=grad(d,start,true);
    for(int n=0;n<deg;n++){
        eval(n);
        if(centre){
            const int order[]={1,0,3,2,4};
            int k=n+1;
            eval(k);
            for(int i:order){
                B a=f[i].get()[k];
                for(int l:order){if(i==l)break;a=a+j[i][l]*y[l].get()[k];}
                y[i].get()[k]=(a/(k-j[i][i])).mid();
            }
        }else for(int i=0;i<N;i++){
            B v=f[i].get()[n];
            v=(v-n*y[i].get()[n])/d.s[0];
            y[i].get()[n+1]=(d.dt*v/(n+1)).mid();
        }
    }
    V<P> z;
    for(int i=0;i<N;i++)for(int k=0;k<=deg;k++){
        test(arb_is_finite(y[i].get()[k].v),"invalid proposal");
        z[i].set(k,y[i].get()[k]);
    }
    return z;
}
Y defect(const Material& d,const V<P>& y,const Y& box){
    V<P> F;
    for(int i=0;i<N;i++)F[i]=d.s*y[i].diff()*P(B(1)/d.dt);
    auto& [S,h,R,v,c]=y;
    const P &s=d.s,&p=d.p,&e=d.e;
    P k=P(d.k),H=e+p,U=h+p,D=H*U,X=s*S,f=1-2*X*h,M=S*D,w=P(d.wc)+s*R;
    V<P> r={(F[0]+S)*D-2*f,
       F[1]*M-f*(e-3*h),
       (F[2]+R)*D*f+((4*U-2*p)*f+X*U*U)*v+(U+H)*f*w,
       F[3]*M-f*(k*w-3*v)+k*X*U*v,
       F[4]*M*U-4*U-c*(((3-c)*U-2*(e+3*p))*f+U*(2*U+H)*X)};
    B Hb=e.box()+p.box(),Ub=box[1]+p.box(),Db=Hb*Ub,Mb=box[0]*Db;
    B fb=1-2*s.box()*box[0]*box[1];
    test(Hb>0&&Ub>0&&fb>0,"regular background");
    Y den={Db,Mb,Db*fb,Mb,Mb*Ub};
    Y result;
    for(int i=0;i<N;i++){
        test(den[i]>0,"denominator");
        result[i]=(r[i].norm()/den[i]).upper();
    }
    return result;
}
const B tube("1e-10");
const B tiny("1e-54");
Y transport(const Y& in,const Y& err,const J& jac,B length,bool singular){
    Y r=in,end,fac,integ;
    for(int i=0;i<N;i++){
        B a=jac[i][i];
        if(singular){
            test(-a>0,"central damping");fac[i]=0;integ[i]=-1/a;
        }else if(arb_is_zero(a.v)){
            fac[i]=1;integ[i]=length;
        }else{
            fac[i]=expB(a*length);
            B t=a*length;arb_expm1(integ[i].v,t.v,prec);integ[i]=integ[i]/a;
        }
    }
    for(int it=0;it<100;it++){
        bool pass=true;
        for(int i=0;i<N;i++){
            B b=err[i];
            for(int k=0;k<N;k++)if(i!=k)b=b+jac[i][k]*r[k];
            B need=(fac[i]*in[i]+integ[i]*b).upper();
            end[i]=singular?larger(in[i],need):need;
            need=larger(in[i],need);
            if(!(r[i]>need)){
                r[i]=(need*rat(1001,1000)+tiny).upper();
                if(!(tube>r[i])){
                    cerr<<"component "<<i<<" radius "<<r[i]<<" in "<<in[i]<<" defect "<<err[i]<<" Jii "<<jac[i][i]<<endl;
                    test(false,"tube exceeded");
                }
                pass=false;
            }
        }
        if(pass)return end;
    }
    throw runtime_error("comparison did not close");
}
Y step(const Material& d,const Y& start,int degree){
    auto y=propose(d,start,degree);
    Y box,in,out;
    for(int i=0;i<N;i++){
        box[i]=y[i].box()+rad(tube);
        in[i]=mag(y[i][0]-start[i]);
        test(tube>in[i],"seam");
    }
    test(box[0]>0 && box[1]>0,"positive background");
    test(box[3]>0,"positive displacement");
    auto err=defect(d,y,box);
    auto j=grad(d,box);
    bool singular=d.centre();
    int parts=1;
    B len=d.dt;
    if(!singular){
        test(d.s[0]>0,"positive s");
        len=logB(1+d.dt/d.s[0]);
        if(10*d.dt>d.s[0])parts=10;
    }
    for(int part=0;part<parts;part++)in=transport(in,err,j,len/parts,singular);
    for(int i=0;i<N;i++)out[i]=y[i].val(1)+rad(in[i]);
    return out;
}
B hyp(int a,int b,int c,B z){
    B r;arb_hypgeom_2f1(r.v,B(a).v,B(b).v,B(c).v,z.v,0,prec);return r;
}
B lambda2(B C,B y){
    B f=1-2*C,g=C/f,gap=4+4*g-y;
    B d=power(f,3)*hyp(5,3,6,2*C)/5;
    test(gap>0&&1-d*gap>0,"regular ordinary tide");
    return power(f,3)*gap/(15*power(C,5)*(1-d*gap));
}
void star(){
    B pc=2,k=rat(101,100),delta=rat(1,10000),top=(1-delta)/(80-k);
    B ec=1+k*pc,wc=3*(pc+ec)/k;
    test(ec>pc,"strict DEC");
    auto y=initial(pc,ec,wc);
    auto evolve=[&](Y state,B start,B end,B base,B kap,int n){
        test(kap>1&&base+(kap-1)*end>0,"strict causality and DEC");
        for(int i=0;i<n;++i){
            Material d(pc,wc,base,kap,start-(start-end)*i/n,start-(start-end)*(i+1)/n);
            state=step(d,state,26);
        }
        return state;
    };
    y=evolve(y,pc,top,1,k,128);
    B wp=wc+(pc-top)*y[2],X=(pc-top)*y[0],Ct=X*y[1];
    B g=X*(y[1]+top)/(1-2*Ct);
    test(wp>0&&g>1,"positive core residual and interior field");
    int count=14;
    B unit=top/((1<<count)-1);
    for(int j=count-1;j>=0;--j)
        y=evolve(y,unit*((1<<(j+1))-1),unit*((1<<j)-1),delta,80,20);
    B C=pc*y[0]*y[1], w=wc+pc*y[2], L=lambda2(C,y[4]);
    test(w>0 && 1>3*C && g>1,"radial sign and two crossings");
    test(C>B("0.32034") && B("0.32035")>C,"compactness");
    test(L>B("2.24041") && B("2.24042")>L,"tidal response");
    cout<<"C="<<C.str(25)<<" Lambda="<<L.str(25)<<endl;
    cout<<"g_join="<<g<<" w_s="<<w<<" H_xi_s="<<y[3]<<endl;
}
}
int main(){
    radial::star();
    cout<<"PASS"<<endl;
}
