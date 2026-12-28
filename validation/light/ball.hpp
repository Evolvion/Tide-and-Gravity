#pragma once
#include <flint/arb.h>
#include <flint/arb_poly.h>
#include <array>
#include <vector>
#include <stdexcept>
#include <iostream>
#include <iomanip>
#include <string>
#include <algorithm>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
void test(bool b,const char* msg){if(!b)throw runtime_error(msg);}
constexpr slong prec=224;
struct B {
    arb_t v;
    B(){arb_init(v);}
    B(int a):B(){arb_set_si(v,a);}
    B(double a):B(){arb_set_d(v,a);}
    explicit B(string s):B(){test(!arb_set_str(v,s.c_str(),prec),"invalid constant");}
    B(const B& a):B(){arb_set(v,a.v);}
    B(B&& a) noexcept:B(){arb_swap(v,a.v);}
    ~B(){arb_clear(v);}
    B& operator=(B a){arb_swap(v,a.v);return *this;}
    B mid()const{B r;arb_get_mid_arb(r.v,v);return r;}
    double top()const{
        arf_t h;arf_init(h);arb_get_ubound_arf(h,v,prec);
        double ans=arf_get_d(h,ARF_RND_CEIL);arf_clear(h);return ans;
    }
    B upper()const{
        B x;arb_get_ubound_arf(arb_midref(x.v),v,prec);return x;
    }
    string str(int n=14)const{
        char* s=arb_get_str(v,n,0);string out(s);flint_free(s);return out;
    }
    friend B operator+(const B&a,const B&b){B r;arb_add(r.v,a.v,b.v,prec);return r;}
    friend B operator-(const B&a,const B&b){B r;arb_sub(r.v,a.v,b.v,prec);return r;}
    friend B operator-(const B&a){B r;arb_neg(r.v,a.v);return r;}
    friend B operator*(const B&a,const B&b){B r;arb_mul(r.v,a.v,b.v,prec);return r;}
    friend B operator/(const B&a,const B&b){B r;arb_div(r.v,a.v,b.v,prec);return r;}
    friend bool operator>(const B&a,const B&b){return arb_gt(a.v,b.v);}
    friend B abs(const B&a){B r;arb_abs(r.v,a.v);return r;}
    friend ostream& operator<<(ostream& o,const B&a){return o<<a.str();}
};
B root(B a,int n){B r;arb_root_ui(r.v,a.v,n,prec);return r;}
B hull(B a,B b){B q;arb_union(q.v,a.v,b.v,prec);return q;}
B rad(B a){B b;arb_add_error(b.v,a.v);return b;}
B mag(const B& a){return abs(a).upper();}
template<class T> T power(T x,int k){
    if(k==0)return T(1);
    if(k==1)return x;
    auto q=power(x*x,k/2);
    return k&1?q*x:q;
}

// Full univariate polynomials over real balls. No terms are discarded.
struct P {
    arb_poly_t v;
    P(){arb_poly_init(v);}
    P(B a):P(){set(0,a);}
    P(int a):P(B(a)){}
    P(const P& a):P(){arb_poly_set(v,a.v);}
    P(P&&a) noexcept:P(){arb_poly_swap(v,a.v);}
    P& operator=(P a){arb_poly_swap(v,a.v);return *this;}
    ~P(){arb_poly_clear(v);}
    void set(int j,const B&a){arb_poly_set_coeff_arb(v,j,a.v);}
    B operator[](int j)const{B b;arb_poly_get_coeff_arb(b.v,v,j);return b;}
    int size()const{return int(arb_poly_length(v));}
    B val(B t)const{B b;arb_poly_evaluate(b.v,v,t.v,prec);return b;}
    B norm()const{
        B r;
        for(int j=0;j<size();++j)r=r+mag((*this)[j]);
        return r.upper();
    }
    B box()const{
        B x;
        for(int j=size()-1;j>=0;--j)x=(*this)[j]+x*hull(0,1);
        return x;
    }
    P diff()const{P p;arb_poly_derivative(p.v,v,prec);return p;}
    P midpoint()const{P p;for(int j=0;j<size();++j)p.set(j,(*this)[j].mid());return p;}
    friend P operator+(const P&a,const P&b){P r;arb_poly_add(r.v,a.v,b.v,prec);return r;}
    friend P operator-(const P&a,const P&b){P r;arb_poly_sub(r.v,a.v,b.v,prec);return r;}
    friend P operator-(const P&a){P r;arb_poly_neg(r.v,a.v);return r;}
    friend P operator*(const P&a,const P&b){P r;arb_poly_mul(r.v,a.v,b.v,prec);return r;}
};

template<class T> struct Der {
    T v,d;
    Der():v(0),d(0){}
    Der(int x):v(x),d(0){}
    Der(T x,T dx=0):v(x),d(dx){}
    friend Der operator+(Der a,Der b){return {a.v+b.v,a.d+b.d};}
    friend Der operator-(Der a){return {-a.v,-a.d};}
    friend Der operator-(Der a,Der b){return a+(-b);}
    friend Der operator*(Der a,Der b){return {a.v*b.v,a.v*b.d+a.d*b.v};}
    friend Der operator/(Der a,Der b){
        T val=a.v/b.v;
        return {val,(a.d-val*b.d)/b.v};
    }
};
