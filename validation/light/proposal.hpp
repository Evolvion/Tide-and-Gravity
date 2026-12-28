#pragma once
#include "ball.hpp"
inline B rat(int a,int b){return B(a)/b;}
// Nonrigorous Taylor proposals. The verification uses the exact midpoint
// polynomial as a candidate and recomputes its residual from scratch.
namespace proposal {
constexpr int N=36;
using Seq=array<B,N+1>;
struct Node{
    Seq q;
    char op;
    int a,b;
};
static vector<Node> tape;
struct Symbol{
    int k;
    Symbol(char op,int a,int b):k(int(tape.size())){tape.push_back({{},op,a,b});}
    Symbol():Symbol(' ',0,0){}
    Symbol(int x):Symbol(){tape[k].q[0]=x;}
    explicit Symbol(const P&p):Symbol(){
        for(int i=0;i<=min(N,p.size());i++)tape[k].q[i]=p[i].mid();
    }
    Seq& get()const{return tape[k].q;}
    friend Symbol operator+(Symbol a,Symbol b){return Symbol('+',a.k,b.k);}
    friend Symbol operator-(Symbol a,Symbol b){return Symbol('-',a.k,b.k);}
    friend Symbol operator-(Symbol a){return 0-a;}
    friend Symbol operator*(Symbol a,Symbol b){return Symbol('*',a.k,b.k);}
    friend Symbol operator/(Symbol a,Symbol b){return Symbol('/',a.k,b.k);}
};
void eval(int n){
    for(auto& node:tape){
        if(node.op==' ')continue;
        auto& a=tape[node.a].q;
        auto& b=tape[node.b].q;
        auto& u=node.q[n];
        if(node.op=='+')u=a[n]+b[n];
        if(node.op=='-')u=a[n]-b[n];
        if(node.op=='*'){
            arb_zero(u.v);
            for(int j=0;j<=n;j++)arb_addmul(u.v,a[j].v,b[n-j].v,prec);
        }
        if(node.op=='/'){
            u=a[n];
            for(int j=1;j<=n;j++)arb_submul(u.v,b[j].v,node.q[n-j].v,prec);
            u=u/b[0];
        }
        u=u.mid();
    }
}
} // namespace proposal
