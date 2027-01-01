// Modular root and lift generation adapted from the earlier two-orientation scanner.
#pragma once
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <thread>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error "Keep all verification assertions enabled"
#endif
using namespace std;
using U=uint64_t;
using N=__uint128_t;

constexpr unsigned P=1u<<20;
constexpr N top=N(1)<<100;
struct Row {U y,z,n;};
struct Progression {U p,r; int lift;};
static vector<unsigned> primes;
static N cube(N a){return a*a*a;}
static U modpow(U a,U n,U p){
    U r=1;
    for(;n;n>>=1,a=a*a%p)if(n&1)r=r*a%p;
    return r;
}
struct Roots { U v[3]={}; int size=0; };
static Roots solve(U k,U p){ // k r^3=1 in F_p
    Roots out;
    if(k==0)return out;
    const U target=modpow(k,p-2,p);
    if(p==3||p==2)out.v[out.size++]=target;
    else if(p%3==2)out.v[out.size++]=modpow(target,(2*p-1)/3,p);
    else {
        if(modpow(target,(p-1)/3,p)!=1)return out;
        U d=p-1;
        while(d%3==0)d/=3;
        const U l=(p-1)/d;
        U g=2;
        while(modpow(g,(p-1)/3,p)==1)++g;
        U h=modpow(g,d,p);
        U x=modpow(target,(d%3==1?2*d+1:d+1)/3,p);
        // x^3/target has order dividing l. h spans that subgroup.
        for(U i=0;i<l;++i){
            if(x*x%p*x%p==target){assert(out.size<3); out.v[out.size++]=x;}
            x=x*h%p;
        }
        assert(out.size==3&&out.v[0]!=out.v[1]&&out.v[1]!=out.v[2]&&out.v[2]!=out.v[0]);
    }
    for(int j=0;j<out.size;++j){
        U x=out.v[j];assert(x>0&&x<p&&x*x%p*x%p*k%p==1);
    }
    return out;
}
static void prepare(N k,U limit,int sign,vector<Progression>& hits){
    hits.clear();
    for(U p:primes){
        if(p>limit)break;
        U p2=p*p, a=k%p2;
        auto roots=solve(a%p,p);
        for(int j=0;j<roots.size;++j){
            U r=roots.v[j]; if(sign>0)r=p-r;
            U res=U((a*cube(r))%p2);
            U t=(res+(sign==1?1:p2-1))%p2; // k r^3 + sign
            assert(t%p==0);
            int lift=-1;
            if(p==3){ if(t==0)lift=-2; }
            else{
                // k r^3 = -sign. Its derivative is -sign * 3/r modulo p.
                U inv3=(p%3==1?2*p+1:p+1)/3;
                U idx=t/p*r%p*inv3%p;
                if(sign<0)idx=(p-idx)%p;
                lift=int(idx);
                U u=r+p*idx;
                assert((N(a)*u%p2*u%p2*u+(sign==1?1:p2-1))%p2==0);
            }
            hits.push_back({p,r,lift});
        }
    }
}
