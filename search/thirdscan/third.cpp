
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <string>
#include <thread>
#include <tuple>
#include <vector>

using namespace std;
using U=unsigned __int128;
using V=uint64_t;
using I=uint32_t;
constexpr I top=1<<20, tableLimit=16384, segment=1<<20;
constexpr V jobSize=V(1)<<27;

U cube(V x){return U(x)*x*x;}
U fifth(V x){return cube(x)*x*x;}
U eighth(V x){U y=cube(x)*x;return y*y;}
I cut(U n){
    I l=0,r=top;
    while(l+1<r){I m=(l+r)/2;if(fifth(m)<=n)l=m;else r=m;}
    assert(fifth(l)<=n && n<fifth(r));
    return l;
}
// w <= 2^100, y <= 300000; compare w * (w*y) and 2^bits as three limbs.
bool fits(U w,V y,int bits){
    if(w>(U(1)<<100))return false;
    U v=w*y, a=U(V(w))*V(v);
    U b=(a>>64)+(w>>64)*V(v)+(v>>64)*V(w);
    U c=(b>>64)+(w>>64)*(v>>64);
    U d=(b<<64)+V(a);
    if(bits<128)return c==0 && d<=(U(1)<<bits);
    U bound=U(1)<<(bits-128);
    return c<bound || (c==bound && !d);
}
struct Job{U coeff;V lo,hi;I y,z;};
vector<Job> jobs;
V rows=0, expected=0;
void generate(int bits){
    vector<bool> squarefree(300001,true);
    for(I i=2;i*i<=300000;i++)
        for(I j=i*i;j<=300000;j+=i*i)squarefree[j]=false;
    for(I z=1;fits(eighth(z),1,bits);++z)if(squarefree.at(z)){
        U b=eighth(z);
        for(I y=1;fits(b*fifth(y),y,bits);++y)
            if(squarefree.at(y) && gcd(y,z)==1){
                U k=b*fifth(y),coeff=cube(y)*y*fifth(z);
                V l=1,r=2;while(fits(k*cube(r),y,bits))l=r,r*=2;
                while(l+1<r){V m=(l+r)/2;if(fits(k*cube(m),y,bits))l=m;else r=m;}
                V start=coeff==1?2:1;
                if(l<start)continue;
                ++rows; expected+=l-start+1;
                for(V x=start;x<=l;x+=jobSize)jobs.push_back({coeff,x,min(l,x+jobSize-1),y,z});
            }
    }
}
I modpow(V x,I e,I p){
    V t=1;
    while(e){if(e%2)t=t*x%p;x=x*x%p;e>>=1;}
    return I(t);
}
struct Prime{
    I p,w=1,g=1,e,steps=1;
    vector<uint16_t> roots;
    Prime(I q):p(q){
        I m=p-1;
        while(m%3==0)m/=3;
        e=((m%3==1?m:2*m)-1)/3;
        if(p%3==1){
            steps=(p-1)/m/3;
            for(I j=2;w==1;++j){w=modpow(j,(p-1)/3,p);g=modpow(j,m,p);}
        }
        if(p<=tableLimit){
            vector<I> inverse(p);inverse[1]=1;
            roots.resize(p);
            for(I i=2;i<p;i++)inverse[i]=p-V(p/i)*inverse[p%i]%p;
            for(V r=1;r<p;++r)roots[inverse[r*r%p*r%p]]=r;
        }
    }
    I solve(I c)const{
        if(!c || c==1)return c;
        V r=modpow(c,e,p);
        if(p%3!=1)return r;
        V s=r*r%p*r%p*c%p, h=V(g)*g%p*g%p;
        for(I j=0;j<steps;j++){
            if(s==1)return r;
            s=s*h%p;r=r*g%p;
        }
        return 0;
    }
    I root(I c)const{return roots.empty()?solve(c):roots[c];}
};
vector<Prime> primes;
constexpr I mod1=64*7*9*13, mod2=19*31*37*43;
uint8_t mask1[mod1],mask2[mod2];
void masks(uint8_t *a,I m){
    for(V t=0;t<m;++t){a[t*t%m]|=1;a[t*t%m*t%m]|=2;}
}
void init(){
    vector<bool> good(top,true);
    primes.reserve(85000);
    for(I p=2;p<top;p++)if(good[p]){
        primes.emplace_back(p);
        for(I k=p+p;k<top;k+=p)good[k]=false;
    }
    masks(mask1,mod1);masks(mask2,mod2);
}
template<int k> bool perfect(U n){
    int b=n>>64?128-__builtin_clzll(n>>64):64-__builtin_clzll(n);
    V x=V(1)<<((b+k-1)/k);
    for(;;){
        U d=k==2?U(x):U(x)*x;
        V y=((k-1)*x+V(n/d))/k;
        if(y>=x)return d*x==n;
        x=y;
    }
}
bool accept(U n){
    if(n==1)return true;
    I m=mask1[n%mod1];if(!m)return false;
    m&=mask2[n%mod2];
    return ((m&1)&&perfect<2>(n))||((m&2)&&perfect<3>(n));
}
struct Line{V next;I p;};
struct Twice{V next,step;I p;};
V first(V r,V step,V lo){return r>=lo?r:r+(lo-r+step-1)/step*step;}
using Hit=tuple<V,I,I>;
struct Worker{
    vector<Line> lines;
    vector<Twice> twice;
    vector<uint8_t> flag=vector<uint8_t>(segment);
    vector<U> rem=vector<U>(segment);
    vector<Hit> hits;
    V visited=0, survivors=0, dirty=0;
    void sieve(Job J){
        auto [c,lo,hi,y,z]=J;
        I L=cut(c*cube(hi)-1);
        lines.clear();twice.clear();
        for(auto &P:primes){
            I p=P.p;if(p>L)break;
            I cp=c>>64?c%p:V(c)%p;
            I r=P.root(cp);if(!r)continue;
            I start=r;
            do{
                V x=first(r,p,lo);
                if(x<=hi){
                    lines.push_back({x,p});
                    V pp=V(p)*p;
                    V beta=(c%pp*(cube(r)%pp)%pp)/p;
                    if(p==3){
                        if(!beta)twice.push_back({x,p,p});
                    }else{
                        V inv=(p%3==1?2*p+1:p+1)/3;
                        V lift=(p-beta)*r%p*inv%p;
                        V x2=first(r+lift*p,pp,lo);
                        if(x2<=hi)twice.push_back({x2,pp,p});
                    }
                }
                r=V(r)*P.w%p;
            }while(r!=start);
        }
        visited+=hi-lo+1;
        for(V l=lo;l<=hi;l+=segment){
            V len=min<V>(segment,hi-l+1);
            auto a=flag.data();
            memset(a,0,len);
            for(auto &b:lines){
                V j=b.next-l;
                for(;j<len;j+=b.p)++a[j];
                b.next=l+j;
            }
            for(auto &b:twice){
                V j=b.next-l;
                for(;j<len;j+=b.step)--a[j];
            }
            for(auto &b:twice){
                V j=b.next-l;
                for(;j<len;j+=b.step)if(a[j]==0||a[j]==255){
                    U val;
                    if(a[j]==0){a[j]=255;val=c*cube(j+l)-1;}
                    else val=rem[j];
                    val/=V(b.p)*b.p;
                    while(val%b.p==0)val/=b.p;
                    rem[j]=val;
                }
                b.next=l+j;
            }
            for(V j=0;j<len;j++)if(a[j]==0||a[j]==255){
                ++survivors;dirty+=a[j]!=0;
                U n=a[j]?rem[j]:c*cube(j+l)-1;
                if(accept(n))hits.emplace_back(l+j,y,z);
            }
        }
    }
};

void rowChecks();
void controls();
int main(int argc,char**argv){
    init();
    if(argc==2 && string(argv[1])=="test"){controls();return 0;}
    int bits=argc>1?stoi(argv[1]):200;
    int threads=argc>2?stoi(argv[2]):4;
    assert(bits>=6 && bits<=200 && threads>=1 && threads<=16);
    generate(bits);
    cout<<"bits "<<bits<<" threads "<<threads<<" rows "<<rows<<" jobs "<<jobs.size()<<" expected "<<expected<<endl;
    atomic<size_t> next{0};
    vector<Worker> workers(threads);
    vector<thread> pool;
    for(int i=0;i<threads;i++)pool.emplace_back([&,i]{
        for(;;){
            size_t j=next.fetch_add(1);if(j>=jobs.size())break;
            workers[i].sieve(jobs[j]);
        }
    });
    for(auto &t:pool)t.join();
    V seen=0,survivors=0,dirty=0;
    vector<Hit> hits;
    for(auto &w:workers){
        seen+=w.visited;survivors+=w.survivors;dirty+=w.dirty;
        hits.insert(hits.end(),w.hits.begin(),w.hits.end());
    }
    assert(seen==expected);
    cout<<"visited "<<seen<<" survivors "<<survivors<<" stripped "<<dirty<<" hits "<<hits.size()<<endl;
    sort(hits.begin(),hits.end());
    for(auto [x,y,z]:hits)cout<<"hit x="<<x<<" y="<<y<<" z="<<z<<endl;
    return !hits.empty();
}

// Small controls use explicit trial factorization. No modular-root oracle needed.
bool squareFreeSmall(V n){
    for(V t=2;t*t<=n;t++)if(n%(t*t)==0)return false;
    return true;
}
bool powerfulSmall(V n){
    assert(n>0);
    for(V t=2;t*t<=n;t++)if(n%t==0){
        n/=t;if(n%t)return false;
        do n/=t;while(n%t==0);
    }
    return n==1;
}
void controls(){
    Worker w;V directChecks=0,positive=0;
    for(V c=1;c<=127;++c){
        V lo=c==1?2:1;
        w.hits.clear(); w.sieve({c,lo,250,1,1});
        vector<Hit> answer;
        for(V x=lo;x<=250;x++){
            ++directChecks;
            if(powerfulSmall(x*x*x*c-1)){++positive;answer.emplace_back(x,1,1);}
        }
        assert(w.hits==answer);
    }
    assert(positive>=4);
    cout<<"synthetic comparison by trial factorization "<<directChecks<<" checks; "<<positive<<" positives"<<endl;
    int bits=72;
    generate(bits);
    vector<Hit> got,want,actualHits;
    U B=U(1)<<bits;
    for(auto J:jobs){
        for(V x=J.lo;x<=J.hi;x++)got.emplace_back(x,J.y,J.z);
        assert(J.coeff==U(J.y)*J.y*J.y*J.y*J.z*J.z*J.z*J.z*J.z);
        assert(J.coeff*cube(J.hi)<=(U(1)<<36));
    }
    // Loop order x, y, z. Direct monomial comparisons fit in U at bits=72.
    for(V x=1;x<=4096;x++){
        U x6=U(x)*x*x*x*x*x;
        for(V y=1;;++y){
            U xy=x6;
            for(int j=0;j<11;j++)xy*=y;
            if(xy>B)break;
            for(V z=1;;++z){
                U xyz=xy;
                for(int j=0;j<16;j++)xyz*=z;
                if(xyz>B)break;
                if(x*y*z==1 || !squareFreeSmall(y*z))continue;
                want.emplace_back(x,y,z);
                V a=x*x*x*y*y*y*y*z*z*z*z*z;
                if(powerfulSmall(a-1))actualHits.emplace_back(x,y,z);
            }
        }
    }
    sort(got.begin(),got.end());
    assert(got==want && got.size()==expected);
    w.hits.clear();for(auto J:jobs)w.sieve(J);sort(w.hits.begin(),w.hits.end());
    assert(w.hits==actualHits);
    cout<<"all triples at 72 bits, direct enumeration and direct factorization "<<want.size()<<" hits "<<actualHits.size()<<endl;
    // Check large power-of-two boundaries and neighboring arguments.
    for(I i=1;i<=100;++i){
        U k=U(1)<<i;
        assert(fits(k,1,2*i)&&!fits(k+1,1,2*i)&&fits(k-1,1,2*i));
        assert(!fits(k,1,2*i-1));
    }
    for(V y=1;y<=300000;y*=2){
        int b=__builtin_ctzll(y);
        U k=U(1)<<((200-b)/2);
        int bits2=2*((200-b)/2)+b;
        assert(fits(k,y,bits2)&&!fits(k+1,y,bits2)&&fits(k-1,y,bits2));
    }
    assert(cut((U(1)<<100)-1)==top-1);
    for(V t=2;t<top;t+=101){
        U c=cube(t);
        assert(cut(c*t*t)==t && cut(c*t*t-1)==t-1);
        assert(perfect<3>(c)&&!perfect<3>(c-1)&&!perfect<3>(c+1));
        V s=(V(1)<<50)-t; U sq=U(s)*s;
        assert(perfect<2>(sq)&&!perfect<2>(sq-1)&&!perfect<2>(sq+1));
        assert(accept(c)&&accept(sq));
    }
    cout<<"boundary, perfect-power and residue controls passed"<<endl;
    // Directly count inverse-cube preimages at small primes. Compare both algorithms.
    V rootsChecked=0,largePlanted=0,largeMixed=0;
    for(auto &P:primes){
        I p=P.p;
        if(p<300){
            for(V c=1;c<p;++c){
                int count=0;
                for(V x=1;x<p;++x)count+=x*x*x*c%p==1;
                for(V r:{P.root(c),P.solve(c)}){
                    if(count==0)assert(r==0);
                    else {
                        assert(count==(P.w==1?1:3));
                        assert(r*r*r*c%p==1);
                    }
                }
                ++rootsChecked;
            }
        }
        // Test existence and distinctness of all roots for constructed residues at every prime.
        for(I x:{1u,3u,127u,92384u}){
            if(x%p==0)continue;
            V d=cube(x)%p;
            // Euclidean algorithm for the inverse.
            int64_t a=p,b=d,u=0,v=1;
            while(b){int64_t q=a/b; a-=q*b;swap(a,b);u-=q*v;swap(u,v);}
            I c=(u+p)%p;assert(d*c%p==1);
            I r=P.root(c);assert(r>0&&r<p);
            int count=0,seen=0;I j=r;
            do{
                assert(cube(j)*c%p==1);
                seen+=j==x%p;
                ++count;assert(count<=3);j=V(j)*P.w%p;
            }while(j!=r);
            assert(seen==1 && count==(p%3==1?3:1));++largePlanted;
        }
        // Plant a powerful predecessor p^2*t^3 at x=5,
        // choosing t >= p so p is in the sieve. Also exercise the exceptional prime 3.
        if((p>1000000 || p%997>2) && p>100)continue;
        if(p==5)continue;
        V t=p+1;
        while((V(p)*p%125)*(t*t*t%125)%125!=124)++t;
        U n=cube(t)*p*p;
        assert(n<(U(1)<<100));
        w.hits.clear();
        w.sieve({(n+1)/125,5,5,1,1});
        assert(w.hits.size()==1);++largeMixed;
    }
    cout<<"all-residue direct tests "<<rootsChecked<<" planted modular tests "<<largePlanted
        <<" primes "<<primes.size()<<" planted p^2*t^3 tests "<<largeMixed<<endl;
    rowChecks();
    cout<<"PASS"<<endl;
}

// Independent fixed-200 comparison by repeated single-limb products.
// Product up to 2^200 is represented in four 64-bit words, little endian.
bool direct200(V x,V y,V z){
    V d[4]={1,0,0,0};
    for(int j=0;j<33;++j){
        V f=j<6?x:j<17?y:z;
        U carry=0;
        for(V &limb:d){
            U t=U(limb)*f+carry;
            limb=V(t);carry=t>>64;
        }
        if(carry||d[3]>256)return false;
    }
    return d[3]<256 || !(d[2]|d[1]|d[0]);
}
void rowChecks(){
    jobs.clear();rows=expected=0;
    generate(200);
    size_t j=0; V total=0,count=0;
    for(V z=1;z<8192;++z)
        for(V y=1;y<524288;++y){
            if(!direct200(1,y,z))break;
            if(!squareFreeSmall(y*z))continue;
            V start=y*z==1?2:1;
            V next=start;
            while(j<jobs.size() && jobs[j].y==y && jobs[j].z==z){
                auto J=jobs[j++];
                assert(J.lo==next && J.hi>=J.lo);
                assert(J.coeff==U(y)*y*y*y*z*z*z*z*z);
                next=J.hi+1;
            }
            assert(next>start && direct200(next-1,y,z) && !direct200(next,y,z));
            ++count;
            total+=next-start;
        }
    assert(count==rows&&total==expected&&j==jobs.size());
    cout<<"fixed-200 direct products and trial squarefreeness verified "<<count
        <<" rows "<<total<<" candidates"<<endl;
}
