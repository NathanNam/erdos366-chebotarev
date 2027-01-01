// Strict positive predecessors. Uses integer fifth roots and Newton integer power tests.
#include "roots.hpp"
#include <chrono>
namespace alternate {
const auto began=chrono::steady_clock::now();
static atomic<U> done{0};
static void progress(U n){
    constexpr U quantum=500000000;
    const U d=done.fetch_add(n)+n;
    if(d/quantum!=(d-n)/quantum)
        cerr<<"predecessors "<<d<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-began).count()<<endl;
}
constexpr U BATCH=262144, SPAN=64*BATCH, M2=64*9*7*13;
array<unsigned char,M2> possible{};
static bool has_power(N q){
    assert(q>=1&&q<top);
    if(q==1)return true;
    const unsigned mask=possible[q%M2];
    if(!mask)return false;
    const int bits=q>>64?128-__builtin_clzll(U(q>>64)):64-__builtin_clzll(U(q));
    if(mask&1){
        U w=U(1)<<((bits+1)/2);
        for(;;){
            U t=(w+U(q/w))/2;
            if(t>=w)break;
            w=t;
        }
        if(N(w)*w==q)return true;
    }
    if(mask&2){
        U w=U(1)<<((bits+2)/3);
        for(;;){
            U t=(2*w+U(q/(N(w)*w)))/3;
            if(t>=w)break;
            w=t;
        }
        if(N(w)*w*w==q)return true;
    }
    return false;
}
static N fifth(U p){return N(p)*p*p*p*p;}
static U bound(N n){
    U l=0,h=U(1)<<20;
    while(l+1<h){
        U m=(l+h)/2;
        if(fifth(m)<=n)l=m;
        else h=m;
    }
    return l;
}
static bool small_check(N q,U cut){
    for(U p:primes){
        if(p>cut)break;
        if(q%p)continue;
        q/=p;
        if(q%p)return false;
        while(q%p==0)q/=p;
    }
    return has_power(q);
}
struct Task {N k;U start,stop;};
struct Totals {
    U count=0,direct=0;
    U nonsieved=0;
    vector<pair<N,N>> found;
};
static vector<Task> tasks;
static atomic<size_t> current{0};
static string digits(N x){
    string s;
    do {s.push_back('0'+int(x%10));x/=10;}while(x);
    std::reverse(s.begin(),s.end());
    return s;
}
static void traverse(Totals& t){
    vector<U> prod(BATCH);
    vector<Progression> roots;
    for(;;){
        const size_t j=current++;
        if(j>=tasks.size())return;
        const auto [k,begin,end]=tasks[j];
        const U maxx=end-1;
        const N ceiling=k*maxx*maxx*maxx-1;
        assert(ceiling<top);
        const U cut=bound(ceiling);
        assert(fifth(cut)<=ceiling&&fifth(cut+1)>ceiling&&cut<P);
        {
            const U start=begin+(k==1&&begin==1);
            t.count+=end-start;
            if(end-start<=256){
                t.direct+=end-start;
                for(U x=start;x<end;++x){
                    N a=k*x*x*x,b=a-1;
                    if(small_check(b,cut))t.found.push_back({a,b});
                }
                progress(end-start);
                continue;
            }
            prepare(k,cut,-1,roots);
            for(U lo=start;lo<end;lo+=BATCH){
                U hi=min(lo+BATCH,end);
                fill_n(prod.begin(),hi-lo,U(1));
                for(auto [p,r,lift]:roots){
                    const U first=(lo+p-1-r)/p;
                    U i=r+first*p-lo;
                    if(i>=hi-lo)continue;
                    if(lift==-2){
                        for(;i<hi-lo;i+=p)prod[i]*=p;
                    }else if(lift==-1){
                        for(;i<hi-lo;i+=p)prod[i]=0;
                    }else{
                        // Preserve just one residue in each group of p terms.
                        const U good=(first+2*p-1-U(lift))/p;
                        U keep=r+p*(U(lift)+(good-1)*p)-lo;
                        assert(keep<hi-lo+p*p);
                        for(;i<hi-lo;i+=p){
                            if(i==keep){prod[i]*=p; keep+=p*p;}
                            else prod[i]=0;
                        }
                    }
                }
                for(U i=0;i<hi-lo;++i){
                    U d=prod[i];
                    if(!d)continue;
                    ++t.nonsieved;
                    U x=i+lo;
                    N a=k*x*x*x,b=a-1;
                    assert(d<(U(1)<<50)&&b%(N(d)*d)==0);
                    N q=b/(N(d)*d);
                    while(d>1){
                        d=std::gcd(d,U(q%d));
                        q/=d;
                    }
                    if(has_power(q))t.found.push_back({a,b});
                }
            }
            progress(end-start);
        }
    }
}
static int execute(){
    for(U x=2;x<=(1u<<20);++x){
        bool prime=true;
        for(U p:primes){
            if(p*p>x)break;
            if(x%p==0){prime=false;break;}
        }
        if(prime)primes.push_back(unsigned(x));
    }
    for(U x=0;x<M2;++x){possible[x*x%M2]|=1;possible[x*x*x%M2]|=2;}
    U y,z,n,count=0,lines=0;
    while(cin>>y>>z>>n){
        ++lines;
        assert(y>=1&&y<(1u<<19)&&z>=1&&z<(1u<<13)&&y*z<(1u<<19)&&n>=1&&n<(U(1)<<34));
        N k=N(y*z)*(y*z)*(y*z)*(y*z)*z;
        assert(k>0&&k<=top/n/n/n);
        for(U lo=1;lo<=n;lo+=SPAN)tasks.push_back({k,lo,min(lo+SPAN,n+1)});
        count+=n;
    }
    assert(lines&&cin.eof());
    sort(tasks.begin(),tasks.end(),[](const auto& x,const auto& y){return x.stop-x.start>y.stop-y.start;});
    cout<<"Rows "<<lines<<" triples "<<count<<" alternate tasks "<<tasks.size()<<endl;
    constexpr int workers=4;
    array<Totals,workers> acc{};
    array<thread,workers> threads;
    for(int i=0;i<workers;++i)threads[i]=thread(traverse,ref(acc[i]));
    for(auto& th:threads)th.join();
    {
        U visits=0,surv=0,short_count=0;
        vector<pair<N,N>> found;
        for(const auto& a:acc){
            short_count+=a.direct;visits+=a.count;surv+=a.nonsieved;
            found.insert(found.end(),a.found.begin(),a.found.end());
        }
        sort(found.begin(),found.end());
        cout<<"b=a-1"<<" tested positive pairs "<<visits<<" direct "<<short_count<<" long sieve survivors "<<surv<<" pairs "<<found.size()<<endl;
        assert(visits==count-1&&done==visits);
        cerr<<"finished "<<visits<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-began).count()<<endl;
        for(auto hit:found)cout<<"a="<<digits(hit.first)<<" b="<<digits(hit.second)<<endl;
    }
    return 0;
}
}
int main(){return alternate::execute();}
