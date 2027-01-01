// Cross-check with independent job blocks, a linked-factor sieve and binary roots.
#include "roots.hpp"
struct Job {size_t id; U first,last;};
struct Node {unsigned p,prev;};
struct Result {
    U tried=0,sifted=0;
    vector<pair<N,N>> hits;
};
static vector<Row> rows;
static vector<Job> jobs;
static atomic<size_t> cursor{0};
static string dec(N x){if(x<10)return to_string(unsigned(x));return dec(x/10)+char('0'+x%10);}
static N coeff(U y,U z){return N(y)*y*y*y*z*z*z*z*z;}
constexpr unsigned block=1u<<19;
constexpr unsigned M=64*7*13;
static array<unsigned char,M> powers{};
static bool is_power(N q){ // residual < 2^100
    unsigned flags=powers[q%M];
    if(flags&1){
        U l=0,h=U(1)<<50;
        while(h-l>1){ U x=(l+h)/2; if(N(x)*x<=q)l=x;else h=x; }
        if(N(l)*l==q)return true;
    }
    if(flags&2){
        U l=0,h=U(1)<<34;
        while(h-l>1){ U x=(l+h)/2; if(cube(x)<=q)l=x;else h=x; }
        if(cube(l)==q)return true;
    }
    return false;
}
static void strip(N& q,U p){ // p known to divide q at least twice
    assert(q%(p*p)==0);
    q/=p*p;
    while(q%p==0)q/=p;
}
static bool direct(N b,U limit){
    assert(b>0);
    for(U p:primes){
        if(p>limit)break;
        if(b%p==0){
            if(b%(p*p))return false;
            strip(b,p);
        }
    }
    return is_power(b);
}
struct Sieve {
    vector<unsigned> head;
    vector<Node> nodes;
    vector<Progression> prog;
    void run(const Job& j, int s, Result& res){
        const auto row=rows[j.id]; N k=coeff(row.y,row.z);
        N maxn=k*cube(j.last); assert(maxn<=top);
        U limit=2;
        while(cube(limit)*limit*limit<=maxn-1)limit*=2;
        assert(limit<=P);
        res.tried+=j.last-j.first+1;
        if(j.last-j.first<256){
            for(U x=j.first;x<=j.last;++x){
                N a=k*cube(x);
                if(a==1&&s<0)continue;
                N b=s<0?a-1:a+1;
                if(direct(b,limit))res.hits.emplace_back(a,b);
            }
            return;
        }
        prepare(k,limit,s,prog);
        for(U first=j.first;first<=j.last;first+=block){
            U len=min(U(block),j.last+1-first);
            // 0 rejects; 1 has no known divisor; other indices track square divisors.
            head.assign(len,1);
            nodes.clear(); nodes.resize(2);
            for(const auto& hit:prog){
                U p=hit.p,r=hit.r,index=(r+p-first%p)%p;
                if(index>=len)continue;
                const U num=(first+index-r)/p;
                U count=hit.lift<0?(hit.lift==-1?len:0):(hit.lift+p-num%p)%p;
                for(;index<len;index+=p){
                    if(count){head[index]=0; --count;}
                    else {
                        if(head[index]){
                            assert(nodes.size()<0xffffffffu);
                            nodes.push_back({unsigned(p),head[index]});
                            head[index]=unsigned(nodes.size()-1);
                        }
                        count=hit.lift==-2?0:p-1;
                    }
                }
            }
            for(U i=0;i<len;++i){
                if(!head[i]) continue;
                N a=k*cube(first+i);
                if(a==1&&s<0)continue;
                ++res.sifted;
                N b=s<0?a-1:a+1;
                N q=b;
                for(unsigned t=head[i];t>1;t=nodes[t].prev)strip(q,nodes[t].p);
                if(is_power(q))res.hits.emplace_back(a,b);
            }
        }
    }
};
int main(int argc,char** argv){
    const unsigned threads=argc>1?unsigned(stoul(argv[1])):4;
    assert(threads>=1&&threads<=16);
    vector<bool> composite(P+1);
    for(U i=2;i<=P;++i)if(!composite[i]){
        primes.push_back(i);
        for(U t=i*i;t<=P;t+=i)composite[t]=true;
    }
    for(U i=0;i<M;++i){powers[i*i%M]|=1;powers[i*i*i%M]|=2;}
    Row row;
    U total=0;
    while(cin>>row.y>>row.z>>row.n){
        assert(row.y&&row.z&&row.n&&row.y<(1u<<19)&&row.z<(1u<<13)&&row.y*row.z<(1u<<19)&&row.n<(U(1)<<34));
        N k=coeff(row.y,row.z);
        assert(k>0&&k<=top/cube(row.n));
        total+=row.n;
        U stride=U(1)<<25;
        for(U x=(k==1?2:1);x<=row.n;x+=stride)jobs.push_back({rows.size(),x,min(row.n,x+stride-1)});
        rows.push_back(row);
    }
    assert(cin.eof()&&!rows.empty());
    sort(jobs.begin(),jobs.end(),[](auto a,auto b){return a.last-a.first>b.last-b.first;});
    cout<<"Rows "<<rows.size()<<" candidates "<<total<<" jobs "<<jobs.size()<<endl;
    vector<Result> results(threads);
    vector<thread> pool;
    for(unsigned j=0;j<threads;++j)pool.emplace_back([&,j]{
        Sieve sieve;
        for(;;){
            size_t i=cursor.fetch_add(1);
            if(i>=jobs.size())break;
            sieve.run(jobs[i],-1,results[j]);
        }
    });
    for(auto& t:pool)t.join();
    {
        U tried=0,sifted=0;
        vector<pair<N,N>> ans;
        for(auto& p:results){
            auto& v=p;
            tried+=v.tried;sifted+=v.sifted;
            ans.insert(ans.end(),v.hits.begin(),v.hits.end());
        }
        assert(tried==total-1);
        sort(ans.begin(),ans.end());
        cout<<"Orientation b=a"<<"-1"<<" visited "<<tried
            <<" sieve survivors (long jobs only) "<<sifted<<" pairs "<<ans.size()<<endl;
        for(auto [a,b]:ans)cout<<"a="<<dec(a)<<" b="<<dec(b)<<endl;
    }
    return 0;
}
