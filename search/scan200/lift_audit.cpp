// Recheck every long-row progression by Euler counts and direct substitution.
#include "roots.hpp"
static U euler_test(U a,U n,U p){
    U result=1;
    for(U j=U(1)<<20; j>0; j>>=1){
        result=(result*result)%p;
        if(n&j)result=(result*a)%p;
    }
    return result;
}
static U evaluate(U a,U r,U p2,int sign){
    const N v=N(a)*r%p2*r%p2*r%p2;
    return U((sign>0?v+1:v+p2-1)%p2);
}
int main(){
    vector<bool> composite(P+1);
    for(U p=2;p<=P;++p){
        if(composite[p]) continue;
        primes.push_back(unsigned(p));
        for(U n=p*p;n<=P;n+=p) composite[n]=true;
    }
    assert(primes.size()==82025);
    vector<Row> rows;
    Row input;
    while(cin>>input.y>>input.z>>input.n) if(input.n>256) rows.push_back(input);
    assert(cin.eof()&&!rows.empty());
    struct Counts{U ncase=0,nroot=0;};
    atomic<size_t> nextrow{0};
    auto audit=[&](Counts& totals) {
    U ncase=0,nroot=0;

    vector<Progression> found;
    for(;;){
        const auto i=nextrow++;
        if(i>=rows.size())break;
        const auto row=rows[i];
        N k=1;
        for(int i=0;i<4;++i)k*=row.y;
        for(int i=0;i<5;++i)k*=row.z;
        N maximum=k*row.n*row.n*row.n-1;
        U cutoff=2;
        while(N(cutoff)*cutoff*cutoff*cutoff*cutoff<=maximum)cutoff*=2;
        assert(cutoff<=P);
        // A shorter job for this coefficient uses a prefix of the same list.
        for(int sign : {-1}){
            prepare(k,cutoff,sign,found);
            size_t next=0;
            for(U p:primes){
                if(p>cutoff)break;
                ++ncase;
                const U p2=p*p,a=k%p2;
                // k*x^3=±1 has roots iff k is a nonzero cube.
                U required=0;
                if(a%p)required=(p%3==1?(euler_test(a%p,(p-1)/3,p)==1?3:0):1);
                size_t start=next;
                while(next<found.size()&&found[next].p==p){
                    const auto& pr=found[next];
                    ++nroot;
                    assert(pr.r>0&&pr.r<p);
                    for(size_t h=start;h<next;++h)assert(found[h].r!=pr.r);
                    assert(evaluate(a,pr.r,p2,sign)%p==0);
                    if(p==3){
                        assert(pr.lift==-1||pr.lift==-2);
                        for(U j=0;j<p;++j)
                            assert((evaluate(a,pr.r+j*p,p2,sign)==0)==(pr.lift==-2));
                    }else{
                        assert(pr.lift>=0&&U(pr.lift)<p);
                        assert(evaluate(a,pr.r+pr.lift*p,p2,sign)==0);
                        // The nonzero derivative at the root proves uniqueness.
                        assert(3*(a%p)%p*pr.r%p*pr.r%p!=0);
                    }
                    ++next;
                }
                assert(next-start==required);
            }
            assert(next==found.size());
        }
    }
    totals={ncase,nroot};
    };
    array<Counts,4> acc{};
    array<thread,4> th;
    for(size_t i=0;i<th.size();++i)th[i]=thread(audit,ref(acc[i]));
    U ncase=0,nroot=0,nlong=rows.size();
    for(size_t i=0;i<th.size();++i){
        th[i].join();
        ncase+=acc[i].ncase;
        nroot+=acc[i].nroot;
    }
    cout<<"Checked "<<nlong<<" long rows, "<<ncase<<" coefficient-prime cases and "<<nroot<<" lifts.\n";
}
