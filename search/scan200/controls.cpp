// Ensure both search paths can find hits, and compare with independent
// trial division on short and long synthetic rows outside the main scan.
#define main scan_entry
#include "scan200.cpp"
#undef main
#define main cross_entry
#include "crosscheck.cpp"
#undef main
static bool powerful(U b) {
    assert(b>0);
    for(U p=2;p*p<=b;++p) {
        if(b%p)continue;
        b/=p;
        if(b%p)return false;
        do b/=p; while(b%p==0);
    }
    return b==1;
}
int main(){
    vector<bool> composite(P+1);
    for(U p=2;p<=P;++p)if(!composite[p]){
        primes.push_back(unsigned(p));
        for(U n=p*p;n<=P;n+=p)composite[n]=true;
    }
    for(U i=0;i<M;i++){powers[i*i%M]|=1;powers[i*i*i%M]|=2;}
    for(U i=0;i<alternate::M2;i++){
        alternate::possible[i*i%alternate::M2]|=1;
        alternate::possible[i*i*i%alternate::M2]|=2;
    }
    for(U k:{2,3,5,9,10,17,26,28,37,50,65,73,82,101,109,12169}){
        alternate::tasks.push_back({k,1,129});
        alternate::tasks.push_back({k,1,514});
    }
    alternate::Totals result;
    alternate::traverse(result);
    U checked=0;
    vector<pair<N,N>> truth;
    for(const auto& task:alternate::tasks)
        for(U x=task.start;x<task.stop;x++){
            N a=task.k*x*x*x;
            assert(a<(N(1)<<64));
            if(powerful(U(a-1)))truth.emplace_back(a,a-1);
            ++checked;
        }
    assert(!truth.empty()&&result.found==truth&&result.count==checked);
    cout<<"Synthetic predecessors "<<checked<<" positive hits "<<truth.size()<<", exact trial-division agreement.\n";

    // Known hits for the opposite orientation are isolated controls.
    // Neither orientation is added to the production input.
    rows.push_back({1,1,1024});
    Sieve s;
    for(U end:{128,1024}){
        Result pos;
        s.run({0,1,end},1,pos);
        truth.clear();
        for(U x=1;x<=end;x++){
            const U a=x*x*x;
            if(powerful(a+1))truth.emplace_back(a,a+1);
        }
        assert(pos.hits==truth&&truth.size()==2&&truth[0].first==8&&truth[1].first==12167);
        cout<<"Reverse control "<<end<<" matched both (8,9) and (12167,12168).\n";
    }
    for(U j=0;j<1000;j++){
        U a=(U(1)<<50)-j-1,b=10822639409ULL-j;
        assert(N(a)*a<top&&cube(b)<top);
        for(N n:{N(a)*a,cube(b)}) {
            assert(is_power(n)&&alternate::has_power(n));
            assert(alternate::has_power(n-1)==is_power(n-1));
            assert(alternate::has_power(n+1)==is_power(n+1));
        }
    }
    assert(!is_power(top-1)&&!alternate::has_power(top-1));
    assert(alternate::bound(top-1)==P-1);
    cout<<"High-end exact-power tests 2000, adjacent comparisons 4000, endpoint checks passed.\n";
}
