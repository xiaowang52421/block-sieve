// Regression of the nonmonotone prime-label endpoint, plus a real k=2
// low-digit correction. Run with --full to execute both large forced calls.
#define BLOCKCONV_LIBRARY
#include "blockconv.cpp"
#include "fold_band.hpp"
#include <iostream>
#include <random>
#include <string>
using namespace carry_ring;

void endpoint(bool full){
    constexpr u64 n=91833889;
    constexpr int m=9583,A=41,T=m,S=16;
    int L=std::bit_width(n),extra=std::bit_width(unsigned(16*L-1));
    auto primes=boundary::primes_up_to(m);
    auto log_value=[&](int x) {
        std::int64_t s=0;
        for(int p:primes)while(x%p==0) {
            s+=folded_band::label_floor(p,extra+4);
            x/=p;
        }
        if(x!=1)throw std::logic_error("factorization failed");
        return s;
    };
    auto shift=log_value(A);
    auto label=[&](int i){return folded_band::ceil_pow2(log_value(i)-shift+2*L,extra+1);};
    int a=label(9582),b=label(9583);
    if(a!=64 || b!=63)throw std::logic_error("endpoint regression was not exercised");
    std::vector<u32> x(128),y(128);
    x[a]=y[a]=1;
    folded_band::ordinary(x,y);
    if(x[0]!=1 || 9582ULL*9582*A<=n)
        throw std::logic_error("expected old cyclic contamination");
    std::cout<<"endpoint n="<<n<<" S="<<S<<" A="<<A<<" previous_label="<<a
             <<" last_label="<<b<<" old_length=128 old_spurious_constant="<<x[0]<<std::endl;
    if(!full)return;
    std::vector<u64> w(m+1),mid(m+1);
    w[9582]=1+(1ULL<<32);
    folded_band::Counts stats;
    folded_band::solve(n,m,A,T,S,w.data(),mid.data(),boundary::Selection::adaptive,stats);
    if(stats.coarse_length!=256 || std::any_of(mid.begin(),mid.end(),[](u64 v){return v!=0;}))
        throw std::runtime_error("the endpoint impulse was not corrected");
    std::cout<<"new_length="<<stats.coarse_length<<" outputs="<<T-A+1<<" all_zero=1"<<std::endl;
}

void second(){
    constexpr int S=8192;
    constexpr u64 n=(1ULL<<32)+909000;
    int m=blockconv::isqrt(n),d=m+n/(m+1);
    std::mt19937_64 rng(20261226);
    std::vector<u64> w(m+1),mid(m+1);
    std::vector<blockconv::Pair> input(d+1);
    for(int i=1;i<=m;++i) {
        u32 f=i==1?P-1:rng()%P;
        u32 g=i==1?P-1:rng()%P;
        w[i]=f+(u64(g)<<32);
        input[i]={(input[i-1].f+f)%P,(input[i-1].g+g)%P};
    }
    for(int i=m+1;i<=d;i++)input[i]=input[m];
    auto target=blockconv::convolve(n,input);
    folded_band::Counts stats;
    folded_band::solve(n,m,1,m,S,w.data(),mid.data(),boundary::Selection::adaptive,stats);
    if(stats.max_power!=2 || !stats.second_aliases)throw std::logic_error("second alias missing");
    for(int i=1;i<=m;++i) if(mid[i]!=target[d+1-i])throw std::runtime_error("high digit mismatch");
    std::cout<<"second_alias n="<<n<<" S="<<S<<" max_power="<<stats.max_power
             <<" low_corrections="<<stats.aliases<<" k2="<<stats.second_aliases<<" outputs="<<m<<std::endl;
}

int main(int argc,char** argv){
    bool full=argc==2 && std::string(argv[1])=="--full";
    endpoint(full);
    if(full)second();
}
