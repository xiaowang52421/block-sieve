#include "oracle.hpp"
#define ASTRA_NO_MAIN
#define HYBRID_PROFILE
#if !defined(CHECK_R6) && !defined(CHECK_R6P1)
#include "../release/r6p2/AstraHybrid.cpp"
#elif defined(CHECK_R6P1)
#include "../release/r6p1/AstraHybrid.cpp"
#else
#include "../release/r6/AstraHybrid.cpp"
#endif

namespace io {
static std::vector<uint32_t> values{0};
void emit(const uint32_t* p,int bound,bool) {
    values.insert(values.end(),p+1,p+bound);
}
}

int main() {
    using namespace oracle;
    const N n=996469412672ULL;
    Instance x(n);
    std::mt19937_64 rng(20261226);
    for(int i=1;i<=x.d;++i) {
        switch(i&15) {
        case 0: x.f[i]=0;x.g[i]=0;break;
        case 1: x.f[i]=P-1;x.g[i]=P-1;break;
        case 2: x.f[i]=P-2;x.g[i]=1;break;
        case 3: x.f[i]=1;x.g[i]=P-2;break;
        case 4: x.f[i]=residue(-i);x.g[i]=i;break;
        case 5: x.f[i]=i;x.g[i]=residue(-i);break;
        default: x.f[i]=U(rng()%P);x.g[i]=U(rng()%P);break;
        }
    }
    N terms=0;
    std::cout<<"n="<<n<<" m="<<x.m<<" d="<<x.d<<std::endl;
    Table expected=x.direct(terms);
    std::cout<<"oracle_terms="<<terms<<" last="<<expected.back()<<std::endl;
    auto* low=::new (&fast::shared.lo) fast::Large;
    auto* high=::new (&fast::scratch.hi) fast::Large;
    std::copy_n(x.f.data(),x.m+1,low->f);
    std::copy_n(x.g.data(),x.m+1,low->g);
    std::copy_n(x.f.data()+x.m+1,x.d-x.m,high->f+1);
    std::copy_n(x.g.data()+x.m+1,x.d-x.m,high->g+1);
    alignas(64) static U buf[fast::B+1];
    fast::Options opt;
    opt.threshold=1;
    fast::solve(n,buf,opt);
    if(expected!=io::values) {
        auto k=std::mismatch(expected.begin(),expected.end(),io::values.begin(),io::values.end()).first;
        std::cerr<<"first mismatch index="<<(k-expected.begin())<<std::endl;
        throw std::runtime_error("forced arithmetic fold");
    }
    const auto& z=fast::prof;
    const auto& a=z.bands;
    if(z.plan!=3 || z.top!=x.m || z.outer || !a.second_aliases || a.max_power!=2)
        throw std::logic_error("the targeted path was not exercised");
    std::cout<<"OK forced_A=1 outputs="<<x.d<<" max_power="<<a.max_power
             <<" coarse="<<a.coarse_length<<" all="<<a.all_products<<" odd="<<a.odd_products
             <<" corrections="<<a.aliases<<" k2="<<a.second_aliases
             <<" integers="<<a.repairs.integers<<" triples="<<a.repairs.leaves
             <<" ranked="<<a.repairs.ranked<<" packed="<<a.repairs.packed
             <<" atlas="<<a.repairs.atlas.calls<<std::endl;
}
