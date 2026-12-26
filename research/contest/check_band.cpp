#include "fold_band.hpp"
#include <cmath>
#include <iostream>
#include <random>

using namespace carry_ring;
int main() {
    std::mt19937_64 rng(2601127);
    folded_band::Counts stats;
    boundary::Counts centered;
    u64 tests=0,cells=0;
    auto one=[&](u64 n,int start,int s,bool ranked) {
        int m=int(std::sqrt(double(n)));
        int T=int(std::min<u64>(m,n/(u64(start)*start)));
        std::vector<u64> w(m+1),want(m+1),folded(m+1),regular(m+1);
        std::vector<u32> pref(T+1);
        for(int j=1;j<=m;++j) {
            w[j]=(rng()%P)+((rng()%P)<<32);
            if(j<=T)pref[j]=(pref[j-1]+u32(w[j]>>32))%P;
        }
        for(int t=start;t<=T;++t){
            R ans=0;
            for(int i=start;i<=T;++i){
                int j=int(std::min<u64>(n/(u64(t)*i),T));
                if(j<start)break;
                ans+=u64(u32(w[i]))*(pref[j]+P-pref[start-1]);
            }
            want[t]=u64(ans%P);
        }
        const auto mode=ranked?boundary::Selection::ranked:boundary::Selection::adaptive;
        folded_band::solve(n,m,start,T,s,w.data(),folded.data(),mode,stats);
        int shift=6+rng()%6;
        log_grid::Grid grid(n,m,start,1<<shift);
        std::vector<u32> X(grid.D*2),Y(grid.D*2);
        for(int t=start;t<=T;t++) {
            int i=grid.tag[t];
            X[i]=(X[i]+u32(w[t]))%P;
            Y[i]=(Y[i]+u32(w[t]>>32))%P;
        }
        folded_band::ordinary(X,Y);
        for(int i=1;i<grid.D;i++)X[i]=(X[i]+X[i-1])%P;
        for(int t=start;t<=T;t++)regular[t]=X[grid.D-1-grid.tag[t]];
        folded_band::centered_repair(n,m,grid,w.data(),regular.data(),mode,centered);
        if(folded!=want || regular!=want) {
            auto& out=folded==want?regular:folded;
            int idx=int(std::mismatch(out.begin(),out.end(),want.begin()).first-out.begin());
            std::cerr<<(folded==want?"centered":"folded")<<" n="<<n<<" A="<<start
                     <<" T="<<T<<" S="<<s<<" D="<<grid.D<<" ranked="<<ranked
                     <<" idx="<<idx<<" got="<<out[idx]<<" want="<<want[idx]<<"\n";
            throw std::runtime_error("cube mismatch");
        }
        ++tests;cells+=T-start+1;
    };
    for(int i=8;i<=256;i++)one(i,1,16,i%11==0);
    for(int i=0;i<120;i++) {
        u64 n=100+rng()%100000;
        int h=int(std::cbrt(double(n)));
        int a=1+int(rng()%(h-1));
        one(n,a,16<<(rng()%4),i%13==0);
    }
    for(u64 n:{65536ULL,99991ULL,131072ULL,1000000ULL,1048576ULL,10000000ULL}) {
        one(n,1,256,false);
        one(n,2,128,false);
    }
    std::cout<<"OK both paths tables="<<tests<<" outputs_each="<<cells
             <<" all_products="<<stats.all_products<<" odd_products="<<stats.odd_products
             <<" low_corrections="<<stats.aliases<<" max_height="<<stats.max_power
             <<" ranked_integers="<<stats.repairs.ranked+centered.ranked
             <<" ranked_slices="<<stats.repairs.slices+centered.slices
             <<" direct_triples="<<stats.repairs.leaves+centered.leaves<<"\n";
}
