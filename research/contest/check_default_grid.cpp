// Certify the adaptive short-transform choice over all n <= 10^12.
// On each fixed bit length, V(n), target(n), and required D(n) increase.
// For a fixed D, W(n) also increases. Endpoint inequalities therefore
// certify the entire interval. Test both sides of every jump with a
// separate O(T^2) formula using independent point masses.
#define ASTRA_NO_MAIN
#define HYBRID_PROFILE
#include "hybrid.cpp"

namespace io {
void emit(const uint32_t*,int,bool) {throw std::logic_error("outer path in central test");}
}

using fast::u32;
using fast::u64;
using fast::P;
using U=__uint128_t;

int cube_root(u64 n) {
    int a=0,b=10001;
    while(a+1<b) {
        int x=(a+b)/2;
        if(u64(x)*x*x<=n)a=x;
        else b=x;
    }
    return a;
}

int main() {
    using log_grid::low_log;
    std::mt19937_64 rng(20261226);
    u64 coverage=0,with_middle=0,checked=0,outputs=0;
    int pieces=0;
    for(int L=1;L<=40;++L) {
        int ell=std::max(1,int(std::bit_width(unsigned(L-1))));
#ifdef ASTRA_GRID_R5
        int A=(35*L*ell*ell+5)/6;
        int step=16*fast::isqrt64(L),multiplier=ell,budget=ell*ell;
#else
        int A=35*L*ell;
        int step=8*fast::isqrt64(L),multiplier=fast::isqrt64(ell-1)+1,budget=6*ell;
#endif
        u64 low=1ULL<<(L-1),high=std::min<u64>((1ULL<<L)-1,1000000000000ULL);
        u64 start=std::max<u64>(low,u64(A+1)*(A+1)*(A+1));
        coverage+=high-low+1;
        if(start>high)continue;
        with_middle+=high-start+1;
        auto span=[&](u64 n){return low_log(n)+8192-3*low_log(A);};
        auto fits=[&](u64 n,int d) {
            int s=std::max(16,(fast::isqrt64(n)*multiplier+step-1)/step);
            return U(2*d-1)*log_grid::Q>=U(2)*s*span(n);
        };
        auto test=[&](u64 n,int d,int kind){
            int m=fast::isqrt64(n),T=int(n/(u64(A)*A));
            std::vector<u64> w(T+1),mid(T+1);
            std::vector<u32> pref(T+1);
            for(int x=A;x<=T;++x) {
                u32 fx=kind?P-1:rng()%P;
                u32 gx=kind?P-1-(x&1):rng()%P;
                w[x]=fast::pack(fx,gx);
                pref[x]=(pref[x-1]+gx)%P;
            }
            fast::prof={};
            fast::core(n,m,A,cube_root(n),{},w.data(),mid.data());
            if(fast::prof.plan!=1 || fast::prof.ntt!=2*d || fast::prof.top!=T)
                throw std::logic_error("automatic branch mismatch");
            for(int t=A;t<=T;++t) {
                U answer=0;
                for(int i=A;i<=T;++i) {
                    int j=int(n/(u64(t)*i));
                    if(j<A)break;
                    answer+=u64(u32(w[i]))*pref.at(j);
                }
                if(answer%P!=mid[t]%P)
                    throw std::runtime_error("incorrect centered output at n="+std::to_string(n));
            }
            ++checked;
            outputs+=T-A+1;
        };
        for(u64 a=start;a<=high;) {
            int D=64;
            while(!fits(a,D))D*=2;
            u64 b=a,r=high+1;
            while(b+1<r) {
                u64 m=(b+r)/2;
                if(fits(m,D))b=m;else r=m;
            }
            if(U(high)>(U(A)*A*A<<12) || u64(A)*A<=u64(fast::isqrt64(high)))
                throw std::logic_error("upper support bound");
            int k=cube_root(b);
            log_grid::Grid first(a,fast::isqrt64(a),A,D),last(b,fast::isqrt64(b),A,D);
            if(last.width>=u64(A)*A || first.width*budget<u64(k+1)*(k+1) ||
               first.packed.empty() || last.packed.empty() || D>(1<<22))
                throw std::logic_error("width or scan budget is not certified");
            std::cout<<"L="<<L<<" A="<<A<<" n=["<<a<<','<<b<<"] NTT="<<2*D
                     <<" W=["<<first.width<<','<<last.width<<"] kmax="<<k<<'\n';
            for(int kind=0;kind<2;kind++) {
                test(a,D,kind);
                if(a<b)test(b,D,kind);
            }
            if(a+1<b)test(a+1+rng()%(b-a-1),D,0);
            ++pieces;
            a=b+1;
        }
    }
    if(coverage!=1000000000000ULL || !pieces || !checked)throw std::logic_error("missing bit length");
    std::cout<<"OK n_domain="<<coverage<<" no_center="<<coverage-with_middle
             <<" short_NTT="<<with_middle<<" pieces="<<pieces<<" sampled_tables="
             <<checked<<" sampled_outputs="<<outputs<<'\n';
}
