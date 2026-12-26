// Weighted radix folding on the clipped cube A <= x,y,t <= T.
// Binary logarithm labels by integer squaring, then one full and one
// odd-only equality convolution at each refinement.
#pragma once
#include "repair.hpp"
#include "ntt.hpp"
#include "grid.hpp"

namespace folded_band {
using namespace carry_ring;

using I64=std::int64_t;
inline I64 label_floor(u64 x,int h) {
    I64 e=int(std::bit_width(x))-1;
    u64 v=x<<(62-e);
    for(int i=0;i<h;++i) {
        v=u64((R(v)*v)>>62);
        unsigned bit=unsigned(v>>63);
        v>>=bit;
        e=2*e+int(bit);
    }
    return e;
}

inline int ceil_pow2(I64 x,int h) {return int(-((-x)>>h));}

inline Vec rolled_product(const std::vector<int>& tag,int A,int T,
                          int period,int odd,const u64* w) {
    const int p=period>>odd;
    Vec left(p),right(p);
    for(int i=A;i<=T;++i) {
        if(odd && !(tag[i]&1))continue;
        int a=tag[i]>>odd,height=a/p,r=a%p;
        if(height>2)throw std::logic_error("input lift exceeded p^3");
        left[r]=add(left[r],power[height]*u32(w[i]));
        right[r]=add(right[r],power[height]*(w[i]>>32));
    }
    auto z=product(std::move(left),std::move(right));
    for(int i=0;i+1<p;i++)z[i]=add(z[i],mul(z[p+i],P));
    z.resize(p);
    return z;
}

// Ordinary multiplication with a short NTT in the implemented length range.
// Outside the available root range use the exact word-FFT.
inline void ordinary(std::vector<u32>& x,std::vector<u32>& y) {
    int n=int(x.size());
    if(n<=(1<<23)) {
        short_ntt::cyclic(x.data(),y.data(),n);
    } else {
        Vec a(x.begin(),x.end()),b(y.begin(),y.end());
        cyclic_product(a,b);
        for(int i=0;i<n;i++)x[i]=u32(a[i]%P);
    }
}

struct Counts {
    boundary::Counts repairs;
    u64 all_products=0,odd_products=0,aliases=0,max_power=0,second_aliases=0;
    int coarse_length=0;
};

inline void solve(u64 n,int m,int A,int T,int S,const u64* w,u64* mid,
                  boundary::Selection policy,Counts& stats) {
    if(S<16 || (S&(S-1)) || S>1<<16)
        throw std::invalid_argument("invalid binary grid scale");
    std::vector<int> tag(T+1),third(T+1),fine(T+1),last(T+1);
    int L=int(std::bit_width(n)),extra=int(std::bit_width(unsigned(16*L-1)));
    int h=std::countr_zero(unsigned(S))+extra;
    auto primes=boundary::primes_up_to(m);
    std::vector<int> first(T+1);
    for(int p:primes) if(p<=T)
        for(int j=p;j<=T;j+=p) if(!first[j])first[j]=p;
    std::vector<I64> raw(T+1);
    for(int i=2;i<=T;i++) {
        int p=first[i];
        raw[i]=i==p?label_floor(i,h):raw[p]+raw[i/p];
    }
    const I64 shift=raw[A],top=label_floor(n,h);
    for(int i=A;i<=T;i++) {
        fine[i]=ceil_pow2(raw[i]-shift+2*L,extra);
        last[i]=ceil_pow2(raw[i]+2*shift-top+6*L,extra);
    }
    int J=std::min(int(std::bit_width(unsigned(L-1))),h-extra-3);
    for(int j=J;j>=0;j--) {
        int s=S>>j;
        for(int i=A;i<=T;i++) {
            tag[i]=ceil_pow2(fine[i],j);
            third[i]=ceil_pow2(last[i],j);
        }
        if(j==J) {
            // The prime-wise log estimates are not necessarily monotone.
            // The last label alone can be one below the maximum.
            int high=*std::max_element(tag.begin()+A,tag.end());
            int size=int(std::bit_ceil(unsigned(std::max(64,2*high+1))));
            stats.coarse_length=size;
            std::vector<u32> x(size),y(size);
            for(int i=A;i<=T;i++) {
                int z=tag[i];
                x[z]=(x[z]+u32(w[i]))%P;
                y[z]=(y[z]+u32(w[i]>>32))%P;
            }
            ordinary(x,y);
            for(int i=1;i<size;i++)x[i]=(x[i]+x[i-1])%P;
            for(int t=A;t<=T;t++)if(third[t]<=0)
                mid[t]=x[std::min(size-1,-third[t])];
            continue;
        }

        const int period=16*s*(j+1);
        Vec values[2]={Vec(T+1),Vec(T+1)};
        std::vector<int> heights[2]={std::vector<int>(T+1,-1),std::vector<int>(T+1,-1)};
        int limit=0;
        for(int odd=0;odd<=1;++odd) {
            auto table=rolled_product(tag,A,T,period,odd,w);
            if(odd) ++stats.odd_products; else ++stats.all_products;
            int p=period>>odd;
            for(int t=A;t<=T;t++) {
                int c=third[t];
                if(!odd && !(c&1))continue;
                int target=odd ? (-c-(c&1)-2)/2 : -c;
                if(target<0)continue;
                int z=target/p;
                if(z>2)throw std::logic_error("digit height exceeded p^3");
                heights[odd][t]=z;
                values[odd][t]=table[target%p];
                limit=std::max(limit,z);
            }
        }
        stats.max_power=std::max(stats.max_power,u64(limit));
        for(int k=1;k<=limit;k++) {
            int e=16*k*(j+1);
            u64 lo=u64((R(n)*(s-4))/(R(s)<<e))+1,hi=n>>e;
            auto correct=[&](int t,int row,R term){
                int z=heights[row][t];
                if(z<k)throw std::logic_error("invalid aliased degree");
                values[row][t]=sub(values[row][t],mul(term,power[z-k]));
                ++stats.aliases;
                if(k==2)++stats.second_aliases;
            };
            boundary::interval(n,lo,hi,m,A,T,w,tag,third,primes,boundary::Type::low_digits,
                               policy,[](u64){return true;},correct,stats.repairs);
        }
        for(int t=A;t<=T;t++)for(int i=0;i<2;i++) {
            int z=heights[i][t];
            if(z<0)continue;
            R value=values[i][t];
            if(value%power[z])throw std::logic_error("folded coefficient is not divisible");
            mid[t]=(mid[t]+u64((value/power[z])%P))%P;
        }
    }
    auto correct=[&](int t,int row,R term){
        if(row!=0)throw std::logic_error("invalid final correction");
        mid[t]=(mid[t]+u64(term%P))%P;
    };
    boundary::interval(n,n*(S-4)/S+1,n,m,A,T,w,tag,third,primes,boundary::Type::final_band,
                       policy,[](u64){return true;},correct,stats.repairs);
}

inline void centered_repair(u64 n,int m,const log_grid::Grid& grid,
                            const u64* w,u64* mid,boundary::Selection policy,
                            boundary::Counts& stats) {
    int A=grid.A,T=grid.T,C=grid.D-1;
    auto primes=boundary::primes_up_to(m);
    std::vector<int> third(T+1);
    for(int i=A;i<=T;i++)third[i]=grid.tag[i]-C;
    const u64 left=log_grid::low_log(A);
    const u64 span=log_grid::low_log(n)+8192-3*left;
    // Bounds the centered tag sum within three units. Outside [-4,4]
    // the true and approximate signs must agree, including tiny n.
    auto valid=[&](u64 v){
        using I=__int128_t;
        I num=(I(log_grid::low_log(v))-3*I(left))*(2*grid.D-1);
        I den=I(2)*span;
        I floor=(num>=0 ? num/den : -((-num+den-1)/den))-C;
        return floor>=-4 && floor<=4;
    };
    auto correction=[&](int t,int row,R term){
        u64 a=u64(term%P);
        mid[t]=(mid[t]+(row?P-a:a))%P;
    };
    boundary::interval(n,n-grid.width,n+grid.width,m,A,T,w,grid.tag,third,primes,
                       boundary::Type::centered,policy,valid,correction,stats);
}
}
