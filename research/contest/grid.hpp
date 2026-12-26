// Integer logarithm enclosure and a centered, symmetric label grid.
// This header uses the contest limit n <= 10^12 (Q >= 2^18 * n).
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace log_grid {
using u32=std::uint32_t;
using u64=std::uint64_t;
using Wide=__uint128_t;
constexpr int precision=58;
constexpr u64 Q=1ULL<<precision;

template<int Steps>
inline u64 log_ratio(u64 numerator,u64 denominator) {
    // Lower bound for Q*2*atanh(numerator/denominator).
    u64 term=(Wide(numerator)<<precision)/denominator;
    const u64 square=(Wide(term)*term)>>precision;
    u64 sum=0;
    for(int j=0;j<Steps;++j) {
        sum+=term/u64(2*j+1);
        term=(Wide(term)*square)>>precision;
    }
    return sum*2;
}

inline u64 low_log(u64 x) {
    static const u64 ln2=log_ratio<20>(1,3);
    static const auto table=[](){
        std::array<u64,256> v{};
        for(unsigned i=0;i<v.size();++i) v[i]=log_ratio<20>(i,i+512);
        return v;
    }();
    const int k=int(std::bit_width(x))-1;
    const u64 u=x<<8, h=u>>k, v=h<<k;
    return k*ln2+table[h-256]+log_ratio<4>(u-v,u+v);
}

struct Grid {
    int A,T,D;
    u64 width;
    std::vector<int> tag,inv;
    std::vector<int> packed;
    Grid(u64 n,int m,int start,int requested):A(start),T(int(std::min<u64>(m,n/(u64(A)*A)))) {
        const u64 left=low_log(A), span=low_log(n)+8192-3*left;
        D=requested;
        if(D<64 || D>(1<<22) || (D&(D-1))) throw std::invalid_argument("grid length");
        const Wide num=Wide(2)*span+Wide(150000)*(2*D-1);
        const Wide den=Wide(Q)*(2*D-1);
        if(2*num>=den) throw std::invalid_argument("grid is too coarse");
        width=u64((n*num+den-num-1)/(den-num));
        tag.resize(T+1);
        inv.resize(D);
        int j=0;
        for(int i=A;i<=T;++i) {
            const u64 ln=low_log(i);
            const u64 gap=ln>left+8192 ? ln-left-8192 : 0;
            const int t=int((Wide(gap)*(2*D-1)+span)/(Wide(2)*span));
            if(t<j || t>=D) throw std::logic_error("non-monotone tag or support overflow");
            tag[i]=t;
            std::fill(inv.begin()+j,inv.begin()+t,i-1);
            j=t;
        }
        std::fill(inv.begin()+j,inv.end(),T);
        if(width<u64(A)*A && T<65536 && n/(u64(A)*A)<=u64(m) &&
           n/A+T<0x7fffffff && n/A<32760ULL*32760) {
            packed.resize(D/2+1);
            for(int i=0;i<D;i+=2) packed[i/2]=int(unsigned(inv[i])|(unsigned(inv[i+1])<<16));
        }
    }
};
}
