// Exact convolution over F_998244353. Two forward DIF transforms and one
// positive-root DIT, reversing the result. AVX2, lengths 64..2^23.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <immintrin.h>
#include <vector>

namespace short_ntt {
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using V = __m256i;
constexpr u32 P=998244353;
constexpr u32 R=(u64(1)<<32)%P;

inline u32 product(u32 x,u32 y) {return u64(x)*y%P;}
inline u32 power(u32 x,int n) {
    u32 r=1;
    for(;n;n>>=1,x=product(x,x)) if(n&1)r=product(r,x);
    return r;
}
inline V load(const u32* x) { return _mm256_loadu_si256(reinterpret_cast<const V*>(x)); }
inline void save(u32* x,V v) { _mm256_storeu_si256(reinterpret_cast<V*>(x),v); }
inline V splat(u32 v) { return _mm256_set1_epi32(int(v)); }
inline V sum(V u,V v) {
    V s=_mm256_add_epi32(u,v);
    return _mm256_min_epu32(s,_mm256_sub_epi32(s,splat(2*P)));
}
inline V sub(V u,V v) {
    V d=_mm256_sub_epi32(u,v);
    return _mm256_min_epu32(d,_mm256_add_epi32(d,splat(2*P)));
}
inline V half_diff(V u,V v) {
    return _mm256_add_epi32(_mm256_sub_epi32(u,v),splat(2*P));
}
inline V mulhi(V x,V y) {
    V a=_mm256_mul_epu32(x,y);
    V b=_mm256_mul_epu32(_mm256_srli_epi64(x,32),_mm256_srli_epi64(y,32));
    return _mm256_blend_epi32(_mm256_srli_epi64(a,32),b,0xaa);
}
struct Factor {
    V val,quo;
    explicit Factor(u32 x):val(splat(x)),quo(splat(u32((u64(x)<<32)/P))) {}
    Factor()=default;
    Factor(V x,V y):val(x),quo(y) {}
};
// For x<4P and fixed y<P, x*y-floor(x*floor(y*2^32/P)/2^32)*P is in [0,2P).
inline V scale(V x,Factor y) {
    return _mm256_sub_epi32(_mm256_mullo_epi32(x,y.val),
        _mm256_mullo_epi32(mulhi(x,y.quo),splat(P)));
}
inline V mont(V x,V y) {
    constexpr u32 inv=2-P; // P == 1 (mod 2^23).
    static_assert(u32(u64(P)*inv)==1);
    V lo=_mm256_mullo_epi32(x,y);
    V m=_mm256_mullo_epi32(lo,splat(inv));
    return _mm256_add_epi32(_mm256_sub_epi32(mulhi(x,y),mulhi(m,splat(P))),splat(P));
}
inline void transpose8(V* x) {
    V a[8],b[8];
    for(int i=0;i<8;i+=2) {
        a[i]=_mm256_unpacklo_epi32(x[i],x[i+1]);
        a[i+1]=_mm256_unpackhi_epi32(x[i],x[i+1]);
    }
    for(int i=0;i<8;i+=4) {
        b[i]=_mm256_unpacklo_epi64(a[i],a[i+2]);
        b[i+1]=_mm256_unpackhi_epi64(a[i],a[i+2]);
        b[i+2]=_mm256_unpacklo_epi64(a[i+1],a[i+3]);
        b[i+3]=_mm256_unpackhi_epi64(a[i+1],a[i+3]);
    }
    for(int i=0;i<4;++i) {
        x[i]=_mm256_permute2x128_si256(b[i],b[i+4],0x20);
        x[i+4]=_mm256_permute2x128_si256(b[i],b[i+4],0x31);
    }
}

template<bool Inverse>
inline void small8(u32* p,int n) {
    const u32 w=power(3,(P-1)/8);
    const Factor z1(w),z2(product(w,w)),z3(product(product(w,w),w));
    auto pair=[](V& x,V& y) {
        V a=x,b=y; x=sum(a,b); y=sub(a,b);
    };
    auto twist=[](V& x,V& y, Factor f) {
        V a=x,b=y;
        if constexpr(Inverse) { b=scale(b,f); x=sum(a,b);y=sub(a,b); }
        else { x=sum(a,b);y=scale(half_diff(a,b),f); }
    };
    for(int pos=0;pos<n;pos+=64) {
        V x[8];
        for(int j=0;j<8;++j) x[j]=load(p+pos+8*j);
        auto first=[&]() {
            pair(x[0],x[4]);twist(x[1],x[5],z1);
            twist(x[2],x[6],z2);twist(x[3],x[7],z3);
        };
        auto second=[&]() {
            pair(x[0],x[2]);twist(x[1],x[3],z2);
            pair(x[4],x[6]);twist(x[5],x[7],z2);
        };
        auto third=[&]() { for(int j=0;j<8;j+=2) pair(x[j],x[j+1]); };
        if constexpr(Inverse) { third();second();first();transpose8(x); }
        else { transpose8(x);first();second();third(); }
        for(int j=0;j<8;++j) save(p+pos+8*j,x[j]);
    }
}
inline void roots(Factor* table,int h,int radix) {
    const u32 step=power(3,(P-1)/(radix*h));
    u32 stride=step;
    for(int k=0;k<radix-1;++k) {
        u32 w=1;
        for(int j=0;j<h;j+=8) {
            u32 val[8],quot[8];
            for(int i=0;i<8;++i) {
                val[i]=w;
                quot[i]=u32((u64(w)<<32)/P);
                w=product(w,stride);
            }
            table[(radix-1)*(j/8)+k]=Factor(load(val),load(quot));
        }
        stride=product(stride,step);
    }
}
template<bool Inverse>
void two(u32* x,int n,int h,const Factor* table) {
    for(int k=0;k<n;k+=2*h) for(int i=0;i<h;i+=8) {
        V a=load(x+k+i), b=load(x+k+i+h);
        if constexpr(Inverse) {
            b=scale(b,table[i/8]);
            save(x+k+i,sum(a,b)); save(x+k+i+h,sub(a,b));
        } else {
            save(x+k+i,sum(a,b)); save(x+k+i+h,scale(half_diff(a,b),table[i/8]));
        }
    }
}
template<bool Inverse>
void four(u32* x,int n,int h,const Factor* table) {
    const Factor imag(power(3,(P-1)/4));
    for(int k=0;k<n;k+=4*h) for(int j=0;j<h;j+=8) {
        const Factor* w=table+3*(j/8);
        u32* q=x+k+j;
        V a=load(q), b=load(q+h), c=load(q+2*h), d=load(q+3*h);
        if constexpr(Inverse) {
            b=scale(b,w[1]); c=scale(c,w[0]); d=scale(d,w[2]);
            V u=sum(a,b),v=sub(a,b),s=sum(c,d),t=scale(half_diff(c,d),imag);
            save(q,sum(u,s)); save(q+h,sum(v,t));
            save(q+2*h,sub(u,s)); save(q+3*h,sub(v,t));
        } else {
            V u=sum(a,c),v=sub(a,c),s=sum(b,d),t=scale(half_diff(b,d),imag);
            save(q,sum(u,s)); save(q+h,scale(half_diff(u,s),w[1]));
            save(q+2*h,scale(_mm256_add_epi32(v,t),w[0]));
            save(q+3*h,scale(half_diff(v,t),w[2]));
        }
    }
}

// Both inputs must have n entries, padded by zeros as needed. b is scratch.
inline void cyclic(u32* a,u32* b,int n) {
    assert(n>=64 && !(n&(n-1)) && n<=1<<23);
    std::vector<Factor> tw(n/8);
    int m=n;
    for(;m>=32;m/=4) {
        auto w=tw.data()+m/32;
        roots(w,m/4,4);
        four<false>(a,n,m/4,w); four<false>(b,n,m/4,w);
    }
    if(m==16) {
        roots(tw.data(),8,2);
        two<false>(a,n,8,tw.data()); two<false>(b,n,8,tw.data());
    }
    small8<false>(a,n);small8<false>(b,n);
    const Factor sc(product(R,power(u32(n),P-2)));
    for(int j=0;j<n;j+=8) save(a+j,mont(scale(load(a+j),sc),load(b+j)));
    small8<true>(a,n);
    if(m==16) two<true>(a,n,8,tw.data());
    for(int l=m*4;l<=n;l*=4) four<true>(a,n,l/4,tw.data()+l/32);
    for(int j=0;j<n;j+=8) {
        V x=load(a+j);
        save(a+j,_mm256_min_epu32(x,_mm256_sub_epi32(x,splat(P))));
    }
    std::reverse(a+1,a+n);
}
}
