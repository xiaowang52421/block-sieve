// Deterministic polynomial multiplication modulo P^3, P=998244353.
// Lifted NTT up to 2^23 and an integer fixed-point fallback for larger
// lengths. Lengths 1..32 are a constant-size cyclic base case.
#pragma once
#include "word_fft.hpp"
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace carry_ring {
using u32=std::uint32_t;
using u64=std::uint64_t;
using R=__uint128_t;
using Vec=std::vector<R>;
constexpr u32 P=998244353;
constexpr u64 PP=u64(P)*P;
constexpr R MOD=R(PP)*P;
constexpr R power[4]={1,P,PP,MOD};

inline R add(R a,R b){R t=a+b;return t>=MOD?t-MOD:t;}
inline R sub(R a,R b){return a>=b?a-b:MOD-(b-a);}
inline R neg(R x){return x?MOD-x:0;}
inline R half(R x){return (x+(x&1?MOD:0))>>1;}
inline R mul(R x,R y) {
    // Keep products below 2^120. The two omitted high digits contain P^4.
    if(x<PP && y<PP)return (x*y)%MOD;
    const u64 a=u64(x%PP),b=u64(y%PP);
    const u64 cross=(a%P)*u64(y/PP)+(b%P)*u64(x/PP);
    return add((R(a)*b)%MOD,R(cross%P)*PP);
}

// For the finite three-digit lift, 3^((P-1)*P^2/n) has order n
// when n divides P-1 and n is a power of two. Pre-scale the inverse via
// exact division by 2 at each butterfly.
inline R raised(R a,R e) {
    R z=1;
    for(;e;e>>=1){
        if(e&1)z=mul(z,a);
        a=mul(a,a);
    }
    return z;
}
inline void lifted_transform(Vec& a,const Vec& roots,bool inverse) {
    int n=int(a.size());
    for(int i=1,j=0;i<n;++i){
        int b=n>>1;
        while(j&b){j^=b;b>>=1;}
        j^=b;
        if(i<j)std::swap(a[i],a[j]);
    }
    for(int h=1;h<n;h*=2) {
        int step=n/(2*h);
        for(int k=0;k<n;k+=2*h)for(int j=0;j<h;j++) {
            R u=a[k+j],v=mul(a[k+j+h],roots[step*j]);
            R x=add(u,v),y=sub(u,v);
            a[k+j]=inverse?half(x):x;
            a[k+j+h]=inverse?half(y):y;
        }
    }
}
inline void lifted_product(Vec& a,Vec& b) {
    int n=int(a.size());
    if(n<2 || n>(1<<23) || !std::has_single_bit(unsigned(n)) || a.size()!=b.size())
        throw std::invalid_argument("unsupported lifted NTT");
    R w=raised(3,R(PP)*((P-1)/n));
    Vec root(n/2);
    root[0]=1;
    for(int j=1;j<n/2;j++)root[j]=mul(root[j-1],w);
    if(mul(root.back(),w)!=MOD-1)throw std::logic_error("not a principal lifted root");
    lifted_transform(a,root,false);
    lifted_transform(b,root,false);
    for(int j=0;j<n;++j)a[j]=mul(a[j],b[j]);
    lifted_transform(a,root,true);
    std::reverse(a.begin()+1,a.end());
}

// Callers supply two equal padded lengths. For larger problem families
// the word-FFT constants scale with the bit lengths of n and the modulus.
inline void cyclic_product(Vec& a,Vec& b,int root_log=23) {
    int n=int(a.size());
    if(n<=32) {
        R out[32]{};
        for(int i=0;i<n;i++) if(a[i])for(int j=0;j<n;j++) if(b[j])
            out[(i+j)%n]=add(out[(i+j)%n],mul(a[i],b[j]));
        std::copy_n(out,n,a.begin());
    } else if(n<=(1<<root_log))lifted_product(a,b);
    else integer_fft::product(a,b);
}

inline Vec product(Vec a,Vec b) {
    int size=int(a.size()+b.size())-1;
    int n=int(std::bit_ceil(unsigned(size)));
    a.resize(n);b.resize(n);
    cyclic_product(a,b);
    a.resize(size);
    return a;
}
}
