// One digit box, no precomputed short-word tables. Each residue filter
// is handled independently. The product is exact before its reduction mod P^3.
#pragma once
#include "fold_ring.hpp"
#include <array>
#include <utility>

namespace packed_local {
using namespace carry_ring;
using Factors=std::vector<std::pair<int,int>>;

struct Layout {
    int radix_bits,slot,colors;
    std::size_t D,limbs;
    u64 budget;
    Layout(u64 n,const Factors& factors) {
        D=1;
        for(auto [p,e]:factors)D*=e+1;
        radix_bits=std::max(8,int(std::bit_width(n))/2);
        slot=60+int(std::bit_width(D));
        colors=int(factors.size())+1;
        std::size_t needed=(D*2*colors*slot+radix_bits-1)/radix_bits;
        limbs=std::bit_ceil(needed);
        budget=1;
        for(auto k=limbs;k>1;k/=2)budget*=3;
        budget+=D;
    }
    void put(Vec& x,std::size_t index,u32 v) const {
        std::size_t at=index*slot;
        std::size_t i=at/radix_bits;
        u64 z=u64(v)<<(at%radix_bits);
        const u64 mask=(1ULL<<radix_bits)-1;
        while(z){x[i++]|=z&mask;z>>=radix_bits;}
    }
    R get(const Vec& x,std::size_t index) const {
        std::size_t at=index*slot;
        int off=int(at%radix_bits),end=off+slot;
        std::size_t i=at/radix_bits;
        R value=0;
        for(int j=0;j<end;j+=radix_bits)value|=x[i++]<<j;
        return (value>>off)&((R(1)<<slot)-1);
    }
};

inline void raw(const R* x,const R* y,R* z,std::size_t n,R* scratch) {
    if(n<=16){
        std::fill_n(z,2*n,R(0));
        for(std::size_t i=0;i<n;++i) if(x[i])
            for(std::size_t j=0;j<n;++j)z[i+j]+=x[i]*y[j];
        return;
    }
    std::size_t h=n/2;
    raw(x,y,z,h,scratch);
    raw(x+h,y+h,z+n,h,scratch);
    R* u=scratch; R* v=u+h; R* mid=v+h;
    for(std::size_t j=0;j<h;j++) {u[j]=x[j]+x[h+j];v[j]=y[j]+y[h+j];}
    raw(u,v,mid,h,mid+n);
    for(std::size_t j=0;j<n;j++)mid[j]-=z[j]+z[n+j];
    for(std::size_t j=0;j<n;j++)z[j+h]+=mid[j];
}

inline void multiply(const Vec& x,const Vec& y,Vec& z,Vec& scratch,int bits) {
    raw(x.data(),y.data(),z.data(),x.size(),scratch.data());
    R carry=0;
    u64 mask=(1ULL<<bits)-1;
    for(R& a:z) {
        R t=carry+a;
        a=t&mask;
        carry=t>>bits;
    }
    if(carry)throw std::logic_error("Karatsuba coefficient overflow");
}

template<class Emit>
inline void compute(const Layout& plan,const Factors& factors,int A,int T,const u64* w,
                    const std::vector<int>& tag,const Emit& emit) {
    std::vector<u64> d(plan.D);
    std::vector<int> color(plan.D);
    d[0]=1;
    int stride=0;
    std::size_t cnt=1;
    for(auto [p,e]:factors) {
        u64 mult=1;
        for(int t=1;t<=e;t++) {
            mult*=p;
            for(std::size_t i=0;i<cnt;i++){
                d[t*cnt+i]=d[i]*mult;
                color[t*cnt+i]=(color[i]+t*stride)%plan.colors;
            }
        }
        stride=((e+1)*stride+1)%plan.colors;
        cnt*=e+1;
    }
    // For each digit sum u+v, a carry adds one to the color deficit.
    auto pos=[&](std::size_t i){return 2*plan.colors*i+color[i];};
    std::array<std::vector<std::size_t>,16> ids;
    for(std::size_t i=0;i<cnt;i++) if(d[i]>=u64(A) && d[i]<=u64(T))
        ids[tag[d[i]]&15].push_back(i);
    Vec x(plan.limbs),y(plan.limbs),z(2*plan.limbs),temp(4*plan.limbs);
    for(int ca=0;ca<16;ca++) if(!ids[ca].empty()) {
        std::fill(x.begin(),x.end(),0);
        for(auto i:ids[ca])plan.put(x,pos(i),u32(w[d[i]]));
        for(int cb=0;cb<16;cb++)if(!ids[cb].empty()){
            std::fill(y.begin(),y.end(),0);
            for(auto i:ids[cb])plan.put(y,pos(i),u32(w[d[i]]>>32));
            multiply(x,y,z,temp,plan.radix_bits);
            for(std::size_t i=0;i<cnt;i++){
                auto t=d[cnt-1-i];
                if(t<u64(A)||t>u64(T))continue;
                R value=plan.get(z,pos(i))+plan.get(z,pos(i)+plan.colors);
                if(value)emit(int(t),ca,cb,value%MOD);
            }
        }
    }
}
}
