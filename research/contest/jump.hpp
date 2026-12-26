// Exact sparse enumeration of reciprocal-strip candidates on a block of b.
// u, width, b and all products here satisfy 1 <= n <= 10^12.
#pragma once
#include <algorithm>
#include <cassert>
#include <cstdint>

namespace strip {
using I=std::int64_t;
inline I floor_div(I a,I b) { return a>=0?a/b:-((-a+b-1)/b); }
inline I ceil_div(I a,I b) { return -floor_div(-a,b); }

struct Fraction { I p,q,inv,residual; };

// Last continued-fraction convergent to A/M whose denominator is <= h.
// The previous denominator also gives the inverse of p modulo q.
inline Fraction fraction(I A,I M,int h) {
    I rem=M, next=A, q=1, qprev=0, p=0, pprev=1, sign=-1;
    while(next) {
        I a=rem/next;
        I den=a*q+qprev;
        if(den>h) break;
        I val=a*p+pprev;
        qprev=q;q=den;pprev=p;p=val;
        I r=rem-a*next;
        rem=next;next=r;sign=-sign;
    }
    I inv=sign>0?qprev:q-qprev;
    I delta=A*q-p*M;
    assert((p*inv-1)%q==0 && (delta>=0?delta:-delta)*h<M);
    return {p,q,inv,delta};
}

// Emit exactly the j in [0,h) for which (C+A*j) mod M is in [-left,right].
// The order of emission may differ from the integer order.
template<class Emit>
inline void modular_hits(I C,I A,I M,int h,I left,I right,Emit emit) {
    assert(C>=0 && C<M && A>=0 && A<M && left>=0 && right>=0 && left+right<M);
    auto [p,q,inv,r]=fraction(A,M,h);
    const I lo=-q*(left+C), hi=q*(right-C);
    const I u=ceil_div(lo-std::max<I>(0,r*(h-1)),M);
    const I v=floor_div(hi-std::min<I>(0,r*(h-1)),M);
    for(I k=u;k<=v;++k) {
        I start=0, stop=h-1;
        if(r>0) {
            start=std::max<I>(0,ceil_div(lo-k*M,r));
            stop=std::min<I>(stop,floor_div(hi-k*M,r));
        } else if(r<0) {
            start=std::max<I>(0,ceil_div(k*M-hi,-r));
            stop=std::min<I>(stop,floor_div(k*M-lo,-r));
        }
        if(start<=stop) {
            I z=(k*inv-start)%q;
            for(I j=start+(z<0?z+q:z);j<=stop;j+=q) emit(int(j));
        }
    }
}

// Cover every b in [first,last] for which an integer c can obey
// |u-b*c| <= width. On dense intervals delegate to the contiguous kernel.
template<class Visit,class Dense>
inline void candidates(I u,I width,int first,int last,int root,int scan,
                       Visit visit,Dense dense) {
    int b=first;
    int stop=int(std::min<I>(last,std::max<I>(I(scan)*root,2*width)));
    if(b<=stop) {
        dense(b,stop);
        b=stop+1;
    }
    while(b<=last) {
        const int h=std::min(last-b+1,std::max(1,b/root));
        const I c0=b+h/2;
        const I M=c0*c0;
        const I t=(width*M+b-1)/b;
        const I error=(u*(h/2)*(h/2)+b-1)/b;
        if(2*t+error>=M) {
            dense(b,b+h-1);
        } else {
            I C=(u*(2*c0-b))%M;
            I A=(M-u%M)%M;
            modular_hits(C,A,M,h,t+error,t,[&](int j){visit(b+j);});
        }
        b+=h;
    }
}
}
