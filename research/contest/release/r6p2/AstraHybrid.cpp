// R6.2. Exact block-sieve convolution, adapted from xiaowang5242's V7 (#427343).
// Pair rows at ratios 1:2:4. A centered NTT has a bounded exact correction.
// On wide spans, folded ring products and hybrid low products/high zeta transforms.
// Coarse polynomial support is measured on every actual tag, including ties.
// The earlier outer-only version and contributors are identified below.
// 6.3Astra Algorithm Research | xiaowang5242 | AI-assisted
// Library Checker - Dirichlet Convolution and Prefix Sums
// GNU C++23, x86-64 AVX2 + BMI2 + LZCNT. 1 <= N <= 10^12. T cases.
// V7 by XiaoQi, based on V6 (#427012). Single-threaded GNU C++23.
// Compared with sounansya's #427249 (qandori/cp-library). V7 also uses
// adaptive widths, reciprocal row bounds, and Linux page hints.
// Eight pairs per assembly iteration, no scalar alignment prologue.
// V7 keeps V6's packed assembly kernel, reverse reconstruction and tiled output.
// V6 by XiaoQi, based on Xiaoli V5 (#427005).
// V6: pipeline lookups across loop backedges, adapt tile sizes,
// reconstruct small prefixes in reverse, recycle their storage for mid.
// V5 by Xiaoli, built on XiaoQi V4 (#426992) and Xiaoli V3 (#426991).
// V4: tile-wise output, vector tile initialization, fast initial differences.
// V5: three-field AVX2 parser, storage reuse, bounded reciprocal rounding,
// aligned streaming accesses and shorter tiles near the cube root.
// Inspired by the small-quotient loop of #426988. GNU as, AT&T syntax.
// Compile with g++ -std=gnu++23 -O2 (x86-64, default assembler dialect).
// V7: O(N^(2/3)) time. Static workspace dimensioned for the maximum N.
// IntegerBlockFast: reverse quotient tiles + packed 64-bit accumulators.
// AVX2 and delayed reduction inspired by reinsirk's CC0 submission #426853.
// Article: https://www.luogu.com.cn/article/nh2cr8a6
#include <bits/stdc++.h>
#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#endif
#ifdef __linux__
#include <sys/stat.h>
#include <sys/mman.h>
#include <unistd.h>
#endif
#include <immintrin.h>
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC optimize("O3")
#pragma GCC target("avx2,bmi2,lzcnt")
#endif

// ---- grid.hpp ----
// Integer logarithm enclosure and a centered, symmetric label grid.
// This header uses the contest limit n <= 10^12 (Q >= 2^18 * n).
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

// ---- jump.hpp ----
// Exact sparse enumeration of reciprocal-strip candidates on a block of b.
// u, width, b and all products here satisfy 1 <= n <= 10^12.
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

// ---- ntt.hpp ----
// Exact convolution over F_998244353. Two forward DIF transforms and one
// positive-root DIT, reversing the result. AVX2, lengths 64..2^23.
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

// ---- fold_band.hpp ----
// Weighted radix folding on the clipped cube A <= x,y,t <= T.
// Binary logarithm labels by integer squaring, then one full and one
// odd-only equality convolution at each refinement.

// ---- repair.hpp ----
// Segmented boundary repair. For long factor lists use ranked subset
// convolution on the squarefree part. The shared K-th digit is extracted
// outside this routine; all its arithmetic takes place modulo P^3.

// ---- fold_ring.hpp ----
// Deterministic polynomial multiplication modulo P^3, P=998244353.
// Lifted NTT up to 2^23 and an integer fixed-point fallback for larger
// lengths. Lengths 1..32 are a constant-size cyclic base case.

// ---- word_fft.hpp ----
// Fixed-point fallback for polynomial products outside the available root
// range. All butterfly arithmetic is integer, including root construction.
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace integer_fft {
using U=std::uint64_t;
using W=__uint128_t;
constexpr int frac=8, words=13, bits=64*frac;
constexpr W modulus=W(998244353)*998244353*998244353;
constexpr int max_log=28;

// Sign and magnitude, scaled by 2^512. The spare 320 integer bits cover
// the unnormalized inverse of a squared length-2^28 spectrum.
struct Number {
    std::array<U,words> d{};
    bool negative=false;

    Number()=default;
    explicit Number(W x) {d[frac]=U(x);d[frac+1]=U(x>>64);}
    static int cmp(const Number& a,const Number& b) {
        for(int i=words-1;i>=0;--i) {
            if(a.d[i]>b.d[i])return 1;
            if(a.d[i]<b.d[i])return -1;
        }
        return 0;
    }
    void subtract(const Number& b) {
        U borrow=0;
        for(int i=0;i<words;i++) {
            W v=(W(1)<<64)+d[i]-b.d[i]-borrow;
            d[i]=U(v);borrow=1-U(v>>64);
        }
        if(borrow)throw std::logic_error("magnitude subtraction underflow");
    }
    void left(int dist,U digit=0) {
        U carry=digit;
        for(auto& x:d) {
            U next=x>>(64-dist);
            x=(x<<dist)|carry;
            carry=next;
        }
        if(carry)throw std::overflow_error("radix shift");
    }
    Number half() const {
        Number y;
        for(int i=0;i<words;i++) {
            y.d[i]=d[i]>>1;
            if(i+1<words)y.d[i]|=d[i+1]<<63;
        }
        y.negative=negative;
        return y;
    }
    friend Number operator-(Number a) {a.negative=!a.negative;return a;}
    friend Number operator+(const Number& a,const Number& b) {
        if(a.negative!=b.negative) {
            if(cmp(a,b)>=0){Number r=a;r.subtract(b);return r;}
            Number r=b;r.subtract(a);return r;
        }
        Number r;
        U carry=0;
        for(int i=0;i<words;i++) {
            W t=W(a.d[i])+b.d[i]+carry;
            r.d[i]=U(t);carry=U(t>>64);
        }
        if(carry)throw std::overflow_error("radix addition");
        r.negative=a.negative;
        return r;
    }
    friend Number operator-(const Number& a,const Number& b){return a+(-b);}
    friend Number operator*(const Number& a,const Number& b){
        std::array<U,2*words> v{};
        for(int i=0;i<words;i++)if(a.d[i]){
            U carry=0;
            for(int j=0;j<words;j++) {
                W t=W(a.d[i])*b.d[j]+v[i+j]+carry;
                v[i+j]=U(t);carry=U(t>>64);
            }
            v[i+words]=carry;
        }
        Number out;
        for(int i=0;i<words;i++)out.d[i]=v[frac+i];
        for(int i=words+frac;i<2*words;i++)if(v[i])
            throw std::overflow_error("fixed-point product");
        out.negative=a.negative!=b.negative;
        return out;
    }
    // Restoring square root of a value in [0,1]. Extract two integer bits
    // per round from the radicand represented as x*2^512.
    Number sqrt_unit() const {
        Number q,rem;
        for(int i=bits;i>=0;--i) {
            int at=2*i-bits;
            U digit=at<0?0:(d[at/64]>>(at%64))&3;
            rem.left(2,digit);
            q.left(1);
            Number trial=q;
            trial.left(1,1);
            if(cmp(rem,trial)>=0){rem.subtract(trial);q.d[0]|=1;}
        }
        return q;
    }
    W rounded_mod(int shift) const {
        unsigned top=unsigned((d[frac]>>(shift-2))&3);
        if(top==1 || top==2)throw std::logic_error("ambiguous FFT rounding");
        W result=0;
        bool any=top==3;
        for(int i=words-1;i>=frac;i--) {
            U limb=d[i]>>shift;
            if(i+1<words)limb|=d[i+1]<<(64-shift);
            any=any || limb;
            result=((result<<32)+(limb>>32))%modulus;
            result=((result<<32)+std::uint32_t(limb))%modulus;
        }
        if(any && negative)throw std::logic_error("negative FFT coefficient");
        if(top==3)result=(result+1)%modulus;
        return result;
    }
};

struct Complex {
    Number re,im;
    friend Complex operator+(const Complex& x,const Complex& y){return {x.re+y.re,x.im+y.im};}
    friend Complex operator-(const Complex& x,const Complex& y){return {x.re-y.re,x.im-y.im};}
    friend Complex operator*(const Complex& x,const Complex& y) {
        Number a=x.re*y.re,b=x.im*y.im;
        return {a-b,(x.re+x.im)*(y.re+y.im)-a-b};
    }
    Complex square() const {
        Number a=re*im;
        return {(re+im)*(re-im),a+a};
    }
};

inline const std::array<Complex,max_log+1>& roots() {
    static const auto data=[](){
        std::array<Complex,max_log+1> r{};
        Number one(1);
        r[1]={-one,Number()};
        r[2]={Number(),one};
        for(int k=3;k<=max_log;k++) {
            const Number& c=r[k-1].re;
            r[k]={(one+c).half().sqrt_unit(),(one-c).half().sqrt_unit()};
        }
        return r;
    }();
    return data;
}

inline void transform(std::vector<Complex>& a,bool inverse) {
    int n=int(a.size());
    for(int i=1,j=0;i<n;i++){
        int b=n>>1;
        while(j&b){j^=b;b>>=1;}
        j^=b;
        if(i<j)std::swap(a[i],a[j]);
    }
    for(int h=1,k=1;h<n;h*=2,k++){
        Complex delta=roots()[k];
        if(inverse)delta.im=-delta.im;
        Complex w{Number(1),Number()};
        for(int j=0;j<h;++j) {
            for(int i=j;i<n;i+=2*h) {
                Complex u=a[i],v=j?w*a[i+h]:a[i+h];
                a[i]=u+v;
                a[i+h]=u-v;
            }
            if(j+1<h)w=w*delta;
        }
    }
}

// Square the transform of a+i*b. The imaginary part of the inverse
// is exactly 2*n*(a*b) before rounding, including cyclic wrap.
inline void product(std::vector<W>& a,const std::vector<W>& b) {
    int n=int(a.size());
    if(a.size()!=b.size() || n<2 || !std::has_single_bit(unsigned(n)) || n>(1<<max_log))
        throw std::invalid_argument("invalid fixed-point transform length");
    std::vector<Complex> x(n);
    for(int i=0;i<n;i++) {
        if(a[i]>=modulus || b[i]>=modulus)throw std::invalid_argument("invalid lifted residue");
        x[i]={Number(a[i]),Number(b[i])};
    }
    transform(x,false);
    for(auto& z:x)z=z.square();
    transform(x,true);
    int shift=1+std::countr_zero(unsigned(n));
    for(int i=0;i<n;i++)a[i]=x[i].im.rounded_mod(shift);
}
}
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

// ---- packed_local.hpp ----
// One digit box, no precomputed short-word tables. Each residue filter
// is handled independently. The product is exact before its reduction mod P^3.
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

// ---- zeta_kernel.hpp ----
// R6. The low binary axes are coefficients of one packed integer.
// Higher axes are transformed by the weighted subset zeta recurrence.
// A packed scalar product handles all low axes, with no short-word table.

// ---- slot_arithmetic.hpp ----
// Packed boundary kernel. The base-2^w limbs are explicit, so the finite
// implementation exercises alignment carries as well as the word algorithm.
// This path is intended for asymptotic inputs and for independent checks.
#include <array>
#include <cassert>
#include <deque>
#include <tuple>
#include <utility>

namespace area {
using namespace carry_ring;
using Factors=std::vector<std::pair<int,int>>;

// The compact zeta path stores limbs in uint32_t. Products and carries
// are formed in R first. The earlier R5 test kernel stores R directly.
template<class Limb>
struct BasicPlan {
    using Vec=std::vector<Limb>;
    int L,ell,w,cap,E,q,depth,beta;
    u64 mask;
    std::vector<Vec> powers;
    BasicPlan(u64 n,int digits):L(int(std::bit_width(n))),
        ell(std::max(1,int(std::bit_width(unsigned(L-1))))),
        cap(std::max(1,L/(digits*ell))),q(digits) {}
    void layout(int width,int degree,int levels){
        w=width;E=degree;depth=levels;
        beta=30*q*depth+2;
        mask=(1ULL<<w)-1;
    }

    // C = P^q. Only the low-digit correction needs q>1. In the finite
    // implementation q=3 suffices for both possible alias distances.
    std::size_t length(std::size_t cells) const {return cells*beta;}
    std::size_t limbs(std::size_t bits) const {return (bits+w-1)/w;}
    void prepare() {
        Vec x{1};
        powers.push_back(x);
        for(int i=1;i<=depth;i++) {
            for(int j=0;j<q;j++) {
                R carry=0;
                for(auto& v:x) {
                    R y=R(v)*P+carry;
                    v=y&mask;
                    carry=y>>w;
                }
                while(carry){x.push_back(carry&mask);carry>>=w;}
            }
            powers.push_back(x);
        }
    }
    // Slotwise multiplication by the same C^e. The slot bounds ensure
    // that ordinary word multiplication never carries between slots.
    Vec scale(const Vec& x,int e) const {
        if(e==0 || x.empty())return x;
        std::vector<R> tmp(x.size());
        const auto& b=powers[e];
        for(std::size_t i=0;i<x.size();i++) if(x[i]) {
            if(i+b.size()>x.size())throw std::logic_error("packet scale exceeds word");
            for(std::size_t j=0;j<b.size();j++)tmp[i+j]+=R(x[i])*b[j];
        }
        R carry=0;
        Vec y(x.size());
        for(std::size_t i=0;i<x.size();++i) {
            R t=tmp[i]+carry;
            y[i]=Limb(t&mask);
            carry=t>>w;
        }
        if(carry)throw std::logic_error("packet scale overflow");
        return y;
    }
    // A leaf contains a single slot. Its value is divisible by C^E,
    // even after combining contributions from different v.
    R decode(Vec x) const {
        for(int j=0;j<q*E;++j) {
            u64 rem=0;
            for(auto i=x.rbegin();i!=x.rend();++i) {
                u64 z=(rem<<w)+u64(*i);
                *i=z/P;rem=z%P;
            }
            if(rem)throw std::logic_error("shared exponent did not divide");
        }
        R out=0;
        for(auto i=x.rbegin();i!=x.rend();++i)out=((out<<w)+*i)%power[q];
        return out;
    }
    void subtract(Vec& x,const Vec& y) const {
        R borrow=0;
        for(std::size_t i=0;i<x.size();i++) {
            R z=x[i]+(R(1)<<w)-y[i]-borrow;
            x[i]=z&mask;borrow=1-(z>>w);
        }
        if(borrow)throw std::logic_error("packet subtraction underflow");
    }
    void limits(const Vec& unit,int degree,Vec& guard,Vec& bias) const {
        guard.resize(unit.size());
        insert(guard,beta-1,unit);
        bias=guard;
        subtract(bias,scale(unit,depth-degree));
    }

    // All destinations below are zero or bit-disjoint before insertion.
    void place(Vec& x,std::size_t offset,R v) const {
        std::size_t j=offset/w;
        int s=int(offset%w);
        while(v) {
            x[j++]|=(v<<s)&mask;
            v>>=w-s;
            s=0;
        }
    }
    void insert(Vec& dst,std::size_t where,const Vec& src) const {
        if(src.empty())return;
        std::size_t at=where/w;
        int off=int(where%w);
        R carry=0;
        for(R x:src) {
            R y=(x<<off)|carry;
            if(at<dst.size())dst[at]|=y&mask;
            else if(y)throw std::logic_error("packed input exceeds storage");
            ++at;
            carry=y>>w;
        }
        if(carry) {
            if(at>=dst.size())throw std::logic_error("packed input carry exceeds storage");
            dst[at]|=carry;
        }
    }
    Vec slice(const Vec& x,std::size_t offset,std::size_t count) const {
        Vec v(limbs(count));
        std::size_t j=offset/w;
        int off=int(offset%w);
        for(Limb& y:v) {
            if(j<x.size())y=x[j]>>off;
            if(off && j+1<x.size())y|=(R(x[j+1])<<(w-off))&mask;
            ++j;
        }
        if(count%w)v.back()&=(R(1)<<(count%w))-1;
        return v;
    }
    void add_word(Vec& x,const Vec& y) const {
        R carry=0;
        for(std::size_t j=0;j<x.size();j++) {
            R a=R(x[j])+y[j]+carry;
            x[j]=a&mask;
            carry=a>>w;
        }
        if(carry)throw std::logic_error("unexpected high carry");
    }
    // For each active beta-bit slot, x+y<2*node_modulus<2^(beta-1).
    // A biased subtraction turns the top bit into a comparison flag.
    void merge(Vec& x,const Vec& y,const Vec& bias,const Vec& guard) const {
        if(x.empty()){x=y;return;}
        add_word(x,y);
        Vec shifted=x; add_word(shifted,bias);
        Vec high(x.size());
        for(std::size_t j=0;j<x.size();j++)high[j]=shifted[j]&guard[j];
        Vec ones=slice(high,beta-1,x.size()*w);
        R borrow=0;
        for(std::size_t j=0;j<x.size();j++) {
            R a=high[j]+(R(1)<<w)-ones[j]-borrow;
            borrow=1-(a>>w);
            R take=a&mask;
            x[j]^=(x[j]^shifted[j])&take;
        }
        if(borrow)throw std::logic_error("guard underflow");
    }
};
}
#include <memory>

namespace zeta_kernel {
using namespace carry_ring;
using Vec=std::vector<u32>;
struct Plan : area::BasicPlan<u32> {
    u64 strong_limit=1;
    explicit Plan(u64 n,int digits):area::BasicPlan<u32>(n,digits) {
        // 37# > 2*10^12, so all allowed numbers have <=11 different primes.
        const int degree=std::min({L+1,12*ell,11});
        // C^(E+r+2)*2^(2r) bounds one root slot. Since C>2^29
        // the following precision leaves room for all inverse steps.
        layout(std::max(8,4*L/5),degree,3*degree+3+(2*degree+28)/29);
        cap=int(std::bit_floor(unsigned(cap)));
        for(int i=0;i<120 && strong_limit<=2*n;++i)strong_limit*=L;
    }
    u64 estimate(int axes,u64 assignments) const {
        u64 words=limbs(length(cap));
        return assignments*(1+axes+(u64(1)<<axes)/cap)*words*words;
    }
    std::size_t width(int i) const {return length(std::size_t(1)<<i);}
    // Keep only the first 'bits' bits. A block consists of up to cap slots,
    // so that it fits in O(1) words of Theta(log n) bits each. Coefficients
    // are positive here. The number of terms times 2^(2*w) fits in R.
    Vec low_product(const Vec& x,const Vec& y,std::size_t bits) const {
        std::size_t sz=x.size();
        std::vector<R> tmp(sz);
        std::vector<std::size_t> ids;
        for(std::size_t j=0;j<sz;++j)if(y[j])ids.push_back(j);
        for(std::size_t i=0;i<sz;++i)if(x[i]) {
            for(std::size_t j:ids) {
                if(i+j>=sz)break;
                tmp[i+j]+=R(x[i])*y[j];
            }
        }
        R carry=0;
        Vec z(sz);
        for(std::size_t i=0;i<sz;i++){
            R v=tmp[i]+carry;
            carry=v>>w;
            z[i]=u32(v&mask);
        }
        if(bits%w)z.back()&=(R(1)<<(bits%w))-1;
        return z;
    }
    Vec root_product(const Vec& x,const Vec& y,int axes) const {
        std::size_t total=width(axes),block=std::min(total,length(cap));
        Vec out(limbs(total));
        for(std::size_t k=0;k<total;k+=block) {
            Vec left=slice(x,k,block),right=slice(y,k,block);
            insert(out,k,low_product(left,right,block));
        }
        return scale(out,E-axes);
    }
};

struct Stats {
    u64 calls=0,root_cells=0,high_packets=0,split_nodes=0,keys=0,products=0,outputs=0;
    u64 low_axes=0,high_axes=0,assignments=0,hits=0,high_subtractions=0;
};
struct Record {
    int level,base=0;
    std::array<Vec,16> f,g;
    std::array<Vec,32> pending;
    Record* child[2]{};
    explicit Record(int i):level(i){}
};
struct Limits {Vec unit,guard,bias,modulus;};

class Atlas {
    Plan p;
    int A,T,cache_end;
    const u64* w;
    const std::vector<int>& tag;
    Stats& stats;
    std::vector<std::vector<std::vector<Record*>>> index;
    std::vector<Record*> leaves;
    std::deque<Record> permanent,local;
    std::vector<Limits> bounds;
    std::vector<u64> prefix;
    int rank=0;

    void prepare_bounds(int axes) {
        while(int(bounds.size())<=axes) {
            int i=int(bounds.size());
            Limits b;
            b.unit.resize(p.limbs(p.width(i)));
            if(i==0)b.unit[0]=1;
            else {
                p.insert(b.unit,0,bounds.back().unit);
                p.insert(b.unit,p.width(i-1),bounds.back().unit);
            }
            p.limits(b.unit,i,b.guard,b.bias);
            b.modulus=p.scale(b.unit,p.depth-i);
            bounds.push_back(std::move(b));
        }
    }

    // Low axes concatenate (L,C*R). Higher axes concatenate (L,L+C*R).
    void join(std::array<Vec,16>& dst,const std::array<Vec,16>& left,
              const std::array<Vec,16>& right,int i) const {
        const std::size_t half=p.width(i-1);
        const bool high=(1<<i)>p.cap;
        for(int c=0;c<16;c++) {
            if(left[c].empty() && right[c].empty())continue;
            Vec& packed=dst[c];
            packed.resize(p.limbs(2*half));
            p.insert(packed,0,left[c]);
            Vec upper=p.scale(right[c],1);
            if(high && !left[c].empty()) {
                if(upper.empty())upper=left[c];
                else p.add_word(upper,left[c]);
            }
            p.insert(packed,half,upper);
        }
    }

    // d = u * prefix[i] is squarefree. Its first i primes specify the
    // remaining low axes. 'stride' contains only powerful-part primes.
    Record* fetch(int stride,u64 u,int i) {
        if(u64(stride)*u>u64(T))return nullptr;
        u64 d=u*prefix[i],top=d*stride;
        if(top<u64(A))return nullptr;
        // A leaf depends only on the actual integer index, even when
        // reached through different assignments of the powerful part.
        const bool cached=!i || top<=u64(cache_end);
        if(!i) {
            if(leaves[top]) {
                ++stats.hits;
                return leaves[top];
            }
        } else if(cached) {
            auto& by_value=index[stride];
            if(by_value.empty())by_value.resize(cache_end/stride+1);
            auto& by_level=by_value[d];
            if(by_level.size()<=std::size_t(i))by_level.resize(i+1);
            if(by_level[i]) {
                ++stats.hits;
                return by_level[i];
            }
        }
        Record rec(i);
        if(i==0) {
            int t=int(top),col=tag[t]&15;
            rec.base=t;
            auto put=[&](Vec& z,u32 value){
                z.resize(p.limbs(p.width(0)));
                p.place(z,0,value);
            };
            put(rec.f[col],u32(w[t]));
            put(rec.g[col],u32(w[t]>>32));
        } else {
            rec.child[0]=fetch(stride,u,i-1);
            rec.child[1]=fetch(stride,u*(prefix[i]/prefix[i-1]),i-1);
            static const std::array<Vec,16> empty{};
            auto l=rec.child[0],r=rec.child[1];
            join(rec.f,l?l->f:empty,r?r->f:empty,i);
            join(rec.g,l?l->g:empty,r?r->g:empty,i);
            if((1<<i)>p.cap)++stats.high_axes;
            else ++stats.low_axes;
        }
        if(cached) {
            ++stats.keys;
            permanent.push_back(std::move(rec));
            if(!i)return leaves[top]=&permanent.back();
            return index[stride][d][i]=&permanent.back();
        }
        ++stats.split_nodes;
        local.push_back(std::move(rec));
        return &local.back();
    }
    void update(Record* node,int color,const Vec& value) {
        const auto& b=bounds[node->level];
        p.merge(node->pending[color],value,b.bias,b.guard);
    }
    template<class Emit>
    void drain(std::deque<Record>& nodes,const Emit& emit) {
        for(auto it=nodes.rbegin();it!=nodes.rend();++it) {
            int i=it->level;
            for(int c=0;c<32;c++) {
                const Vec& v=it->pending[c];
                if(v.empty())continue;
                if(!i) {
                    emit(it->base,c,p.decode(v));
                    ++stats.outputs;
                    continue;
                }
                std::size_t half=p.width(i-1);
                Vec x=p.slice(v,0,half),y=p.slice(v,half,half);
                auto lo=it->child[0],hi=it->child[1];
                if((1<<i)<=p.cap) {
                    // Low coefficient i is read in complement order.
                    if(lo)update(lo,c,y);
                    if(hi)update(hi,c,p.scale(x,1));
                } else {
                    // Signed adjoint. Add B_i before taking y-x. The child
                    // bound B_(i-1) = C*B_i also accommodates C*y.
                    if(lo) {
                        Vec diff=p.slice(bounds[i].modulus,0,half);
                        p.add_word(diff,y);
                        p.subtract(diff,x);
                        update(lo,c,diff);
                        ++stats.high_subtractions;
                    }
                    if(hi)update(hi,c,p.scale(y,1));
                }
            }
        }
        nodes.clear();
    }

public:
    Atlas(Plan plan,int m_,int A_,int T_,const u64* w_,const std::vector<int>& input_tag,
          Stats& s):p(std::move(plan)),A(A_),T(T_),
          cache_end(std::max(1,m_/(p.ell*p.ell*p.ell))),w(w_),tag(input_tag),stats(s),
          index(cache_end+1),leaves(T_+1) {
        p.prepare();
    }
    void begin(const std::vector<int>& primes) {
        rank=int(primes.size());
        if(rank>p.E)throw std::logic_error("excess squarefree rank");
        ++stats.calls;
        prepare_bounds(rank);
        prefix.assign(1,1);
        for(int prime:primes)prefix.push_back(prefix.back()*prime);
    }
    template<class Emit>
    void apply(int a,int b,int c,bool positive,bool low_digits,const Emit& emit) {
        Record* dest=fetch(c,1,rank);
        if(dest) {
            auto rf=fetch(a,1,rank),rg=fetch(b,1,rank);
            if(rf && rg) {
                ++stats.assignments;
                stats.root_cells+=u64(1)<<rank;
                stats.high_packets+=std::max(1,(1<<rank)/p.cap);
                for(int x=0;x<16;x++)if(!rf->f[x].empty())
                    for(int y=0;y<16;y++)if(!rg->g[y].empty()) {
                        if(low_digits && !((x|y)&1))continue;
                        int code=((x+y)&15)+(positive?0:16);
                        update(dest,code,p.root_product(rf->f[x],rg->g[y],rank));
                        ++stats.products;
                    }
            }
        }
        drain(local,emit);
    }
    template<class Emit>
    void finish(const Emit& emit){drain(permanent,emit);}
};
}
#include <memory>
#include <array>
#include <utility>

namespace boundary {
using namespace carry_ring;
using Factors=std::vector<std::pair<int,int>>;

struct Counts {
    u64 integers=0,leaves=0,ranked=0,packed=0,slices=0,updates=0;
    zeta_kernel::Stats atlas;
};
enum class Type { centered, final_band, low_digits };
enum class Selection { adaptive, ranked, packed, packet };

inline int select(Type which,bool true_side,int a,int b,int c) {
    const int z=(a+b+c)&15;
    if(which==Type::centered) {
        const bool approx=(z==0 || z>=8);
        return true_side==approx ? -1 : true_side?0:1;
    }
    if(which==Type::final_band) return (1<=z && z<=4)?0:-1;
    if((c&1) && z==0)return 0;
    if((a&b&1) && z==((c&1)?15:0))return 1;
    return -1;
}

inline std::vector<int> primes_up_to(int m) {
    std::vector<char> mark(m+1);
    std::vector<int> primes;
    for(int p=2;p<=m;p++)if(!mark[p]) {
        primes.push_back(p);
        if(p<=m/p)for(int q=p*p;q<=m;q+=p)mark[q]=1;
    }
    return primes;
}

// Split complete prime powers among the three slots once.
template<class F>
inline void triples(const Factors& fac,int top,const F& callback) {
    auto dfs=[&](auto& self,int i,u64 a,u64 b,u64 c)->void {
        if(a>u64(top) || b>u64(top) || c>u64(top))return;
        if(i==int(fac.size())){callback(int(a),int(b),int(c));return;}
        auto [p,e]=fac[i];
        u64 pow=1;
        for(int j=0;j<e;j++)pow*=p;
        for(int j=0;j<=e;++j) {
            u64 y=b,z=pow*c;
            for(int t=0;t<=e-j;t++) {
                self(self,i+1,a,y,z);
                if(t<e-j){y*=p;z/=p;}
            }
            if(j<e){a*=p;pow/=p;}
        }
    };
    dfs(dfs,0,1,1,1);
}

inline void subset_sum(Vec& v,int q,bool inverse) {
    int width=q+1;
    for(int p=1;p<(1<<q);p*=2)
        for(int mask=0;mask<(1<<q);++mask) if(mask&p) {
            int a=mask*width,b=(mask-p)*width;
            for(int i=0;i<width;i++) v[a+i]=inverse?sub(v[a+i],v[b+i]):add(v[a+i],v[b+i]);
        }
}

template<class Emit>
inline void process(u64 v,u64 n,const Factors& fac,int A,int T,const u64* w,
                    const std::vector<int>& tag,const std::vector<int>& third,
                    Type which,Selection selection,const Emit& emit,Counts& stats) {
    ++stats.integers;
    auto put=[&](int t,int kind,R term){
        if(kind>=0){emit(t,kind,term);++stats.updates;}
    };
    int q=0;
    u64 direct=1,ranked=1;
    for(auto [p,e]:fac) {
        direct*=u64(e+1)*(e+2)/2;
        if(e==1) ++q;
        else ranked*=u64(e+1)*(e+2)/2;
    }
    ranked*=(u64(1)<<q)*(q+1)*(q+1);
    packed_local::Layout layout(n,fac);
    if(selection==Selection::packed ||
       (selection==Selection::adaptive && std::min(direct,ranked)>layout.budget)) {
        ++stats.packed;
        packed_local::compute(layout,fac,A,T,w,tag,[&](int t,int ca,int cb,R term) {
            put(t,select(which,v<=n,ca,cb,third[t]),term);
        });
        return;
    }
    if(selection==Selection::adaptive && direct<=ranked) {
        triples(fac,T,[&](int x,int y,int t){
            ++stats.leaves;
            if(x<A || y<A || t<A)return;
            int kind=select(which,v<=n,tag[x],tag[y],third[t]);
            put(t,kind,u64(u32(w[x]))*(w[y]>>32));
        });
        return;
    }
    ++stats.ranked;
    Factors strong;
    std::vector<u64> divisors(1,1);
    for(auto [p,e]:fac) {
        if(e>1)strong.emplace_back(p,e);
        else {
            int d=int(divisors.size());
            for(int i=0;i<d;++i)divisors.push_back(divisors[i]*p);
        }
    }
    const int size=1<<q,width=q+1;
    triples(strong,T,[&](int a,int b,int c){
        ++stats.slices;
        std::array<Vec,16> f,g;
        auto insert=[&](auto& bits,int mask,u64 i,bool first){
            if(i<u64(A) || i>u64(T))return;
            const int code=tag[i]&15;
            auto &arr=bits[code];
            if(arr.empty())arr.resize(width*size);
            arr[width*mask+std::popcount(unsigned(mask))]=first?u32(w[i]):w[i]>>32;
        };
        for(int i=0;i<size;++i){
            insert(f,i,a*divisors[i],true);
            insert(g,i,b*divisors[i],false);
        }
        for(auto& x:f)if(!x.empty())subset_sum(x,q,false);
        for(auto& y:g)if(!y.empty())subset_sum(y,q,false);
        Vec prod(size*width);
        for(int i=0;i<16;i++) if(!f[i].empty())
            for(int j=0;j<16;j++) if(!g[j].empty()) {
                if(which==Type::low_digits && !(i&1) && !(j&1)) continue;
                std::fill(prod.begin(),prod.end(),0);
                for(int mask=0;mask<size;++mask) {
                    int pos=width*mask;
                    for(int x=0;x<=q;++x) if(f[i][pos+x])
                        for(int y=0;y<=q-x;++y) if(g[j][pos+y])
                            prod[pos+x+y]=add(prod[pos+x+y],mul(f[i][pos+x],g[j][pos+y]));
                }
                subset_sum(prod,q,true);
                for(int mask=0;mask<size;++mask) {
                    R term=prod[mask*width+std::popcount(unsigned(mask))];
                    u64 t=c*divisors[size-1-mask];
                    if(term && t>=u64(A) && t<=u64(T))
                        put(int(t),select(which,v<=n,i,j,third[t]),term);
                }
            }
    });
}

template<class Valid,class Emit>
inline void interval(u64 n,u64 lo,u64 hi,int m,int A,int T,const u64* w,
                     const std::vector<int>& tag,const std::vector<int>& third,
                     const std::vector<int>& primes,Type which,
                     Selection selection,const Valid& valid,const Emit& emit,Counts& stats) {
    const int digits=which==Type::low_digits?3:1;
    const zeta_kernel::Plan plan(n,digits);
    const int chunk=std::max(1,m/plan.ell);
    const bool near=int(std::bit_width(hi))+32*plan.ell>=plan.L;
    std::unique_ptr<zeta_kernel::Atlas> atlas;
    // Low-digit corrections have no even/even products. For this type
    // one odd representative recovers all parity information from the sum.
    auto publish=[&](int t,int code,R term){
        int a=which==Type::low_digits?1:0;
        int kind=select(which,code<16,a,(code-a)&15,third[t]);
        if(kind>=0){emit(t,kind,term);++stats.updates;}
    };
    for(u64 first=lo;first<=hi;first+=chunk) {
        int len=int(std::min<u64>(chunk,hi-first+1));
        std::vector<u64> rem(len);
        std::vector<Factors> fac(len);
        for(int j=0;j<len;j++)rem[j]=first+j;
        for(int p:primes) {
            if(u64(p)*p>hi)break;
            for(int j=int((p-first%p)%p);j<len;j+=p) {
                int e=0;
                do{rem[j]/=p;++e;}while(rem[j]%p==0);
                fac[j].emplace_back(p,e);
            }
        }
        for(int j=0;j<len;j++){
            if(rem[j]>u64(T) || !valid(first+j))continue;
            if(rem[j]>1)fac[j].emplace_back(int(rem[j]),1);
            int axes=0;
            u64 strong=1,direct=1,assignments=1;
            for(auto [p,e]:fac[j]) {
                direct*=u64(e+1)*(e+2)/2;
                if(e==1)++axes;
                else {
                    for(int i=0;i<e;++i)strong*=p;
                    assignments*=u64(e+1)*(e+2)/2;
                }
            }
            const u64 ranked=assignments*(u64(1)<<axes)*(axes+1)*(axes+1);
            const bool normal=near && strong<=plan.strong_limit && axes<=plan.E;
            if(selection==Selection::packet || (selection==Selection::adaptive &&
                    normal && std::min(direct,ranked)>plan.estimate(axes,assignments))) {
                if(!atlas)atlas=std::make_unique<zeta_kernel::Atlas>(plan,m,A,T,w,tag,stats.atlas);
                ++stats.integers;
                Factors powers;
                std::vector<int> list;
                for(auto [p,e]:fac[j]) {
                    if(e==1)list.push_back(p);
                    else powers.emplace_back(p,e);
                }
                atlas->begin(list);
                triples(powers,T,[&](int a,int b,int c){
                    atlas->apply(a,b,c,first+j<=n,which==Type::low_digits,publish);
                });
            } else process(first+j,n,fac[j],A,T,w,tag,third,which,selection,emit,stats);
        }
    }
    if(atlas)atlas->finish(publish);
}
}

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

// ---- outer_rank.hpp ----
// Exact contributions with a,b>=A, a*b<=l and third coordinate >m.
// One ranked subset product and both of its transposes on each powerful part.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <utility>
#include <vector>
namespace outer_rank {
using U=std::uint32_t;
using W=std::uint64_t;
constexpr U p=998244353;
inline U add(U a,U b){return a+b>=p?a+b-p:a+b;}
inline U sub(U a,U b){return a>=b?a-b:a+p-b;}
inline U mul(U a,U b){return U(W(a)*b%p);}
using Factors=std::vector<std::pair<int,int>>;

inline std::vector<int> divisors(const Factors& fac){
    std::vector<int> out{1};
    for(auto [q,e]:fac){
        int a=1,size=int(out.size());
        for(int j=1;j<=e;j++){
            a*=q;
            for(int i=0;i<size;i++)out.push_back(a*out[i]);
        }
    }
    return out;
}

inline void compute(int l,int A,const W* weights,const U* high_f,const U* high_g,
                    U sf,U sg,W* mid,std::vector<W>& small,int cap) {
    // O(l) integer indices. Neither full factorizations nor zeta edge lists
    // need be retained. Degree -1 denotes a non-squarefree number.
    std::vector<int> least(l+1),primes,degree(l+1);
    std::vector<unsigned char> powerful(l+1);
    powerful[1]=1;
    for(int x=2;x<=l;++x) {
        if(!least[x]) {
            primes.push_back(x);
            for(int j=x;j<=l;j+=x)if(!least[j])least[j]=x;
        }
        int q=least[x],y=x/q;
        if(y%q)degree[x]=degree[y]<0?-1:degree[y]+1;
        else {
            degree[x]=-1;
            do{y/=q;}while(y%q==0);
            powerful[x]=powerful[y];
        }
    }
    auto factor=[&](int v) {
        Factors fac;
        while(v>1) {
            int q=least[v],e=0;
            do{v/=q;++e;}while(v%q==0);
            fac.emplace_back(q,e);
        }
        return fac;
    };
    auto f=[&](int i){return i<A?0:U(weights[i]);};
    auto g=[&](int i){return i<A?0:U(weights[i]>>32);};
    auto upper_f=[&](int d){return sub(high_f[l+1-d],sf);};
    auto upper_g=[&](int d){return sub(high_g[l+1-d],sg);};
    auto add_output=[&](int t,U val){if(t>=A)mid[t]=(mid[t]+val)%p;};
    small.resize(l+1);
    for(int s=1;s<=l;s++)if(powerful[s]) {
        int lim=l/s;
        auto factors=factor(s);
        std::vector<int> values,index(lim+1,-1);
        for(auto [q,e]:factors)for(int j=q;j<=lim;j+=q)index[j]=-2;
        int top=0;
        for(int r=1;r<=lim;r++) {
            if(index[r]==-2 || degree[r]<0)continue;
            if(degree[r]>cap) {
                int d=s*r;
                for(int i:divisors(factor(d))) {
                    int j=d/i;
                    small[d]=(small[d]+mul(f(i),g(j)))%p;
                    add_output(i,mul(g(j),upper_f(d)));
                    add_output(j,mul(f(i),upper_g(d)));
                }
                continue;
            }
            values.push_back(r);
            top=std::max(top,degree[r]);
        }
        const int stride=top+1,size=int(values.size())*stride;
        for(std::size_t j=0;j<values.size();++j)index[values[j]]=int(j)*stride;
        const int count=int(std::upper_bound(primes.begin(),primes.end(),lim)-primes.begin());
        // An eligible r has every divisor eligible. For each fixed prime,
        // the edges (r/q,r) on squarefree r are disjoint.
        auto edges=[&](bool reverse,const auto& visit) {
            for(int i=0;i<count;++i) {
                int q=primes[reverse?count-1-i:i];
                for(int r=q;r<=lim;r+=q)if(index[r]>=0)visit(index[r/q],index[r]);
            }
        };
        // Rank entries are consecutive 32-bit slots. Only five global
        // tables are needed, because TX and TY replace X,Y after each row.
        std::vector<U> Wf(size),Wg(size);
        for(int r:values) {
            int j=index[r]+degree[r];
            Wf[j]=upper_f(s*r);
            Wg[j]=upper_g(s*r);
        }
        edges(false,[&](int a,int b) {
            for(int i=0;i<stride;i++) {
                Wf[a+i]=sub(Wf[a+i],Wf[b+i]);
                Wg[a+i]=sub(Wg[a+i],Wg[b+i]);
            }
        });
        for(int d:divisors(factors)){
            int e=s/d;
            std::vector<U> X(size),Y(size),Z(size),tx(stride),ty(stride);
            for(int r:values) {
                int i=index[r]+degree[r];
                X[i]=f(d*r);Y[i]=g(e*r);
            }
            edges(false,[&](int a,int b) {
                for(int i=0;i<stride;i++) {
                    X[b+i]=add(X[b+i],X[a+i]);
                    Y[b+i]=add(Y[b+i],Y[a+i]);
                }
            });
            for(int r:values) {
                int t=index[r];
                std::fill(tx.begin(),tx.end(),0);
                std::fill(ty.begin(),ty.end(),0);
                for(int i=0;i<=top;i++)for(int j=0;j<=top-i;j++) {
                    Z[t+i+j]=add(Z[t+i+j],mul(X[t+i],Y[t+j]));
                    tx[i]=add(tx[i],mul(Wf[t+i+j],Y[t+j]));
                    ty[j]=add(ty[j],mul(Wg[t+i+j],X[t+i]));
                }
                std::copy(tx.begin(),tx.end(),X.begin()+t);
                std::copy(ty.begin(),ty.end(),Y.begin()+t);
            }
            edges(true,[&](int a,int b) {
                for(int i=0;i<stride;i++) {
                    Z[b+i]=sub(Z[b+i],Z[a+i]);
                    X[a+i]=add(X[a+i],X[b+i]);
                    Y[a+i]=add(Y[a+i],Y[b+i]);
                }
            });
            for(int r:values){
                int i=index[r]+degree[r];
                small[s*r]=(small[s*r]+Z[i])%p;
                add_output(d*r,X[i]);
                add_output(e*r,Y[i]);
            }
        }
    }
}
}
using namespace std;

namespace io { void emit(const uint32_t*,int,bool); }
namespace fast {
#ifdef __linux__
constexpr std::size_t buffer_alignment=2097152;
#else
constexpr std::size_t buffer_alignment=4096;
#endif
using u32 = uint32_t;
using u64 = uint64_t;
using V = __m256i;
constexpr u32 P = 998244353;
constexpr u64 PP = u64(P)*P;
constexpr u64 K = u64(2*P)<<32;
constexpr int B = 15360;
// Give each streaming array a separate page-aligned region. Page hints
// are optional and the algorithm never depends on kernel support.
template<class T> inline void huge(T &x) {
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    (void)madvise(static_cast<void*>(&x),sizeof(x),MADV_HUGEPAGE);
#else
    (void)x;
#endif
}
static_assert(8*PP<K && K<(1ULL<<63));

inline int isqrt64(u64 n) {
    u64 x=(u64)__builtin_sqrt((double)n);
    return int(x + ((x+1)*(x+1)<=n) - (x*x>n));
}
inline u64 pack(u32 a,u32 b) { return a|(u64(b)<<32); }
inline u64 diag(u64 x) { return u32(x)*(x>>32); }
inline u64 cross(u64 x,u64 y) { return u32(x)*(y>>32)+u32(y)*(x>>32); }
inline u64 fold(u64 x) { return min(x,x-K); }
inline u32 diff(u32 a,u32 b) { return min(a-b,a+P-b); }

// K is a multiple of P and 2^32. For 0 <= x < 2K,
// selecting the smaller unsigned high word implements x mod K.
inline V fold4(V x) {
    return _mm256_min_epu32(x,_mm256_sub_epi32(x,_mm256_set1_epi64x(K)));
}
inline V dot4(V a,V b) {
    return _mm256_add_epi64(_mm256_mul_epu32(a,b),
             _mm256_mul_epu32(_mm256_srli_epi64(a,32),_mm256_srli_epi64(b,32)));
}
struct alignas(16) Cell { u64 pref,tail; };
inline __m128i getcell(const Cell &c) {
    return _mm_load_si128(reinterpret_cast<const __m128i*>(&c));
}
inline V join(__m128i x,__m128i y) {
    return _mm256_inserti128_si256(_mm256_castsi128_si256(x),y,1);
}
// Small-tile quotient. For b>=2, 0<=inv-2^64/b<2, u=floor(n/a).
// floor(u/b)<=m implies 2*u*b<2*(m+1)*b^2<=2000002*10^12<2^64.
// Using the same destination twice in MULX leaves the high half.
inline u64 quotient(u64 u,u64 inv) {
    u64 hi;
    asm("mulx {%1, %0, %0|%0, %0, %1}" : "=r"(hi) : "rm"(inv),"d"(u));
    return hi;
}
template<bool Big, bool ReduceMid=true>
inline void row(int a,int l,int r,u64 u,int base,const u64* __restrict w,
                const u64* __restrict inv,u64* __restrict mid,Cell* __restrict z) {
    const u64 x=w[a];
    const V ax=_mm256_set1_epi64x(x);
    const V rev=_mm256_shuffle_epi32(ax,0xb1);
    V sum=_mm256_setzero_si256();
    auto idx=[&](int b)->u64 {
        if constexpr(Big) return base-a*b;
        else return quotient(u,inv[b]);
    };
    // Only in-range array addresses are dereferenced.
    const uintptr_t origin=uintptr_t(z)-uintptr_t(base)*sizeof(Cell);
    auto cell=[&](u64 i)->Cell& {
        if constexpr(Big) return z[i];
        return *reinterpret_cast<Cell*>(origin+i*sizeof(Cell));
    };
    int b=l;
    // For fixed a the indices are distinct since b <= floor(sqrt(u)).
    // Pair lanes 0,2 and 1,3 to transpose four 16-byte cells.
    auto batch = [&]<bool Finish>(int b) __attribute__((always_inline)) {
        const u64 i=idx(b),j=idx(b+1),k=idx(b+2),q=idx(b+3);
        const V even=join(getcell(cell(i)),getcell(cell(k)));
        const V odd=join(getcell(cell(j)),getcell(cell(q)));
        const V pr=_mm256_unpacklo_epi64(even,odd);
        const V old=_mm256_unpackhi_epi64(even,odd);
        const V y=_mm256_loadu_si256(reinterpret_cast<const V*>(w+b));
        const V before=_mm256_loadu_si256(reinterpret_cast<const V*>(mid+b));
        V v=_mm256_add_epi64(before,dot4(ax,pr));
        if constexpr (ReduceMid) v=fold4(v);
        _mm256_storeu_si256(reinterpret_cast<V*>(mid+b),v);
        const V t=fold4(_mm256_add_epi64(old,dot4(rev,y)));
        const V e2=_mm256_unpacklo_epi64(pr,t),o2=_mm256_unpackhi_epi64(pr,t);
        _mm_store_si128((__m128i *)&cell(i),_mm256_castsi256_si128(e2));
        _mm_store_si128((__m128i *)&cell(j),_mm256_castsi256_si128(o2));
        _mm_store_si128((__m128i *)&cell(k),_mm256_extracti128_si256(e2,1));
        _mm_store_si128((__m128i *)&cell(q),_mm256_extracti128_si256(o2,1));
        sum=_mm256_add_epi64(sum,dot4(y,pr));
        if constexpr(Finish) sum=fold4(sum);
    };
    // Each lane adds 4 products in 8 pairs. 4*P^2<K, hence sum<2K before fold.
    // Two groups of four. The next group's independent lookups start
    // while the current group is still doing its multiply/adds.
    // Carry the next four indices across the loop branch. Each valid
    // quotient is <= 10^6, hence 16*q fits in a zero-extended dword.
    if constexpr(!Big) if (b+7<=r) {
        const int end=b+((r-b+1)&~7);
        const u64 *ip=inv+b,*wp=w+b,*stop=inv+end;
        u64 *mp=mid+b;
        const V nk=_mm256_set1_epi64x(-static_cast<long long>(K));
        // ax and rev also act as each other's shifted copy for vpmuludq.
        asm volatile(R"(
        .macro four%= off,a,b,c,d,e,f,g,h
            vmovdqu \off(%[wp]),%%ymm0
            vmovdqa (%[base],%%r\a),%%xmm1
            vmovdqa (%[base],%%r\b),%%xmm2
            vpsrlq $32,%%ymm0,%%ymm3
            vinserti128 $1,(%[base],%%r\c),%%ymm1,%%ymm1
            vinserti128 $1,(%[base],%%r\d),%%ymm2,%%ymm2
            mulx \off+32(%[ip]),%%r\e,%%r\e
            mulx \off+40(%[ip]),%%r\f,%%r\f
            vpmuludq %[rev],%%ymm0,%%ymm4
            vpmuludq %[ax],%%ymm3,%%ymm5
            vpunpcklqdq %%ymm2,%%ymm1,%%ymm6
            vpunpckhqdq %%ymm2,%%ymm1,%%ymm7
            mulx \off+48(%[ip]),%%r\g,%%r\g
            mulx \off+56(%[ip]),%%r\h,%%r\h
            vpaddq %%ymm5,%%ymm4,%%ymm4
            vpsrlq $32,%%ymm6,%%ymm1
            vpmuludq %[ax],%%ymm6,%%ymm2
            vpaddq %%ymm7,%%ymm4,%%ymm4
            vpmuludq %[rev],%%ymm1,%%ymm5
            vpmuludq %%ymm6,%%ymm0,%%ymm0
            vpaddd %[nk],%%ymm4,%%ymm7
            shll $4,%%r\e\()d
            shll $4,%%r\f\()d
            vpmuludq %%ymm1,%%ymm3,%%ymm3
            vpminud %%ymm7,%%ymm4,%%ymm4
            vpaddq \off(%[mp]),%%ymm2,%%ymm2
            vpunpcklqdq %%ymm4,%%ymm6,%%ymm1
            vpunpckhqdq %%ymm4,%%ymm6,%%ymm6
            shll $4,%%r\g\()d
            shll $4,%%r\h\()d
            vpaddq %%ymm5,%%ymm2,%%ymm2
            vpaddq %%ymm3,%%ymm0,%%ymm0
            vmovdqa %%xmm1,(%[base],%%r\a)
            vmovdqa %%xmm6,(%[base],%%r\b)
            .if %c[reduce]
              vpaddd %[nk],%%ymm2,%%ymm5
              vpminud %%ymm5,%%ymm2,%%ymm2
            .endif
            vextracti128 $1,%%ymm1,(%[base],%%r\c)
            vextracti128 $1,%%ymm6,(%[base],%%r\d)
            vpaddq %%ymm0,%[sum],%[sum]
            vmovdqu %%ymm2,\off(%[mp])
        .endm
        mulx 0(%[ip]),%%r8,%%r8
        mulx 8(%[ip]),%%r9,%%r9
        mulx 16(%[ip]),%%r10,%%r10
        mulx 24(%[ip]),%%r11,%%r11
        shll $4,%%r8d
        shll $4,%%r9d
        shll $4,%%r10d
        shll $4,%%r11d
        .p2align 6
        1:
        four%= 0,8,9,10,11,12,13,14,15
        four%= 32,12,13,14,15,8,9,10,11
        subq $-64,%[ip]
        subq $-64,%[wp]
        subq $-64,%[mp]
        vpaddd %[nk],%[sum],%%ymm0
        vpminud %%ymm0,%[sum],%[sum]
        cmpq %[stop],%[ip]
        jne 1b
        .purgem four%=
        )" : [ip] "+&r"(ip), [wp] "+&r"(wp), [mp] "+&r"(mp), [sum] "+&x"(sum)
          : [base] "r"(origin), [stop] "r"(stop), "d"(u),
            [ax] "x"(ax), [rev] "x"(rev), [nk] "x"(nk), [reduce] "i"(int(ReduceMid))
          : "r8","r9","r10","r11","r12","r13","r14","r15",
            "ymm0","ymm1","ymm2","ymm3","ymm4","ymm5","ymm6","ymm7","cc","memory");
        b=end;
    }
    // Fold at the end of each remaining SIMD group.
    if constexpr(Big) for (;b+7<=r;b+=8) {
        batch.template operator()<false>(b);
        batch.template operator()<true>(b+4);
    }
    if (b+3<=r) { batch.template operator()<true>(b);b+=4; }
    alignas(32) u64 acc[4];
    _mm256_store_si256(reinterpret_cast<V*>(acc),sum);
    u64 s=fold(fold(acc[0]+acc[1])+fold(acc[2]+acc[3]));
    auto scalar=[&](int b) __attribute__((always_inline)) {
        auto &c=cell(idx(b));
        const auto p=std::rotl(c.pref,32);
        s=fold(s+cross(w[b],p));
        mid[b]=fold(mid[b]+cross(x,p));
        c.tail=fold(c.tail+cross(x,w[b]));
    };
    for(;b<=r;b++) scalar(b);
    mid[a]=fold(fold(mid[a])+s);
}

// In one iteration process all three pairs (a,2b), (a,2b+1), (2a,b).
// The first and third have the same product. Both use a single cell.
template<bool Big,bool Reduce>
inline void triple_row(int a,int l,int r,u64 u,int base,const u64* __restrict w,
                       const u64* __restrict inv,u64* __restrict mid,Cell* __restrict z) {
    V ax=_mm256_set1_epi64x(w[a]),ay=_mm256_set1_epi64x(w[2*a]);
    V revx=_mm256_shuffle_epi32(ax,0xb1),revy=_mm256_shuffle_epi32(ay,0xb1);
    V s=_mm256_setzero_si256(),t=_mm256_setzero_si256();
    const uintptr_t off=reinterpret_cast<uintptr_t>(z)-uintptr_t(base)*sizeof(Cell);
    auto cell=[&](int b)->Cell& {
        if constexpr(Big) return z[base-a*b];
        else return *reinterpret_cast<Cell*>(off+quotient(u,inv[b])*sizeof(Cell));
    };
    auto batch=[&]<bool Finish>(int b) __attribute__((always_inline)) {
        V bw=_mm256_loadu_si256((const V*)(w+b));
        V extra=_mm256_permute4x64_epi64(dot4(revy,bw),0xd8);
        auto primary=[&](int c,V more) __attribute__((always_inline)) {
            Cell &i=cell(c),&j=cell(c+1),&k=cell(c+2),&q=cell(c+3);
            V even=join(getcell(i),getcell(k));
            V odd=join(getcell(j),getcell(q));
            V pr=_mm256_unpacklo_epi64(even,odd);
            V old=_mm256_unpackhi_epi64(even,odd);
            V y=_mm256_loadu_si256((const V*)(w+c));
            asm("" : "+x"(s));
            V before=_mm256_loadu_si256((const V*)(mid+c));
            V hit=_mm256_add_epi64(before,dot4(ax,pr));
            if constexpr(Reduce)hit=fold4(hit);
            V tail=fold4(_mm256_add_epi64(_mm256_add_epi64(old,more),dot4(revx,y)));
            s=_mm256_add_epi64(s,dot4(y,pr));
            _mm256_storeu_si256((V*)(mid+c),hit);
            i.tail=_mm256_extract_epi64(tail,0);
            j.tail=_mm256_extract_epi64(tail,1);
            k.tail=_mm256_extract_epi64(tail,2);
            q.tail=_mm256_extract_epi64(tail,3);
            return pr;
        };
        V x0=primary(2*b,_mm256_unpacklo_epi64(extra,_mm256_setzero_si256()));
        V x1=primary(2*b+4,_mm256_unpackhi_epi64(extra,_mm256_setzero_si256()));
        V pr=_mm256_permute4x64_epi64(_mm256_unpacklo_epi64(x0,x1),0xd8);
        V hits=fold4(_mm256_add_epi64(_mm256_loadu_si256((const V*)(mid+b)),dot4(ay,pr)));
        _mm256_storeu_si256((V*)(mid+b),hits);
        t=_mm256_add_epi64(t,dot4(bw,pr));
        if constexpr(Finish){s=fold4(s);t=fold4(t);}
    };
    int b=l;
    for(;b+7<=r;b+=8) {
        batch.template operator()<false>(b);
        batch.template operator()<true>(b+4);
    }
    if(b+3<=r) { batch.template operator()<true>(b);b+=4; }
    auto reduce=[](V sum) {
        return fold(fold(u64(_mm256_extract_epi64(sum,0))+u64(_mm256_extract_epi64(sum,1)))+
                    fold(u64(_mm256_extract_epi64(sum,2))+u64(_mm256_extract_epi64(sum,3))));
    };
    mid[a]=fold(fold(mid[a])+reduce(s));
    mid[2*a]=fold(fold(mid[2*a])+reduce(t));
    if(b<=r) {
        row<Big>(a,2*b,2*r+1,u,base,w,inv,mid,z);
        row<Big>(2*a,b,r,u/2,base,w,inv,mid,z);
    }
}

// Four consecutive coordinates in row a also provide two samples of
// row 2a and one of row 4a. Internal products are folded before their sum
// reaches 2*K, including the three terms at an index divisible by four.
template<bool Big,bool Reduce>
inline void quad_row(int a,int l,int r,u64 u,int base,const u64* __restrict w,
                       const u64* __restrict inv,u64* __restrict mid,Cell* __restrict z) {
    V ax=_mm256_set1_epi64x(w[a]),ay=_mm256_set1_epi64x(w[2*a]);
    V revx=_mm256_shuffle_epi32(ax,0xb1),revy=_mm256_shuffle_epi32(ay,0xb1);
    V s=_mm256_setzero_si256(),t=_mm256_setzero_si256();
    V az=_mm256_set1_epi64x(w[4*a]),revz=_mm256_shuffle_epi32(az,0xb1);
    V qsum=_mm256_setzero_si256();
    const uintptr_t off=reinterpret_cast<uintptr_t>(z)-uintptr_t(base)*sizeof(Cell);
    auto cell=[&](int b)->Cell& {
        if constexpr(Big) return z[base-a*b];
        else return *reinterpret_cast<Cell*>(off+quotient(u,inv[b])*sizeof(Cell));
    };
    auto twice=[&](int b,V add) __attribute__((always_inline)) {
        V bw=_mm256_loadu_si256((const V*)(w+b));
        V extra=_mm256_permute4x64_epi64(_mm256_add_epi64(dot4(revy,bw),add),0xd8);
        auto primary=[&](int c,V more) __attribute__((always_inline)) {
            Cell &i=cell(c),&j=cell(c+1),&k=cell(c+2),&q=cell(c+3);
            V even=join(getcell(i),getcell(k));
            V odd=join(getcell(j),getcell(q));
            V pr=_mm256_unpacklo_epi64(even,odd);
            V old=_mm256_unpackhi_epi64(even,odd);
            V y=_mm256_loadu_si256((const V*)(w+c));
            asm("" : "+x"(s));
            V before=_mm256_loadu_si256((const V*)(mid+c));
            V hit=_mm256_add_epi64(before,dot4(ax,pr));
            if constexpr(Reduce)hit=fold4(hit);
            V tail=fold4(_mm256_add_epi64(_mm256_add_epi64(old,more),dot4(revx,y)));
            s=_mm256_add_epi64(s,dot4(y,pr));
            _mm256_storeu_si256((V*)(mid+c),hit);
            i.tail=_mm256_extract_epi64(tail,0);
            j.tail=_mm256_extract_epi64(tail,1);
            k.tail=_mm256_extract_epi64(tail,2);
            q.tail=_mm256_extract_epi64(tail,3);
            return pr;
        };
        V x0=primary(2*b,_mm256_unpacklo_epi64(extra,_mm256_setzero_si256()));
        V x1=primary(2*b+4,_mm256_unpackhi_epi64(extra,_mm256_setzero_si256()));
        V pr=_mm256_permute4x64_epi64(_mm256_unpacklo_epi64(x0,x1),0xd8);
        V hits=fold4(_mm256_add_epi64(_mm256_loadu_si256((const V*)(mid+b)),dot4(ay,pr)));
        _mm256_storeu_si256((V*)(mid+b),hits);
        t=_mm256_add_epi64(t,dot4(bw,pr));
        return pr;
    };
    for(int b=l;b<=r;b+=4) {
        V data=_mm256_loadu_si256((const V*)(w+b));
        V more=_mm256_permute4x64_epi64(dot4(revz,data),0xd8);
        V p0=twice(2*b,_mm256_unpacklo_epi64(more,_mm256_setzero_si256()));
        V p1=twice(2*b+4,_mm256_unpackhi_epi64(more,_mm256_setzero_si256()));
        V pr=_mm256_permute4x64_epi64(_mm256_unpacklo_epi64(p0,p1),0xd8);
        V hits=fold4(_mm256_add_epi64(_mm256_loadu_si256((const V*)(mid+b)),dot4(az,pr)));
        _mm256_storeu_si256((V*)(mid+b),hits);
        qsum=fold4(_mm256_add_epi64(qsum,dot4(data,pr)));
        s=fold4(s);t=fold4(t);
    }
    auto reduce=[](V sum) {
        return fold(fold(u64(_mm256_extract_epi64(sum,0))+u64(_mm256_extract_epi64(sum,1)))+
                    fold(u64(_mm256_extract_epi64(sum,2))+u64(_mm256_extract_epi64(sum,3))));
    };
    mid[a]=fold(fold(mid[a])+reduce(s));
    mid[2*a]=fold(fold(mid[2*a])+reduce(t));
    mid[4*a]=fold(fold(mid[4*a])+reduce(qsum));
}
#ifdef HYBRID_PROFILE
struct Profile {
    int threshold=0,top=0,ntt=0;
    u64 width=0,outer=0,inside=0,bulk=0,jumps=0,corrections=0,matched=0;
    int plan=0;
    folded_band::Counts bands;
};
inline Profile prof;
#define HC_PROFILE(...) do{__VA_ARGS__;}while(0)
#else
#define HC_PROFILE(...) do{}while(0)
#endif

enum class Path { automatic, geometry, sieve, folded };
struct Options {
    int threshold=0;    // zero selects the O(log n * log log n) cutoff
    int half_length=0;  // optional power-of-two D for the middle polynomial
    int scan=43;        // width multiplier for dense clipped ranges
    Path path=Path::automatic;
    int scale=0;
    boundary::Selection selection=boundary::Selection::adaptive;
};

inline void patch(int a,int b,int c,bool plus,const u64* w,u64* mid) {
    HC_PROFILE(++prof.corrections);
    auto put=[&](int t,u64 z){ mid[t]=fold(mid[t]+(plus?z:K-z)); };
    put(a,b==c?diag(w[b]):cross(w[b],w[c]));
    if(a!=b) put(b,cross(w[a],w[c]));
    if(b!=c) put(c,a==b?diag(w[a]):cross(w[a],w[b]));
}

// A narrow dense block.  Each pair can disagree at no more than one c.
// Compress the exceptional positions first. This separates the vector check
// from the three irregular output updates.
inline void bulk8(int a,int l,int r,int u,int cap,const log_grid::Grid& grid,
                  u32* queue,const u64* w,u64* mid) {
    alignas(64) static V perm[256];
    static const bool initialized=[](){
        for(unsigned s=0;s<256;s++) {
            int ids[8]={},len=0;
            for(int k=0;k<8;k++) if(s>>k&1)ids[len++]=k;
            memcpy(perm+s,ids,32);
        }
        return true;
    }();
    (void)initialized;
    const V base=_mm256_set1_epi32(cap), value=_mm256_set1_epi32(u);
    V bs=_mm256_setr_epi32(l,l+1,l+2,l+3,l+4,l+5,l+6,l+7);
    int b=l,words=0;
    for(;b+7<=r;b+=8) {
        V tags=_mm256_loadu_si256((const V*)&grid.tag[b]);
        V q=_mm256_sub_epi32(base,tags);
        // packed has one extra word. An odd index uses an unaligned gather.
        V y=_mm256_and_si256(_mm256_i32gather_epi32(grid.packed.data(),q,2),
                            _mm256_set1_epi32(65535));
        V d=_mm256_sub_epi32(value,_mm256_mullo_epi32(y,bs));
        V exceptional=_mm256_cmpeq_epi32(bs,_mm256_min_epu32(d,bs));
        unsigned mask=_mm256_movemask_ps(_mm256_castsi256_ps(exceptional));
        V bc=_mm256_add_epi32(_mm256_slli_epi32(bs,16),y);
        V pos=_mm256_sub_epi32(bc,_mm256_cmpgt_epi32(d,_mm256_set1_epi32(-1)));
        V code=_mm256_or_si256(pos,_mm256_and_si256(d,_mm256_set1_epi32(INT_MIN)));
        _mm256_storeu_si256((V*)(queue+words),_mm256_permutevar8x32_epi32(code,perm[mask]));
        words+=__builtin_popcount(mask);
        bs=_mm256_add_epi32(bs,_mm256_set1_epi32(8));
    }
    for(;b<=r;b++) {
        int y=grid.inv[cap-grid.tag[b]],d=u-y*b;
        if(u32(d)>=u32(b)) {
            u32 neg=d<0;
            queue[words++]=(neg<<31)+(u32(b)<<16)+y+1-neg;
        }
    }
    int begin=0;
    if(words && ((queue[0]>>16)&32767)==u32(a)) {
        patch(a,a,queue[0]&65535,!(queue[0]>>31),w,mid);
        ++begin;
    }
    if(words>begin && ((queue[words-1]>>16)&32767)==(queue[words-1]&65535)) {
        int c=queue[words-1]&65535;
        patch(a,c,c,!(queue[words-1]>>31),w,mid);
        --words;
    }
    HC_PROFILE(prof.corrections+=words-begin);
    u64 sum=0,wa=w[a];
    for(int j=begin;j<words;j++) {
        u32 code=queue[j];
        int i=(code>>16)&32767,c=code&65535;
        u64 mask=-u64(code>>31);
        auto signed_value=[&](u64 x){return (x^mask)+(mask&(K+1));};
        u64 wb=w[i],wc=w[c];
        sum=fold(sum+signed_value(cross(wb,wc)));
        mid[i]=fold(mid[i]+signed_value(cross(wa,wc)));
        mid[c]=fold(mid[c]+signed_value(cross(wa,wb)));
    }
    mid[a]=fold(mid[a]+sum);
}

inline void core(u64 n,int m,int A,int h,const Options& opt,const u64* w,u64* mid) {
    int bits=int(bit_width(n)),ell=max(1,int(bit_width(unsigned(bits-1))));
    const int multiplier=isqrt64(ell-1)+1;
    const int step=8*isqrt64(bits);
    const int target=opt.scale?opt.scale:max(16,(m*multiplier+step-1)/step);
    const bool wide=__uint128_t(n)>(__uint128_t(A)*A*A<<12);
    if(opt.path==Path::folded || (opt.path==Path::automatic && wide)) {
        int S=int(bit_ceil(unsigned(target)));
        int T=int(min<u64>(m,n/(u64(A)*A)));
        folded_band::Counts stats;
        folded_band::solve(n,m,A,T,S,w,mid,opt.selection,stats);
        HC_PROFILE(prof.plan=3;prof.bands=stats;prof.top=T);
        return;
    }
    int chosen=opt.half_length;
    if(!chosen) {
        const u64 span=log_grid::low_log(n)+8192-3*log_grid::low_log(A);
        chosen=64;
        while(__uint128_t(2*chosen-1)*log_grid::Q < __uint128_t(2)*target*span)
            chosen*=2;
    }
    log_grid::Grid grid(n,m,A,chosen);
    const int T=grid.T,D=grid.D,C=D-1;
    HC_PROFILE(prof.top=T;prof.ntt=D*2;prof.width=grid.width);
    vector<u32> f(2*D),g(2*D);
    for(int i=A;i<=T;i++) {
        int j=grid.tag[i];
        f[j]=(f[j]+u32(w[i]))%P;
        g[j]=(g[j]+u32(w[i]>>32))%P;
    }
    folded_band::ordinary(f,g);
    u64 acc=0;
    for(int i=0;i<D;i++){acc+=f[i];f[i]=acc%P;}
    for(int i=A;i<=T;i++) mid[i]=f[C-grid.tag[i]];
    // On the automatic path, scanning is permitted only within the
    // same cost bound as the sieve. Otherwise use the segmented repair.
    bool narrow=grid.width<u64(A)*A && n/(u64(A)*A)<=u64(m);
    bool budget=u64(h+1)*(h+1)<=6*grid.width*ell;
    if(opt.path==Path::sieve || (opt.path==Path::automatic && !(narrow && budget))) {
        boundary::Counts stats;
        folded_band::centered_repair(n,m,grid,w,mid,opt.selection,stats);
        HC_PROFILE(prof.plan=2;prof.bands.repairs=stats);
        return;
    }
    HC_PROFILE(prof.plan=1);
    const int root=max(1,isqrt64(n/grid.width));
    const int min_span=opt.path==Path::automatic?max(bits,opt.scan):opt.scan;
    vector<u32> queue(T-A+9);
    for(int a=A;a<=T;++a) {
        int cap=C-grid.tag[a];
        u64 u=n/a;
        int end=min(T,max(isqrt64(u),grid.inv[cap/2]));
        if(end<a)break;
        if(cap<grid.tag[end])throw logic_error("central support bound");
        HC_PROFILE(prof.inside+=end-a+1);
        auto point=[&](int b) {
            int x=int(min<u64>(T,u/b)),y=grid.inv[cap-grid.tag[b]];
            for(int c=max(b,min(x,y)+1);c<=max(x,y);++c)
                patch(a,b,c,x>y,w,mid);
        };
        auto jump=[&](int b){HC_PROFILE(++prof.jumps);point(b);};
        auto dense=[&](int l,int h) {
            HC_PROFILE(prof.bulk+=h-l+1);
            if(!grid.packed.empty()) bulk8(a,l,h,int(u),cap,grid,queue.data(),w,mid);
            else for(int b=l;b<=h;b++)point(b);
        };
        strip::candidates(u,grid.width/a+1,a,end,root,min_span,jump,dense);
    }
}
// Large-quotient prefixes have no users after the last large tile.
// Reuse the same storage for the reciprocals, starting the new member's
// lifetime explicitly. No access to the previous member survives the switch.
struct Large { u32 f[1000001],g[1000001]; };
struct Recip { u64 a[1000005]; };
union alignas(64) Workspace { Large hi; Recip inv; };
alignas(buffer_alignment) static Workspace scratch;
union alignas(64) Shared { Large lo; Recip mid; };
alignas(buffer_alignment) static Shared shared;

inline const u64 *make_inv(int m) {
    auto *v=(::new (&scratch.inv) Recip)->a;
    int b=2;
    for (;b<=m && b<4096;b++) v[b]=UINT64_MAX/u64(b)+1;
    // For b >= 4096, 2^64/b <= 2^52. Round to binary64, then add
    // 2^52 to round to integer spacing. The two errors total <= 3/4.
    // Thus the stored integer exceeds the exact reciprocal by < 2.
    // 2*u*b <= 2*1000001*10^12 < 2^64 on small tiles, so mulhi is exact.
    const __m256d shift=_mm256_set1_pd(0x1p52);
    const V bias=_mm256_set1_epi64x(1LL-0x4330000000000000LL);
    __m256d den=_mm256_setr_pd(4096,4097,4098,4099);
    for(;b+3<=m;b+=4) {
        __m256d r=_mm256_div_pd(_mm256_set1_pd(0x1p64),den);
        V q=_mm256_add_epi64(_mm256_castpd_si256(_mm256_add_pd(r,shift)),bias);
        _mm256_store_si256((V*)(v+b),q);
        den=_mm256_add_pd(den,_mm256_set1_pd(4.0));
    }
    for(;b<=m;b++) v[b]=UINT64_MAX/u64(b)+1;
    // The last group speculatively multiplies four extra denominators.
    // Their products are discarded before any effective address is formed.
    fill_n(v+m+1,4,0);
    return v;
}

void solve(u64 n,u32* __restrict ans, Options opt={}) {
    const auto *f=shared.lo.f,*g=shared.lo.g;
    int m=isqrt64(n),d=m+int(n/(m+1));
    // For each sorted triple with a <= b <= floor(n/(ab)), scan
    // (a,b) once. The row sum, mid[b], and cell tail account for its
    // three possible output positions. Handle ties separately below.
    int h=0;
    while (u64(h+1)*(h+1)*(h+1)<=n) ++h;
    const int cube=h,L0=int(bit_width(n));
    const int ell=max(1,int(bit_width(unsigned(L0-1))));
    const int dynamic_tile=max(1024,1280*isqrt64(L0)*ell/3);
    assert(dynamic_tile<=B);
    int A=opt.threshold?opt.threshold:35*L0*ell;
    HC_PROFILE(prof={};prof.threshold=A);
    if(A<h)h=A-1;else A=0;
    int last[10001],start[10001];
    u64 num[10001];
    alignas(64) static u64 low[10001],endDiag[10001];
    u32 sf=f[m],sg=g[m];
    alignas(buffer_alignment) static u64 w[1000001];
    if (m>250000) huge(w);
    const u64* inv=nullptr;

    alignas(64) static Cell z[B];
    auto pref=[&](int i) { return pack(f[i],g[i]); };
    for (int i=1;i<=m;i++) {
        w[i]=pack(diff(f[i],f[i-1]),diff(g[i],g[i-1]));
    }
    for (int a=1;a<=h;++a) {
        num[a]=n/a;
        last[a]=isqrt64(num[a]);
        start[a]=a;
        low[a]=pref(a);
        endDiag[a]=diag(pref(last[a]));
    }
    // Only these O(cbrt(n)) scattered prefixes are needed out of order.
    // The other prefixes are recovered from sf,sg and the differences.
    auto *mid=(::new (&shared.mid) Recip)->a;
    fill_n(mid,m+1,0);
    vector<u64> small;
    if(A) {
        core(n,m,A,cube,opt,w,mid);
        int large=d-m;
        if(u64(A)*A<=u64(large)) {
            outer_rank::compute(large,A,w,scratch.hi.f,scratch.hi.g,
                                sf,sg,mid,small,12*ell);
        }
    }
    u64 little=0;
    // In descending quotient order, valid b for each a form successive
    // intervals. start[a] is the first pair not handled in an earlier tile.
    u64 run=0;
    int upto=0;
    for(int R=d;R>0;) {
        bool big=R>m;
        if(R==m) inv=make_inv(m);
        // The width grows with n to amortize tile setup.
        const int width=dynamic_tile;
        int L=max(big?m+1:1,R-width+1);
        if(big) {
            const u32 *fp=scratch.hi.f+(L-m),*gp=scratch.hi.g+(L-m);
            int t0=L;
            for(;t0+7<=R;t0+=8) {
                const V F=_mm256_loadu_si256((const V*)(fp+(t0-L))),G=_mm256_loadu_si256((const V*)(gp+(t0-L)));
                const V a=_mm256_unpacklo_epi32(G,F),b=_mm256_unpackhi_epi32(G,F),zero=_mm256_setzero_si256();
                V* p=(V*)(z+t0-L);
                const V x=_mm256_permute2x128_si256(a,b,0x20),y=_mm256_permute2x128_si256(a,b,0x31);
                _mm256_store_si256(p,_mm256_unpacklo_epi64(_mm256_permute4x64_epi64(x,0xd8),zero));
                _mm256_store_si256(p+1,_mm256_unpackhi_epi64(_mm256_permute4x64_epi64(x,0xd8),zero));
                _mm256_store_si256(p+2,_mm256_unpacklo_epi64(_mm256_permute4x64_epi64(y,0xd8),zero));
                _mm256_store_si256(p+3,_mm256_unpackhi_epi64(_mm256_permute4x64_epi64(y,0xd8),zero));
            }
            for(;t0<=R;t0++) z[t0-L]={pack(gp[t0-L],fp[t0-L]),0};
        } else {
            for(int t=R;t>=L;--t) {
                z[t-L]={pack(sg,sf),0};
                sf=diff(sf,u32(w[t]));
                sg=diff(sg,u32(w[t]>>32));
            }
        }
        const u64 high=big?u64(d+1-L):n/L;
        const int topA=min({h,R,isqrt64(high)});
        // b<=q<=R forces a*R>n/(R+1).
        const int firstA=big?1:min<u64>(topA+1,n/(u64(R)*(R+1))+1);
        // A moved row is even and is folded immediately. Row indices
        // 1 mod 4 are never moved. For each fixed b they interrupt every
        // run of four off-diagonal hits, even when a partner is advanced.
        auto run_rows=[&]<bool Big>() {
            int base=Big?d+1-L:L;
            auto diagonal=[&](int a) {
                int j=Big?d+1-a*a:int(num[a]/a);
                auto &v=z[j-L];
                mid[a]=fold(fold(mid[a])+cross(w[a],std::rotl(v.pref,32))+PP-endDiag[a]+diag(low[a-1]));
                v.tail=fold(v.tail+diag(w[a]));
            };
            auto one=[&](int i,int b,int e,bool moved=false) {
                if(e<b)return;
                if(moved || i%4==1) row<Big,true>(i,b,e,num[i],base,w,inv,mid,z);
                else row<Big,false>(i,b,e,num[i],base,w,inv,mid,z);
            };
            for(int a=firstA;a<=topA;++a) {
                int b=start[a],e=last[a];
                if(b>e)continue;
                const u64 bound=(!Big && a>1)?quotient(high,inv[a]):high/a;
                int end=int(min<u64>(e,bound));
                if(end<b)continue;
                HC_PROFILE(prof.outer+=end+1-b);
                start[a]=end+1;
                if(b==a){diagonal(a);++b;}
                // A tile that contains (a,2i) also contains its legal partner
                // (2a,i). Consume the partner's prefix now; its suffix remains
                // eligible to pair with row 4a when row 2a is reached.
                int z0=max({4,2*a+1,(b+1)/2}), z1=(end-1)/2;
                // All scaled partners lie in this same product tile.
                int left4=max(4*a+1,(b+3)/4), right4=(end-3)/4;
                if(4*a<=topA && right4-left4+1>=8) {
                    right4-=((right4-left4+1)&3);
                    int p=start[2*a],q=start[4*a];
                    assert(p<=z0 && q<=left4 && 2*right4+1<=last[2*a] && right4<=last[4*a]);
                    HC_PROFILE(prof.outer+=2*right4+2-p+right4+1-q;prof.matched+=3*(right4-left4+1));
                    if(p==2*a){diagonal(p);++p;}
                    if(q==4*a){diagonal(q);++q;}
                    one(4*a,q,left4-1,true);
                    if(2*left4-z0>=8) {
                        HC_PROFILE(prof.matched+=((2*left4-z0)&~3));
                        one(a,b,2*z0-1);
                        one(2*a,p,z0-1,true);
                        if(a%4==1)triple_row<Big,true>(a,z0,2*left4-1,num[a],base,w,inv,mid,z);
                        else triple_row<Big,false>(a,z0,2*left4-1,num[a],base,w,inv,mid,z);
                    } else {
                        one(a,b,4*left4-1);
                        one(2*a,p,2*left4-1,true);
                    }
                    if(a%4==1)quad_row<Big,true>(a,left4,right4,num[a],base,w,inv,mid,z);
                    else quad_row<Big,false>(a,left4,right4,num[a],base,w,inv,mid,z);
                    one(a,4*right4+4,end);
                    start[2*a]=2*right4+2;
                    start[4*a]=right4+1;
                    continue;
                }
                if(2*a<=topA && z1-z0+1>=8) {
                    int p=start[2*a];
                    assert(p<=z0 && z1<=last[2*a]);
                    HC_PROFILE(prof.outer+=z1+1-p;prof.matched+=((z1-z0+1)&~3));
                    if(p==2*a){diagonal(p);++p;}
                    one(a,b,2*z0-1);
                    one(2*a,p,z0-1,true);
                    if(a%4==1)triple_row<Big,true>(a,z0,z1,num[a],base,w,inv,mid,z);
                    else triple_row<Big,false>(a,z0,z1,num[a],base,w,inv,mid,z);
                    one(a,2*z1+2,end);
                    start[2*a]=z1+1;
                } else one(a,b,end);
            }
        };
        if(big)run_rows.template operator()<true>();
        else run_rows.template operator()<false>();
        for(int t=R;t>=L;--t) {
            run=fold(run+z[t-L].tail);
            if(big) {
                if(!small.empty())little=fold(little+small[d+1-t]);
                ans[R+1-t]=u32((run+little)%P);
            } else {
                // For t>h, last[a]>=t iff a<=floor(n/t^2).
                while(upto<h && last[upto+1]>=t) ++upto;
                int p=t<=h?t-1:upto;
                u64 prev=t==L?pack(sf,sg):std::rotl(z[t-L-1].pref,32);
                run=fold(run+3*PP-cross(w[t],low[p])-(t<=h?diag(w[t]):0));
                ans[R+1-t]=u32((fold(run+fold(mid[t]))+2*PP-cross(low[p],prev))%P);
            }
        }
        io::emit(ans,R-L+2,L==1);
        R=L-1;
    }
}
} // namespace fast


#ifndef ASTRA_NO_MAIN
namespace io {
constexpr int S=1<<17;
alignas(64) unsigned char local[S+16];
unsigned char* buf=local;
int dropped=0;
int pos=0,len=0;
// For regular files, avoid copying the input through the stdio buffer.
// Pipes and unavailable mappings take the normal bounded refill path.
void start() {
#ifdef __linux__
    struct stat st{};
    if(fstat(0,&st) || !S_ISREG(st.st_mode) || st.st_size<65536 || st.st_size>(1LL<<30) || lseek(0,0,SEEK_CUR)!=0) return;
    void *p=mmap(nullptr,st.st_size,PROT_READ,MAP_PRIVATE,0,0);
    if(p==MAP_FAILED) return;
    buf=static_cast<unsigned char*>(p);len=int(st.st_size);
    madvise(buf,len,MADV_SEQUENTIAL);
#endif
}
inline void discard() {
#ifdef __linux__
    if(buf==local) return;
    int to=pos & ~((1<<20)-1);
    if(to>dropped) {
        madvise(buf+dropped,to-dropped,MADV_DONTNEED);
        dropped=to;
    }
#endif
}
inline void refill() {
    if(buf!=local) return;
    int rem=len-pos;
    memmove(buf,buf+pos,rem);
    len=rem+int(fread(buf+rem,1,S-rem,stdin));
    memset(buf+len,0,16);
    pos=0;
}
inline uint64_t read() {
    while(true) {
        if(pos+16>len) { refill(); if(pos>=len) throw runtime_error("unexpected end of input"); }
        if(buf[pos]>' ') break;
        ++pos;
    }
    if(buf[pos]<'0' || buf[pos]>'9') throw runtime_error("expected a decimal integer");
    uint64_t x=0;
    while(pos<len && buf[pos]>='0' && buf[pos]<='9') x=x*10+buf[pos++]-'0';
    return x;
}
// Three 7..9-digit fields give 27 distinct patterns of whitespace.
// Each mask maps to a unique slot. Compare the full mask before using it.
constexpr unsigned index3(unsigned m) { return (m*0x81da3ea7u)>>26; }
struct alignas(64) Shuf { unsigned char lo[32],hi[32]; };
alignas(64) static unsigned match3[64];
static Shuf shuf[64];
void init3() {
    // Reject a zero mask before __builtin_clz, including unused slots.
    match3[0]=0xffffffffu;
    for(int a=7;a<=9;a++)for(int b=7;b<=9;b++)for(int c=7;c<=9;c++) {
        const int sep[]={a,a+b+1,a+b+c+2};
        unsigned m=(1u<<sep[0])|(1u<<sep[1])|(1u<<sep[2]);
        int k=index3(m);
        match3[k]=m;
        Shuf &sh=shuf[k];
        memset(&sh,0x80,sizeof(sh));
        auto put=[&](int out,int in) {
            ((out^in)&16 ? sh.hi : sh.lo)[out]=in&15;
        };
        for (int t=0;t<3;++t) {
            int l=t?sep[t-1]+1:0, r=sep[t];
            for(int d=0;d<min(8,r-l);++d) put(8*t+7-d,r-1-d);
            if(r-l==9) put(25+2*t,l);
        }
    }
}

#if defined(__AVX512VBMI__) && defined(__AVX512BW__) && defined(__AVX512VL__)
// Every length pattern for six fields of 7..9 decimal digits has a
// distinct index. Validate all 729 patterns at startup. Other lengths
// still go through the 3-field or scalar parser.
constexpr unsigned index6(uint64_t m) {
    return unsigned((m*0x1aaabd9739d26b3bULL)>>50);
}
struct alignas(64) Six {
    unsigned char src[56];
    uint64_t key;
};
alignas(64) static Six six[730];
alignas(64) static unsigned short id6[1<<14];

inline void init6() {
    for(int code=0;code<729;code++) {
        int x=code,sep[6],k=-1;
        uint64_t m=0;
        for(int j=0;j<6;++j) {
            k+=8+x%3;x/=3;sep[j]=k;m|=1ULL<<k;
        }
        if(id6[index6(m)])throw logic_error("decimal hash collision");
        id6[index6(m)]=code+1;
        Six& entry=six[code+1];
        entry.key=m;
        memset(entry.src,sep[0],sizeof(entry.src));
        for(int j=0;j<6;j++) {
            int a=j?sep[j-1]+1:0,b=sep[j];
            for(int i=0;i<min(8,b-a);++i)entry.src[j*8+7-i]=b-1-i;
            if(b-a==9)entry.src[48+j]=a;
        }
    }
}
#endif

inline void fillFields(uint32_t *to,int count) {
    uint32_t* end=to+count;
    while(to<end) {
        auto p=buf+pos;
        auto stop=buf+min(len,pos+(1<<20));
#if defined(__AVX512VBMI__) && defined(__AVX512BW__) && defined(__AVX512VL__)
        auto decimal_six=[](uint32_t* dst,__m512i digits){
            __m512i pairs=_mm512_maddubs_epi16(digits,_mm512_set1_epi16(0x010a));
            __m512i quads=_mm512_madd_epi16(pairs,_mm512_set1_epi32(0x00010064));
            __m256i lower=_mm256_madd_epi16(_mm512_cvtepi32_epi16(quads),_mm256_set1_epi32(0x00012710));
            __m256i top=_mm256_cvtepu8_epi32(_mm512_extracti32x4_epi32(digits,3));
            __m256i high=_mm256_mullo_epi32(top,_mm256_set1_epi32(100000000));
            _mm256_storeu_si256((__m256i*)dst,_mm256_add_epi32(lower,high));
        };
        // Two unaligned reads from consecutive blocks are independent.
        // Both masks are exact, including the wrap into the next block.
        while(end-to>=14 && stop-p>=128) {
            const __m512i zero=_mm512_set1_epi8('0');
            const __m512i x=_mm512_loadu_si512(p),y=_mm512_loadu_si512(p+64);
            const uint64_t m=_mm512_cmplt_epu8_mask(x,zero),n=_mm512_cmplt_epu8_mask(y,zero);
            const uint64_t l=m&((1ULL<<60)-1);
            const Six& first=six[id6[index6(l)]];
            if(__builtin_expect(!l || first.key!=l,0))break;
            const int step=64-__builtin_clzll(l);
            const uint64_t r=((m>>step)|(n<<(64-step)))&((1ULL<<60)-1);
            const Six& second=six[id6[index6(r)]];
            if(__builtin_expect(!r || second.key!=r,0))break;
            p+=step+64-__builtin_clzll(r);
            const __m512i a=_mm512_subs_epu8(x,zero),b=_mm512_subs_epu8(y,zero);
            const __m512i i=_mm512_load_si512(&first);
            const __m512i j=_mm512_add_epi8(_mm512_load_si512(&second),_mm512_set1_epi8(step));
            decimal_six(to,_mm512_permutexvar_epi8(i,a));
            decimal_six(to+6,_mm512_permutex2var_epi8(a,j,b));
            to+=12;
        }
        while(end-to>=8 && stop-p>=64) {
            __m512i v=_mm512_loadu_si512(p);
            uint64_t m=_mm512_cmplt_epu8_mask(v,_mm512_set1_epi8('0'))&((1ULL<<60)-1);
            const Six& entry=six[id6[index6(m)]];
            if(__builtin_expect(!m || entry.key!=m,0))break;
            p+=64-__builtin_clzll(m);
            __m512i idx=_mm512_load_si512(&entry);
            __m512i digits=_mm512_permutexvar_epi8(idx,_mm512_subs_epu8(v,_mm512_set1_epi8('0')));
            decimal_six(to,digits);
            to+=6;
        }
#endif
        while (end-to>=4 && stop-p>=32) {
            __m256i v=_mm256_sub_epi8(_mm256_loadu_si256((const __m256i*)p),_mm256_set1_epi8('0'));
            unsigned m=_mm256_movemask_epi8(v)&0x3fffffffu;
            unsigned k=index3(m);
            if (__builtin_expect(match3[k]!=m,0)) break;
            const Shuf& sh=shuf[k];
            // Pack the last eight digits of each number into three qwords.
            // The remaining qword holds their optional hundred-million digits.
            __m256i digits=_mm256_or_si256(
                _mm256_shuffle_epi8(v,_mm256_load_si256((const __m256i*)sh.lo)),
                _mm256_shuffle_epi8(_mm256_permute2x128_si256(v,v,1),_mm256_load_si256((const __m256i*)sh.hi)));
            __m256i pairs=_mm256_maddubs_epi16(digits,_mm256_set1_epi16(0x010a));
            __m256i quads=_mm256_madd_epi16(pairs,_mm256_set1_epi32(0x00010064));
            __m128i high=_mm_cvtepu16_epi32(_mm_srli_si128(_mm256_extracti128_si256(pairs,1),8));
            __m128i pack=_mm_packs_epi32(_mm256_castsi256_si128(quads),_mm256_extracti128_si256(quads,1));
            __m128i res=_mm_add_epi32(_mm_madd_epi16(pack,_mm_set1_epi32(0x00012710)),
                                      _mm_mullo_epi32(high,_mm_set1_epi32(100000000)));
            _mm_storeu_si128((__m128i*)to,res); // Fourth slot is overwritten.
            to+=3;
            p+=32-__builtin_clz(m);
        }
        pos=int(p-buf);
        if(pos-dropped>=(1<<20)) discard();
        if(to<end) {
            *to++=uint32_t(read());
            if(pos<len && buf[pos]<=' ') ++pos;
        }
    }
}
char digits[10000][4],out[S];
int used=0;
void init() {
    for(int i=0;i<10000;i++)
        for(int j=3,x=i;j>=0;j--,x/=10) digits[i][j]=char('0'+x%10);
}
void flush() { if (fwrite(out,1,used,stdout)!=size_t(used)) throw runtime_error("write error"); used=0; }

#if defined(__AVX512VBMI__) && defined(__AVX512BW__) && defined(__AVX512VL__)
alignas(64) unsigned char out_order[64][64];
void prepare_output() {
    for(int mask=0;mask<64;++mask) {
        unsigned char* d=out_order[mask];
        for(int j=0;j<6;++j) {
            if(mask>>j&1)*d++=64+j;
            int start=(j/4)*32+(j%4)*4;
            for(int k=0;k<4;k++)*d++=start+k;
            for(int k=0;k<4;k++)*d++=start+16+k;
            *d++=72;
        }
    }
}
// Eight lanes are read. Only the first six get emitted and counted.
// The quotient multipliers have enough headroom for all x < P.
inline int six_out(char* dst,__m256i x) {
    const __m256i h1=short_ntt::mulhi(x,_mm256_set1_epi32(int(((1ULL<<45)+9999)/10000)));
    const __m256i h2=short_ntt::mulhi(x,_mm256_set1_epi32(int(((1ULL<<57)+99999999)/100000000)));
    const __m256i t=_mm256_srli_epi32(h1,13),top=_mm256_srli_epi32(h2,25);
    const __m256i c=_mm256_set1_epi32(10000);
    const __m256i a=_mm256_sub_epi32(t,_mm256_mullo_epi32(top,c));
    const __m256i b=_mm256_sub_epi32(x,_mm256_mullo_epi32(t,c));
    const __m256i g=_mm256_packus_epi32(a,b);
    const __m256i u=_mm256_srli_epi16(_mm256_mulhi_epu16(g,_mm256_set1_epi16(20972)),5);
    const __m256i v=_mm256_sub_epi16(g,_mm256_mullo_epi16(u,_mm256_set1_epi16(100)));
    const __m512i pairs=_mm512_cvtepu8_epi16(_mm256_or_si256(u,_mm256_slli_epi16(v,8)));
    const __m512i tens=_mm512_mulhi_epu16(pairs,_mm512_set1_epi16(6554));
    const __m512i ones=_mm512_sub_epi16(pairs,_mm512_mullo_epi16(tens,_mm512_set1_epi16(10)));
    const __m512i strings=_mm512_or_si512(tens,_mm512_slli_epi16(ones,8));
    const unsigned m=unsigned(_mm256_cmpgt_epi32_mask(top,_mm256_setzero_si256()))&63;
    const __m128i leading=_mm_insert_epi8(_mm256_cvtepi32_epi8(top),' '-'0',8);
    const __m512i idx=_mm512_load_si512(out_order[m]);
    const __m512i selected=_mm512_permutex2var_epi8(strings,idx,_mm512_zextsi128_si512(leading));
    _mm512_storeu_si512(dst,_mm512_add_epi8(selected,_mm512_set1_epi8('0')));
    return 54+__builtin_popcount(m);
}
#endif

void emit(const uint32_t *h,int size,bool final) {
    for(int i=1;i<size;++i) {
#if defined(__AVX512VBMI__) && defined(__AVX512BW__) && defined(__AVX512VL__)
        if(i+7<size) {
            auto x=_mm256_loadu_si256((const __m256i*)(h+i));
            if((_mm256_cmpgt_epi32_mask(x,_mm256_set1_epi32(9999999))&63)==63) {
                if(used>S-64)flush();
                used+=six_out(out+used,x);
                i+=5;
                continue;
            }
        }
#endif
        if(used>S-16) flush();
        const unsigned v=h[i],hi=v/100000000u,t=v/10000u;
        if(v>=10000000u) {
            out[used]=char('0'+hi);
            used+=int(hi!=0);
            memcpy(out+used,digits[t-hi*10000],4);
            memcpy(out+used+4,digits[v-t*10000],4);
            used+=8;
        } else used=int(to_chars(out+used,out+S-1,v).ptr-out);
        out[used++]=(final && i+1==size?'\n':' ');
    }
}
}

// Compact exact kernel for the 1..10000 batch. Whole records fit in cache.
inline void small_case(int n) {
    using namespace fast;
    constexpr int U=100;
    static const auto reciprocal=[](){
        array<u32,U+1> out{};
        for(int i=1;i<=U;i++)out[i]=u32(((1ULL<<31)+i-1)/i);
        return out;
    }();
    int m=isqrt64(n),large=n/(m+1),end=m+large+1;
    u32 f[2*U+1],g[2*U+1],ans[2*U+1];
    f[0]=g[0]=0;
    io::fillFields(f+1,end-1);
    io::fillFields(g+1,end-1);
    u64 pref[2*U+1],w[U+1],mid[U+1],tail[2*U+1],offset[24];
    int last[24];
    for(int i=1;i<end;i++){pref[i]=pack(f[i],g[i]);tail[i]=0;}
    for(int i=1;i<=m;i++){w[i]=pack(diff(f[i],f[i-1]),diff(g[i],g[i-1]));mid[i]=0;}
    offset[0]=0;
    int k=0;
    for(int i=1;i*i*i<=n;i++) {
        ++k;
        int u=int((u64(n)*reciprocal[i])>>31);
        int h=last[i]=isqrt64(u);
        offset[i]=fold(offset[i-1]+cross(w[i],pref[h]));
        auto index=[&](int b){return i*b<=large?end-i*b:int((u64(u)*reciprocal[b])>>31);};
        int z=index(i);
        tail[z]=fold(tail[z]+diag(w[i]));
        u64 cur=cross(w[i],pref[z]);
        for(int j=i+1;j<=h;j++) {
            int q=index(j);
            tail[q]=fold(tail[q]+cross(w[i],w[j]));
            mid[j]=fold(mid[j]+cross(w[i],pref[q]));
            cur=fold(cur+cross(w[j],pref[q]));
        }
        mid[i]=fold(mid[i]+cur);
    }
    int s=0;
    u64 run=0;
    for(int t=end-1;t>0;--t) {
        run=fold(run+tail[t]);
        u64 x=run;
        if(t<=m) {
            u64 penalty;
            if(t>k) {
                while(s<k && last[s+1]>=t) ++s;
                penalty=offset[s];
            } else penalty=fold(offset[k]+diag(pref[last[t]])+PP-diag(pref[k]));
            x=fold(x+mid[t])+K-penalty;
        }
        ans[end-t]=u32(x%P);
    }
    io::emit(ans,end,true);
}

int main() {
#ifdef _WIN32
    if(_setmode(_fileno(stdin),_O_BINARY)<0 || _setmode(_fileno(stdout),_O_BINARY)<0) return 1;
#endif
    io::start();io::init(); io::init3();
#if defined(__AVX512VBMI__) && defined(__AVX512BW__) && defined(__AVX512VL__)
    io::prepare_output();
#endif
    int T=int(io::read());
    if(T==1){
        fast::huge(fast::scratch);
        fast::huge(fast::shared);
    }
    if(T<1 || T>10000) return 1;
#if defined(__AVX512VBMI__) && defined(__AVX512BW__) && defined(__AVX512VL__)
    io::init6();
#endif
    while(T--) {
        auto n=io::read();
        if(!n || n>1000000000000ULL) return 1;
        if(n<=10000){small_case(int(n));continue;}
        int m=fast::isqrt64(n),d=m+int(n/(m+1));
        alignas(64) static uint32_t ans[fast::B+1];
        auto *lo=::new (&fast::shared.lo) fast::Large;
        auto *f=lo->f,*g=lo->g;
        f[0]=g[0]=0;
        auto *hi=::new (&fast::scratch.hi) fast::Large;
        io::fillFields(f+1,m);
        io::fillFields(hi->f+1,d-m);
        io::fillFields(g+1,m);
        io::fillFields(hi->g+1,d-m);
        fast::solve(n,ans);
    }
    io::flush();
    return 0;
}
#endif
