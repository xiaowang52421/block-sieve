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
#include "grid.hpp"
#include "jump.hpp"
#include "ntt.hpp"
#include "fold_band.hpp"
#include "outer_rank.hpp"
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
