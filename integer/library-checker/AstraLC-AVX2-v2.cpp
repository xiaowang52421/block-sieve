// 6.3Astra Algorithm Research | xiaowang5242 | AI-assisted
// Library Checker - Dirichlet Convolution and Prefix Sums
// GNU C++23, x86-64 AVX2 + BMI2. 1 <= N <= 10^12. T cases.
// V2 of https://judge.yosupo.jp/submission/426959
// O(N^(2/3)) time. Static workspace dimensioned for the maximum N.
// IntegerBlockFast: reverse quotient tiles + packed 64-bit accumulators.
// AVX2 and delayed reduction inspired by reinsirk's CC0 submission #426853.
// Article: https://www.luogu.com.cn/article/nh2cr8a6
#include <bits/stdc++.h>
#include <immintrin.h>
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC optimize("O3")
#pragma GCC target("avx2,bmi2")
#endif
using namespace std;

namespace fast {
using u32 = uint32_t;
using u64 = uint64_t;
using V = __m256i;
constexpr u32 P = 998244353;
constexpr u64 PP = u64(P)*P;
constexpr u64 K = u64(2*P)<<32;
constexpr int B = 16384;
static_assert(4*PP<K && K<(1ULL<<63));

inline int isqrt64(u64 n) {
    if (!n) return 0;
    u64 x = 1ULL<<((65-__builtin_clzll(n))/2);
    for (;;) {
        u64 y = (x+n/x)/2;
        if (y>=x) return int(x);
        x=y;
    }
}
inline u64 pack(u32 a,u32 b) { return a|(u64(b)<<32); }
inline u64 diag(u64 x) { return u32(x)*(x>>32); }
inline u64 cross(u64 x,u64 y) { return u32(x)*(y>>32)+u32(y)*(x>>32); }
inline u64 fold(u64 x) { return min(x,x-K); }
inline u32 diff(u32 a,u32 b) { return a>=b?a-b:a+P-b; }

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
// Small-tile quotient. For b>=2, inv=ceil(2^64/b), u=floor(n/a).
// floor(u/b)<=m implies u*b<(m+1)*b^2<=1000001*10^12<2^64.
// Using the same destination twice in MULX leaves the high half.
inline u64 quotient(u64 u,u64 inv) {
    u64 hi;
    asm("mulx {%1, %0, %0|%0, %0, %1}" : "=r"(hi) : "rm"(inv),"d"(u));
    return hi;
}
template<bool Big>
inline void row(int a,int l,int r,u64 u,int base,const u64* __restrict w,
                const u64* __restrict inv,u64* __restrict mid,Cell* __restrict z) {
    const u64 x=w[a];
    const V ax=_mm256_set1_epi64x(x);
    const V rev=_mm256_shuffle_epi32(ax,0xb1);
    V sum=_mm256_setzero_si256();
    auto idx=[&](int b)->u64 {
        if constexpr(Big) return base-a*b;
        else return quotient(u,inv[b])-u64(base);
    };
    int b=l;
    // For fixed a the indices are distinct since b <= floor(sqrt(u)).
    // Pair lanes 0,2 and 1,3 to transpose four 16-byte cells.
    auto batch = [&]<bool Finish>(int b) __attribute__((always_inline)) {
        const u64 i=idx(b),j=idx(b+1),k=idx(b+2),q=idx(b+3);
        const V even=join(getcell(z[i]),getcell(z[k]));
        const V odd=join(getcell(z[j]),getcell(z[q]));
        const V pr=_mm256_unpacklo_epi64(even,odd);
        const V old=_mm256_unpackhi_epi64(even,odd);
        const V y=_mm256_loadu_si256(reinterpret_cast<const V*>(w+b));
        const V before=_mm256_loadu_si256(reinterpret_cast<const V*>(mid+b));
        const V v=fold4(_mm256_add_epi64(before,dot4(ax,pr)));
        _mm256_storeu_si256(reinterpret_cast<V*>(mid+b),v);
        const V t=fold4(_mm256_add_epi64(old,dot4(rev,y)));
        const V e2=_mm256_unpacklo_epi64(pr,t),o2=_mm256_unpackhi_epi64(pr,t);
        _mm_store_si128((__m128i *)&z[i],_mm256_castsi256_si128(e2));
        _mm_store_si128((__m128i *)&z[j],_mm256_castsi256_si128(o2));
        _mm_store_si128((__m128i *)&z[k],_mm256_extracti128_si256(e2,1));
        _mm_store_si128((__m128i *)&z[q],_mm256_extracti128_si256(o2,1));
        sum=_mm256_add_epi64(sum,dot4(y,pr));
        if constexpr(Finish) sum=fold4(sum);
    };
    // Four products per lane over two batches add less than K.
    for (;b+7<=r;b+=8) {
        batch.template operator()<false>(b);
        batch.template operator()<true>(b+4);
    }
    if (b+3<=r) { batch.template operator()<true>(b);b+=4; }
    alignas(32) u64 acc[4];
    _mm256_store_si256(reinterpret_cast<V*>(acc),sum);
    u64 s=fold(fold(acc[0]+acc[1])+fold(acc[2]+acc[3]));
    for (;b<=r;b++) {
        auto &c=z[idx(b)];
        const auto p=std::rotl(c.pref,32);
        s=fold(s+cross(w[b],p));
        mid[b]=fold(mid[b]+cross(x,p));
        c.tail=fold(c.tail+cross(x,w[b]));
    }
    mid[a]=fold(mid[a]+s);
}
void solve(u64 n,const u32* __restrict f,const u32* __restrict g,u32* __restrict ans) {
    int m=isqrt64(n),d=m+int(n/(m+1));
    int h=0;
    while (u64(h+1)*(h+1)*(h+1)<=n) ++h;
    int last[10001],start[10001];
    u64 num[10001];
    alignas(64) static u64 mid[1000001];
    // Clear exactly the range touched by the previous case.
    static int previous=0;
    if(previous) fill_n(mid,previous+1,0);
    previous=m;
    alignas(64) static u64 w[1000001],inv[1000001];
    static int filled=1;
    while(filled<m) {
        ++filled;
        inv[filled]=UINT64_MAX/u64(filled)+1;
    }

    alignas(64) static Cell z[B];
    auto pref=[&](int i) { return pack(f[i],g[i]); };
    for (int i=1;i<=m;i++) {
        w[i]=pack(diff(f[i],f[i-1]),diff(g[i],g[i-1]));
    }
    for (int a=1;a<=h;++a) {
        num[a]=n/a;
        last[a]=isqrt64(num[a]);
        start[a]=a;
    }
    // In descending quotient order, valid b for each a form successive
    // intervals. start[a] is the first pair not handled in an earlier tile.
    u64 run=0;
    int upto=0;
    for(int R=d;R>0;) {
        bool big=R>m;
        int L=max(big?m+1:1,R-B+1);
        for(int t=L;t<=R;t++) z[t-L]={pack(g[t],f[t]),0};
        const u64 high=big?u64(d+1-L):n/L;
        const int topA=min({h,R,isqrt64(high)});
        for(int a=1;a<=topA;a++) {
            int b=start[a],e=last[a];
            if(b>e) continue;
            int end=min<u64>(e,high/a);
            if(end<b) continue;
            start[a]=end+1;
            const u64 u=num[a];
            if(b==a) {
                int j=big?d+1-a*a:int(u/a);
                auto &v=z[j-L];
                mid[a]=fold(mid[a]+cross(w[a],pref(j))+PP-diag(pref(e))+diag(pref(a-1)));
                v.tail=fold(v.tail+diag(w[a]));
                ++b;
            }
            if(b>end) continue;
            if(big) row<true>(a,b,end,u,d+1-L,w,inv,mid,z);
            else row<false>(a,b,end,u,L,w,inv,mid,z);
        }
        for(int t=R;t>=L;--t) {
            run=fold(run+z[t-L].tail);
            if(big) {
                ans[d+1-t]=u32(run%P);
            } else {
                // For t>h, last[a]>=t iff a<=floor(n/t^2).
                while(upto<h && last[upto+1]>=t) ++upto;
                int p=t<=h?t-1:upto;
                run=fold(run+3*PP-cross(w[t],pref(p))-(t<=h?diag(w[t]):0));
                ans[d+1-t]=u32((fold(run+mid[t])+2*PP-cross(pref(p),pref(t-1)))%P);
            }
        }
        R=L-1;
    }
}
} // namespace fast

#ifndef ASTRA_NO_MAIN
namespace io {
constexpr int S=1<<17;
alignas(64) unsigned char buf[S+16];
int pos=0,len=0;
inline void refill() {
    int rem=len-pos;
    memmove(buf,buf+pos,rem);
    len=rem+int(fread(buf+rem,1,S-rem,stdin));
    memset(buf+len,0,16);
    pos=0;
}
inline uint64_t read() {
    while(true) {
        if(pos+16>len) { refill(); if(!len) return 0; }
        if(buf[pos]>' ') break;
        ++pos;
    }
    uint64_t x=0;
    while(buf[pos]>='0' && buf[pos]<='9') x=x*10+buf[pos++]-'0';
    return x;
}
inline void fillFields(uint32_t *to,int count) {
    uint32_t* end=to+count;
    while(to<end) {
        auto p=buf+pos;
        auto limit=buf+max(0,len-16);
        while(to<end && p<limit) {
            uint64_t x;
            memcpy(&x,p,8);
            if((x-0x3030303030303030ULL)&0x8080808080808080ULL) {
                if(*p<=' ') {++p;continue;}
                uint32_t val=0;
                while(unsigned(*p-'0')<10) val=10*val+*p++-'0';
                *to++=val;++p;
                continue;
            }
            // Eight digits plus an optional ninth. Entries are in [0,P).
            uint32_t tail=uint32_t(p[8])-'0';
            uint32_t mask=0u-uint32_t(tail<=9);
            p+=9+(mask&1);
            // Merge adjacent digits, then weight four pairs by 10^6, 10^4, 10^2, 1.
            x&=0x0f0f0f0f0f0f0f0fULL;
            x=(x*2561)>>8;
            constexpr uint64_t M=0x000000ff000000ffULL;
            uint32_t v=uint32_t((((x&M)*0x000f424000000064ULL)+(((x>>16)&M)*0x0000271000000001ULL))>>32);
            *to++=v+((9u*v+tail)&mask);
        }
        pos=int(p-buf);
        if(to<end) *to++=uint32_t(read());
    }
}
char digits[10000][4],out[S];
int used=0;
void init() {
    for(int i=0;i<10000;i++)
        for(int j=3,x=i;j>=0;j--,x/=10) digits[i][j]=char('0'+x%10);
}
void flush() { fwrite(out,1,used,stdout); used=0; }
void print(const uint32_t *h,int size) {
    for(int i=1;i<size;++i) {
        if(used>S-16) flush();
        const unsigned v=h[i],hi=v/100000000u,lo=v-hi*100000000u;
        if(v>=10000000u) {
            out[used]=char('0'+hi);
            used+=int(hi!=0);
            memcpy(out+used,digits[lo/10000],4);
            memcpy(out+used+4,digits[lo%10000],4);
            used+=8;
        } else used=int(to_chars(out+used,out+S-1,v).ptr-out);
        out[used++]=(i+1==size?'\n':' ');
    }
}
}
int main() {
    io::init();
    int T=int(io::read());
    if(T<1 || T>10000) return 1;
    while(T--) {
        auto n=io::read();
        if(!n || n>1000000000000ULL) return 1;
        int m=fast::isqrt64(n),d=m+int(n/(m+1));
        alignas(64) static uint32_t f[2000001],g[2000001],ans[2000001];
        io::fillFields(f+1,d);
        io::fillFields(g+1,d);
        fast::solve(n,f,g,ans);
        io::print(ans,d+1);
    }
    io::flush();
}
#endif
