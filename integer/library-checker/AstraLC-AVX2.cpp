// 6.3Astra Algorithm Research | xiaowang5242 | AI-assisted
// Library Checker - Dirichlet Convolution and Prefix Sums
// C++23, x86-64 AVX2 + BMI2. 1 <= N <= 10^12. T cases.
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
inline int quotient(u64 u,u64 inv) {
    return int((__uint128_t(u)*inv)>>64);
}
template<bool Big>
inline void row(int a,int l,int r,u64 u,int base,const u64* __restrict w,
                const u64* __restrict inv,u64* __restrict mid,Cell* __restrict z) {
    const u64 x=w[a];
    const V ax=_mm256_set1_epi64x(x);
    const V rev=_mm256_shuffle_epi32(ax,0xb1);
    V sum=_mm256_setzero_si256();
    auto idx=[&](int b)->int {
        if constexpr(Big) return base-a*b;
        else return quotient(u,inv[b])-base;
    };
    int b=l;
    // For fixed a the indices are distinct since b <= floor(sqrt(u)).
    // Pair lanes 0,2 and 1,3 to transpose four 16-byte cells.
    for (;b+3<=r;b+=4) {
        const int i=idx(b),j=idx(b+1),k=idx(b+2),q=idx(b+3);
        const V even=join(getcell(z[i]),getcell(z[k]));
        const V odd=join(getcell(z[j]),getcell(z[q]));
        const V pr=_mm256_unpacklo_epi64(even,odd);
        const V old=_mm256_unpackhi_epi64(even,odd);
        const V y=_mm256_loadu_si256(reinterpret_cast<const V*>(w+b));
        const V before=_mm256_loadu_si256(reinterpret_cast<const V*>(mid+b));
        const V v=fold4(_mm256_add_epi64(before,dot4(ax,pr)));
        _mm256_storeu_si256(reinterpret_cast<V*>(mid+b),v);
        const V t=fold4(_mm256_add_epi64(old,dot4(rev,y)));
        z[i].tail=_mm256_extract_epi64(t,0);
        z[j].tail=_mm256_extract_epi64(t,1);
        z[k].tail=_mm256_extract_epi64(t,2);
        z[q].tail=_mm256_extract_epi64(t,3);
        sum=fold4(_mm256_add_epi64(sum,dot4(y,pr)));
    }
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
vector<u32> solve(u64 n,const vector<u32>& f,const vector<u32>& g) {
    int m=isqrt64(n),d=m+int(n/(m+1));
    int h=0;
    while (u64(h+1)*(h+1)*(h+1)<=n) ++h;
    vector<int> last(h+1),start(h+1);
    vector<u64> num(h+1),w(m+1),mid(m+1),inv(m+1);
    vector<u32> ans(d+1);
    vector<Cell> z(min(B,m));
    auto pref=[&](int i) { return pack(f[i],g[i]); };
    for (int i=1;i<=m;i++) {
        w[i]=pack(diff(f[i],f[i-1]),diff(g[i],g[i-1]));
        if(i>1) inv[i]=UINT64_MAX/u64(i)+1;
    }
    for (int a=1;a<=h;++a) {
        num[a]=n/a;
        last[a]=isqrt64(num[a]);
        start[a]=a;
    }
    u64 run=0;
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
            if(big) row<true>(a,b,end,u,d+1-L,w.data(),inv.data(),mid.data(),z.data());
            else row<false>(a,b,end,u,L,w.data(),inv.data(),mid.data(),z.data());
        }
        for(int t=R;t>=L;--t) {
            run=(run+z[t-L].tail)%P;
            if(big) {
                ans[d+1-t]=u32(run);
            } else {
                int p=t<=h?t-1:int(n/(u64(t)*t));
                run=(run+3*PP-cross(w[t],pref(p))-(t<=h?diag(w[t]):0))%P;
                ans[d+1-t]=u32((run+mid[t]+2*PP-cross(pref(p),pref(t-1)))%P);
            }
        }
        R=L-1;
    }
    return ans;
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
    uint64_t a;
    memcpy(&a,buf+pos,8);
    uint64_t x=0;
    if(!(((a-0x3030303030303030ULL)|(a+0x4646464646464646ULL))&0x8080808080808080ULL)) {
        a&=0x0f0f0f0f0f0f0f0fULL;
        a=(a*10+(a>>8))&0x00ff00ff00ff00ffULL;
        a=(a*100+(a>>16))&0x0000ffff0000ffffULL;
        x=uint32_t(a)*10000ULL+(a>>32);
        pos+=8;
    }
    while(buf[pos]>='0' && buf[pos]<='9') x=x*10+buf[pos++]-'0';
    return x;
}
char digits[10000][4],out[S];
int used=0;
void init() {
    for(int i=0;i<10000;i++)
        for(int j=3,x=i;j>=0;j--,x/=10) digits[i][j]=char('0'+x%10);
}
void flush() { fwrite(out,1,used,stdout); used=0; }
void print(const vector<uint32_t>& h) {
    for(int i=1;i<int(h.size());++i) {
        if(used>S-16) flush();
        unsigned v=h[i];
        if(v>=100000000) {
            out[used++]=char('0'+v/100000000);
            unsigned lo=v%100000000;
            memcpy(out+used,digits[lo/10000],4);
            memcpy(out+used+4,digits[lo%10000],4);
            used+=8;
        } else {
            used=int(to_chars(out+used,out+S,v).ptr-out);
        }
        out[used++]=(i+1==int(h.size())?'\n':' ');
    }
}
}
int main() {
    io::init();
    int T=int(io::read());
    while(T--) {
        auto n=io::read();
        if(!n || n>1000000000000ULL) return 1;
        int m=fast::isqrt64(n),d=m+int(n/(m+1));
        vector<uint32_t> f(d+1),g(d+1);
        for(int i=1;i<=d;i++) f[i]=uint32_t(io::read());
        for(int i=1;i<=d;i++) g[i]=uint32_t(io::read());
        io::print(fast::solve(n,f,g));
    }
    io::flush();
}
#endif
