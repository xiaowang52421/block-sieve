// Dirichlet Convolution and Prefix Sums.  C++17, one-based quotient order.
// O(N^(2/3)) time, O(sqrt(N)) words.  No multiplicativity assumption.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <charconv>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#ifdef BLOCKCONV_AVX2
#include <immintrin.h>
#endif
#include <vector>

namespace blockconv {
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using u128 = __uint128_t;
constexpr u32 mod = 998244353;

inline int isqrt(u64 n) {
    int m = static_cast<int>(std::sqrt(static_cast<double>(n)));
    while (u64(m+1)*(m+1) <= n) ++m;
    while (u64(m)*m > n) --m;
    return m;
}
struct Pair { u32 f, g; };
inline u32 sub(u32 a, u32 b) { return a >= b ? a-b : a+mod-b; }
inline u64 cross(Pair a, Pair b) { return u64(a.f)*b.g + u64(a.g)*b.f; }
inline u64 self(Pair a) { return u64(a.f)*a.g; }
inline void add(u64& dst, u64 x) {
    // Before reduction the sum is < 18*mod^2 < 2^64.
    constexpr u64 bound = 16ULL*mod*mod;
    dst += x;
    if (dst >= bound) dst -= bound;
}

#ifdef BLOCKCONV_AVX2
// AVX2 packs (f,g) in each 64-bit lane.  The same operation produces
// three cross products, with scalar writes only at irregular positions.
using Vec = __m256i;
inline Vec plus4(Vec a, Vec b) {
    Vec c = _mm256_add_epi64(a,b);
    Vec high = _mm256_cmpgt_epi64(_mm256_setzero_si256(),c);
    return _mm256_sub_epi64(c,_mm256_and_si256(high,_mm256_set1_epi64x(u64(mod)<<33)));
}
inline Vec dot4(Vec af, Vec ag, Vec bf, Vec bg) {
    return _mm256_add_epi64(_mm256_mul_epu32(af,bg),_mm256_mul_epu32(ag,bf));
}
inline u64 pack(Pair a) {
    static_assert(sizeof(a)==sizeof(u64));
    u64 word;
    std::memcpy(&word,&a,sizeof(word));
    return word;
}
#endif

// For 1 <= n <= 10^12, in[0] = {0,0}, canonical residues in in[1..d].
// Both input and output are in ascending quotient order.
std::vector<u32> convolve(u64 n, const std::vector<Pair>& in) {
    int m = isqrt(n), large = n/(m+1), end = m + large + 1;
    std::vector<u64> tail(end), hit(m+1);
    std::vector<int> limit(1,0);
    std::vector<u32> adjust(1,0);
    int k;
    {
        std::vector<Pair> diff(m+1);
#ifdef BLOCKCONV_AVX2
        std::vector<double> recip(m+1);
#else
        std::vector<u64> recip(m+1);
#endif
        for (int b=1; b<=m; ++b) {
            diff[b] = {sub(in[b].f,in[b-1].f),sub(in[b].g,in[b-1].g)};
#ifdef BLOCKCONV_AVX2
            recip[b] = 1.0 / b;
#else
            if (b>1) recip[b] = UINT64_MAX / b + 1;
#endif
        }

        // The unordered pairs are a <= b <= floor(sqrt(n/a)).
        // Process the diagonal once and prepare the overlap correction.
        std::vector<u64> rows(1,0);
        for (int a=1; ; ++a) {
            u64 x = n/a;
            int B = isqrt(x);
            if (B<a) break;
            limit.push_back(B);
            rows.push_back(x);
            adjust.push_back((adjust.back()+cross(diff[a],in[B])) % mod);
            int id = u64(a)*a <= u64(large) ? end-a*a : int(x/a);
            add(tail[id],self(diff[a]));
            add(hit[a],cross(diff[a],in[id]));
        }
        k = int(limit.size())-1;
        auto scan = [&](int a, int b, int last, bool large_quotient) {
            Pair fa = diff[a];
            u64 x = rows[a];
            u128 row = 0;
            auto point = [&](int i, int q) {
                add(tail[q],cross(fa,diff[i]));
                add(hit[i],cross(fa,in[q]));
                row += cross(diff[i],in[q]);
            };
            if (large_quotient) {
                for (; b<=last; ++b) point(b,end-a*b);
            } else {
#ifdef BLOCKCONV_AVX2
                // x <= 10^12.  The 1/4 bias exceeds the binary64 error
                // measured in units of the numerator and cannot cross a floor.
                __m256d X = _mm256_set1_pd(x+0.25);
                Vec f = _mm256_set1_epi64x(fa.f), g = _mm256_set1_epi64x(fa.g);
                Vec r = _mm256_setzero_si256();
                for (; b+3<=last; b+=4) {
                    __m128i q = _mm256_cvttpd_epi32(_mm256_mul_pd(X,_mm256_loadu_pd(&recip[b])));
                    int ids[4];
                    std::memcpy(ids,&q,sizeof(q));
                    Vec fb, old;
                    std::memcpy(&fb,&diff[b],sizeof(fb));
                    std::memcpy(&old,&hit[b],sizeof(old));
                    Vec sq = _mm256_set_epi64x(pack(in[ids[3]]),pack(in[ids[2]]),
                                               pack(in[ids[1]]),pack(in[ids[0]]));
                    Vec gb = _mm256_srli_epi64(fb,32), gq = _mm256_srli_epi64(sq,32);
                    Vec z = dot4(f,g,fb,gb), y = plus4(old,dot4(f,g,sq,gq));
                    r = plus4(r,dot4(fb,gb,sq,gq));
                    std::memcpy(&hit[b],&y,sizeof(y));
                    u64 delta[4];
                    std::memcpy(delta,&z,sizeof(z));
                    for (int j=0; j<4; ++j) add(tail[ids[j]],delta[j]);
                }
                row = u128(u64(_mm256_extract_epi64(r,0))) + u64(_mm256_extract_epi64(r,1))
                    + u64(_mm256_extract_epi64(r,2)) + u64(_mm256_extract_epi64(r,3));
                for (; b<=last; ++b) point(b,int((x+0.25)*recip[b]));
#else
                // recip[b] = ceil(2^64 / b), b>=2, x*b <= 10^18 < 2^64.
                for (; b<=last; ++b) point(b,int((u128(x)*recip[b])>>64));
#endif
            }
            add(hit[a],u64(row%mod));
        };

        // Tile by quotient index so that random writes stay inside a short range.
        const int width = 16*isqrt(m);
        for (int hi=large; hi>0; hi-=width) {
            int lower = std::max(0,hi-width), amax = isqrt(hi);
            for (int a=1; a<=amax; ++a) {
                int b = 1+std::max(a,lower/a), last = std::min(limit[a],hi/a);
                if (b<=last) scan(a,b,last,true);
            }
        }
        for (int hi=m; hi>k; hi-=width) {
            int lo = std::max(k+1,hi-width+1);
            u64 lower = n/(hi+1), upper = n/lo;
            int amin = 1+lower/hi, amax = std::min(k,isqrt(upper));
            for (int a=amin; a<=amax; ++a) {
                int b = 1+int(std::max<u64>(a,lower/a));
                int last = int(std::min<u64>(limit[a],upper/a));
                if (b<=last) scan(a,b,last,false);
            }
        }
    }

    // Failure of ab*max(a,b)<=n yields two prefix tails, less their overlap.
    std::vector<u32> ans(end);
    u32 running = 0, ksquare = self(in[k])%mod;
    int r = 0;
    for (int t=end-1; t>=1; --t) {
        running = (tail[t]+running)%mod;
        u32 value = running;
        if (t<=m) {
            u32 penalty;
            if (t>k) {
                while (r<k && limit[r+1]>=t) ++r;
                penalty = adjust[r];
            } else {
                penalty = (adjust[k]+self(in[limit[t]])+mod-ksquare)%mod;
            }
            value = (hit[t]+value+mod-penalty)%mod;
        }
        ans[end-t] = value;
    }
    return ans;
}
} // namespace blockconv

#ifndef BLOCKCONV_LIBRARY
namespace {
constexpr int buffer_size = 1<<16;
char input_buffer[buffer_size], output_buffer[buffer_size];
int read_byte() {
    static int pos=0, len=0;
    if (pos==len) {
        len=int(std::fread(input_buffer,1,buffer_size,stdin));
        pos=0;
        if (!len) return EOF;
    }
    return input_buffer[pos++];
}
blockconv::u64 read_number(blockconv::u64 limit) {
    int c;
    do { c=read_byte(); } while (c!=EOF && c<=32);
    if (c<'0' || c>'9') throw std::runtime_error("expected an unsigned decimal integer");
    blockconv::u64 x=0;
    do {
        x=x*10+(c-'0');
        if (x>limit) throw std::runtime_error("input outside problem bounds");
        c=read_byte();
    } while (c>='0' && c<='9');
    if (c>32) throw std::runtime_error("invalid number separator");
    return x;
}
void flush(char*& p) {
    auto len = std::size_t(p-output_buffer);
    if (std::fwrite(output_buffer,1,len,stdout)!=len) throw std::runtime_error("output error");
    p=output_buffer;
}
}
int main() {
    using namespace blockconv;
    int tests=int(read_number(10000));
    if (!tests) return 1;
    char* p=output_buffer;
    while (tests--) {
        u64 n=read_number(1000000000000ULL);
        if (!n) return 1;
        int m=isqrt(n), d=m+n/(m+1);
        std::vector<Pair> in(d+1);
        for (int i=1; i<=d; ++i) in[i].f=read_number(mod-1);
        for (int i=1; i<=d; ++i) in[i].g=read_number(mod-1);
        auto h=convolve(n,in);
        for (int i=1; i<=d; ++i) {
            if (output_buffer+buffer_size-p<12) flush(p);
            p=std::to_chars(p,p+10,h[i]).ptr;
            *p++=i==d?'\n':' ';
        }
    }
    flush(p);
}
#endif
