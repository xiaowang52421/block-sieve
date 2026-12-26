// 6.3Astra Algorithm Research | Project lead: xiaowang5242 | AI-assisted research
// Library Checker: https://judge.yosupo.jp/problem/dirichlet_convolution_and_prefix_sums
// Input: T, followed by T cases (N, F, G). One row of H per case.
// Article: https://www.luogu.com.cn/article/nh2cr8a6
// 块筛卷积 | IntegerBlock 的分块写回版 | GNU C++17 / 23，64 位
// 1 <= n <= 10^14，时间 Θ(n^(2/3))，空间 O(sqrt(n))。无需积性、素数模或 NTT。
// D = sorted(unique(n / i : 1 <= i <= n))，除法向下取整。表长 d = |D|。
// F[i], G[i] 为 D[i] 处的前缀和，取值 [0, Mod)，下标 1..d，F[0]=G[0]=0。
// H[i] = sum_{xy <= D[i]} f(x)g(y) mod Mod。输入和输出采用相同次序。
// 调用 auto H = ib::solve(n, F, G);  或 ib::solve<1000000007>(n, F, G);
// 引用本文件前定义 IB_NO_MAIN 可去掉主函数。全程整数运算。
#include <bits/stdc++.h>

namespace ib {
using ll = long long;
using i128 = __int128_t;
using V = std::vector<int>;
constexpr int mod = 998244353;
constexpr ll max_n = 100000000000000LL;

inline int root(ll n) {
    if (n <= 1) return int(n);
    ll x = 1LL << ((65 - __builtin_clzll(n)) / 2);
    for (;;) {
        ll y = (x + n/x) / 2;
        if (y >= x) return int(x);
        x = y;
    }
}

// 商值表。index 的参数必须已在 D 中，例如 x = n / t。
struct Table {
    ll n;
    int m, r, d;
    explicit Table(ll n_) : n(n_), m(root(n)), r(int(n / (m + 1))), d(m + r) {}
    ll value(int i) const { return i <= m ? i : n / (d + 1 - i); }
    int index(ll x) const { return x <= m ? int(x) : d + 1 - int(n / x); }
};

namespace detail {
struct Pair { int f, g; };
struct Row { Pair w; std::uint64_t inv; i128 mid; };

inline unsigned long long cross(Pair x, Pair y) { return 1ULL * x.f * y.g + 1ULL * x.g * y.f; }
inline ll diag(Pair x) { return 1LL * x.f * x.g; }

template<int Mod>
inline int reduce(i128 x) {
    int y = int(x % Mod);
    return y < 0 ? y + Mod : y;
}
} // namespace detail

template<int Mod = mod>
V solve(ll n, const V& F, const V& G) {
    using namespace detail;
    static_assert(2 <= Mod && Mod <= 1000000007, "Mod out of range");
    assert(1 <= n && n <= max_n);
    const Table tab(n);
    const int m = tab.m, d = tab.d;
    assert(F.size() == d + 1u && G.size() == d + 1u && !F[0] && !G[0]);
    assert(std::all_of(F.begin(), F.end(), [](int v){ return 0 <= v && v < Mod; }));
    assert(std::all_of(G.begin(), G.end(), [](int v){ return 0 <= v && v < Mod; }));
    auto pref = [&](int i) -> Pair { return {F[i], G[i]}; };
    auto diff = [&](int i) -> Pair {
        int f = F[i]-F[i-1], g = G[i]-G[i-1];
        return {f < 0 ? f+Mod : f, g < 0 ? g+Mod : g};
    };

    // 三个坐标是两条输入和一条查询，按值排序为 a <= b <= c，abc <= n。
    // 预处理每行的末列 e(a)=floor(sqrt(n/a))。
    int h = 0;
    while (1LL * (h+1) * (h+1) * (h+1) <= n) ++h;
    V last(h+1);
    for (int a = 1, e = m; a <= h; ++a) {
        while (1LL * e * e * a > n) --e;
        last[a] = e;
    }
    // 只为常访问的小下标分配宽累加器。cap >= h，倒数证明依赖 cap <= 2^19。
    const int cap = std::min({m, std::max({h, 4096, m/5}), 1<<19});
    std::vector<Row> row(cap+1);
    V H(d+1);
    for (int i = 1; i <= cap; ++i) {
        row[i].w = diff(i);
        row[i].inv = i == 1 ? 0 : UINT64_MAX / i + 1;
    }

    // j 是 floor(n/(ab)) 在 D 中的下标。按 j 分块，以便在缓存中
    // 反复读前缀、写差分。每块只存 [L,R]，并且不跨越 m。
    const int tile = std::min(m, std::max(16384, root(m)));
    std::vector<i128> tail(tile);
    std::vector<Pair> z(tile);
    i128 run = 0;
    for (int R = d; R >= 1; ) {
        bool big = R > m;
        int L = std::max(big ? m+1 : 1, R-tile+1);
        for (int i = L; i <= R; ++i) {
            z[i-L] = pref(i);
            tail[i-L] = 0;
        }
        // L <= j <= R 等价于 low <= ab <= high。
        ll low = big ? d+1-R : n/(R+1)+1;
        ll high = big ? d+1-L : n/L;
        int upper = std::min({h, R, root(high)});
        for (ll a = (low-1)/R+1; a <= upper; ++a) {
            ll u = n/a;
            int e = last[a];
            int bot = int(std::max<ll>(a, (low-1)/a+1));
            int top = int(std::min<ll>(e, high/a));
            if (bot > top) continue;
            Pair x = row[a].w;
            i128 s = 0;
            // a=b 的项只出现一次。把输出 a 的对角修正放在其所在块。
            if (a == bot) {
                int j = int(big ? d+1-a*a : u/a);
                s = i128(cross(x, z[j-L])) - diag(pref(e)) + diag(pref(int(a-1)));
                tail[j-L] += diag(x);
                ++bot;
            }
            // a<b。一次读取同时处理 a、b 两个点和 c 的区间右端点。
            auto visit = [&](int b, int j) {
                Pair y = row[b].w, p = z[j-L];
                s += cross(y, p);
                row[b].mid += cross(x, p);
                tail[j-L] += cross(x, y);
            };
            for (int b = top; b >= std::max(bot, cap+1); --b) {
                int j = int(big ? d+1-a*b : u/b);
                Pair y = diff(b), p = z[j-L];
                s += cross(y, p);
                int& v = H[d+1-b];
                v = int((cross(x, p) + v) % Mod);
                tail[j-L] += cross(x, y);
            }
            top = std::min(cap, top);
            if (big) {
                for (int b = bot; b <= top; ++b) visit(b, int(d+1-a*b));
            } else {
                // b>=2，inv=ceil(2^64/b)。j<=m 保证 u*b < (m+1)*2^38
                // < 2^64，故高半乘积的误差不足 1/b，取整结果精确。
                #if defined(__GNUC__) && !defined(__clang__) && __GNUC__ >= 8
                #pragma GCC unroll 4
                #endif
                for (int b = bot; b <= top; ++b)
                    visit(b, int((__uint128_t(u) * row[b].inv) >> 64));
            }
            row[a].mid += s;
        }
        // b <= j。倒序完成右端点 j 后，输出 t=j 的所有中间项也已到齐。
        // H[d+1-t] 在此之前可以临时存放 t > cap 的中间项。
        for (int t = R; t >= L; --t) {
            run += tail[t-L];
            if (big) {
                H[d+1-t] = reduce<Mod>(run);
                continue;
            }
            int p = t <= h ? t-1 : int(n/(1LL*t*t));
            // 从 [1,j] 缩至 (b,j]，并在输出 b 上扣掉 c<b 的项。
            run -= cross(diff(t), pref(p));
            if (t <= h) run -= diag(row[t].w);
            i128 mid = t <= cap ? row[t].mid : H[d+1-t];
            H[d+1-t] = reduce<Mod>(run + mid - cross(pref(p), pref(t-1)));
        }
        R = L-1;
    }
    return H;
}
} // namespace ib

#ifndef IB_NO_MAIN
// 独立提交用。输入均为非负十进制整数，空白分隔。
namespace io {
constexpr int B = 1 << 16;
char in[B], out[B];
int pos = 0, len = 0;
inline int next() {
    if (pos == len) {
        len = int(std::fread(in, 1, B, stdin));
        pos = 0;
        if (!len) return EOF;
    }
    return static_cast<unsigned char>(in[pos++]);
}
template<class T>
bool read(T& x, long long limit) {
    int c = next();
    while (c != EOF && c <= ' ') c = next();
    if (c < '0' || c > '9') return false;
    long long v = 0;
    do {
        v = v*10 + c-'0';
        if (v > limit) return false;
        c = next();
    } while (c >= '0' && c <= '9');
    x = T(v);
    return c == EOF || c <= ' ';
}
bool print(const ib::V& H) {
    char* p = out;
    for (int i = 1; i < int(H.size()); ++i) {
        if (out+B-p < 12) {
            if (std::fwrite(out, 1, p-out, stdout) != size_t(p-out)) return false;
            p = out;
        }
        p = std::to_chars(p, out+B, H[i]).ptr;
        *p++ = i+1 == int(H.size()) ? '\n' : ' ';
    }
    return std::fwrite(out, 1, p-out, stdout) == size_t(p-out);
}
} // namespace io

int solve_case() {
    long long n;
    if (!io::read(n, ib::max_n) || n < 1) return 1;
    int d = ib::Table(n).d;
    ib::V F(d+1), G(d+1);
    for (auto* p : {&F, &G})
        for (int i = 1; i <= d; ++i)
            if (!io::read((*p)[i], ib::mod-1)) return 1;
    return io::print(ib::solve(n, F, G)) ? 0 : 1;
}

int main() {
    int T;
    if (!io::read(T, 10000) || T < 1) return 1;
    while (T--) if (solve_case()) return 1;
    return 0;
}
#endif
