# 块筛卷积的新实现：一种无需 NTT、实测快于 OI Wiki 参考实现 30～44 倍的整数算法

**6.3Astra Algorithm Research**  
研究署名 **6.3Astra**　｜　研究发起与项目主持 **王祎慜（xiaowang5242）**

人机协作研究 · 块筛卷积的算术复杂度与高性能实现 · [版权与引用](https://github.com/xiaowang52421/block-sieve/blob/2026-12-27.1/COPYRIGHT.md)

在 $n=10^{10}$ 时，OI Wiki 参考实现配合 AtCoder Library 的卷积函数，用了 565.81 毫秒。我们的纯整数实现用了 12.87 毫秒。两个程序计算了同一张表，199,999 个有效输出逐项一致。

有意思的地方在于，实测更快的这一版，渐进复杂度反而更高。下面从三元组的对称性出发，解释怎样把一次枚举用在三个查询上，以及为什么倒着算能省下大块内存。

给定两个任意数论函数在所有整除分块右端点上的前缀和，求它们的狄利克雷卷积在同一组端点上的前缀和。模板沿用 IntegerBlock 的有序三元组枚举。优化集中在按右端点倒序分块、复用输出数组，以及用整数乘法的高半部分求商。

- 时间为 $\Theta(n^{2/3})$，空间为 $O(\sqrt n)$。主要基线是 OI Wiki 的快速块筛卷积参考实现。
- 适用范围为 $1\le n\le10^{14}$，$2\le M\le10^9+7$，模数可以是合数。无需积性、模逆元或浮点数。
- 使用 64 位 GNU C++17 或更新版本，需要编译器支持 `__int128`。默认模数为 998244353。

## 主要对照实验 · OI Wiki 快速块筛卷积

**同一问题，两条算法路线。** [OI Wiki 的快速块筛卷积](https://oi-wiki.org/math/number-theory/hyperbola/#快速块筛卷积)给出的时间上界为 $O(\sqrt n\log^2 n)$，使用对数分桶、普通卷积及短区间纠错。本文的整数模板保留 $\Theta(n^{2/3})$ 枚举，在下列九个测试点上，用时为参考实现的约 1/30 到 1/44。Wiki 的渐进上界更优，倍数只描述本次实现及硬件上的中位数。

四个版本都从任意两张块筛前缀表出发，计算全部商值端点上的精确答案，模数统一为 998244353。对照程序使用同一编译单元、同一线程、同一对输入。运行平台为 AMD Ryzen 7 8845H、Windows x86-64、MinGW-w64 GCC 14.2.0，参数为 `-std=gnu++23 -O3 -march=native -DNDEBUG`。

| 实现 | 计算方法与归属 |
| --- | --- |
| OI Wiki + ACL | 周康阳算法的网页参考代码。保留整个参考代码块，外接埃氏筛与 [AtCoder Library v1.6](https://github.com/atcoder/ac-library/tree/v1.6) 的 `convolution<998244353>` |
| BlockConv | 本项目的对数分桶版本。使用循环 NTT 和有序三元组校正 |
| IntegerBlock | 本项目的原始整数实现。对称枚举、前缀求和与区间差分 |
| IntegerBlockFast | 本文的整型优化版。按右端点倒序分块，复用输出表，以乘法高位精确求商 |

### 四版本时间中位数（毫秒）

| $n$ | OI Wiki + ACL | BlockConv | IntegerBlock | IntegerBlockFast | Wiki 用时 ÷ 新版用时 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $10^{5}$ | 0.569 | 0.079 | 0.030 | 0.016 | **36.62×** |
| $10^{6}$ | 1.847 | 0.274 | 0.094 | 0.061 | **30.22×** |
| $10^{7}$ | 7.582 | 1.155 | 0.327 | 0.201 | **37.78×** |
| $10^{8}$ | 31.527 | 3.805 | 1.348 | 0.759 | **41.52×** |
| $10^{9}$ | 127.810 | 14.941 | 5.944 | 3.078 | **41.52×** |
| $10^{10}$ | 565.808 | 102.226 | 28.735 | 12.869 | **43.97×** |
| $3\times10^{10}$ | 924.312 | 135.012 | 61.987 | 26.360 | **35.06×** |
| $3.1\times10^{10}$ | 1100.708 | 199.787 | 66.684 | 27.724 | **39.70×** |
| $10^{11}-1$ | 2053.240 | 315.788 | 165.082 | 62.817 | **32.69×** |

程序先在计时区外准备两种输入布局。各实现所需的内部分配、建表、卷积、筛法、修正与返回结果都计时，格式转换与输出一致性检查在计时区外。每点四轮，每轮按 `mt19937(712367 + 轮号 - 1)` 换输入（从下标 1 开始，每次依次生成 `F[i]` 和 `G[i]`，分别对 998244353 取余），并循环移动执行顺序，让每个版本在每个次序各跑一次。每轮逐项比较所有输出。中位数取中间两项均值，倍数在显示舍入前计算。

参考代码的断言要求 $3<n<10^{11}$，对照程序显式检查范围。另做 1,051 个规模的四方全表比较，覆盖 $4$ 至 $1000$ 及若干 $k^2$、$k(k+1)$ 的邻域。全部一致。有限样本不能确定更大范围内的性能交叉点。

### 差异来自哪里

- **分桶长度会跨越 NTT 档位。** $n$ 从 300 亿增至 310 亿时，参考卷积补齐长度从 $2^{22}$ 变为 $2^{23}$，ACL 调用中位数从 181.08 ms 增至 366.56 ms。此时整数版从 26.36 ms 增至 27.72 ms。
- **只替换卷积库能省多少时间？** 在 $n=10^{11}-1$ 时，ACL 调用中位数为 421.52 ms。按每一轮先扣除 ACL 调用时间，再取中位数，参考实现的其余部分仍为 1,632.19 ms，包含大下标处理、对数分桶、分解及枚举纠错等。这里未进一步拆分各项。
- **区分算法路线和工程改进。** 同一规模下，原始整数版为 165.08 ms，优化后为 62.82 ms。两者之比约 2.63 倍。表中的 32.69 倍比较的是 OI Wiki + ACL 与最终模板，包含路线选择和工程实现两方面差异。

## 一分钟上手

直接编译 `IntegerBlockFast.cpp` 即可从标准输入读入。也可以把文件放在程序旁边，在主程序中写

```cpp
#define IB_NO_MAIN
#include "IntegerBlockFast.cpp"

int main() {
    long long n = 10;
    ib::Table D(n);
    ib::V F(D.d + 1), G(D.d + 1);
    for (int i = 1; i <= D.d; ++i)
        F[i] = G[i] = int(D.value(i) % ib::mod); // f(x) = g(x) = 1
    auto H = ib::solve(n, F, G);
    auto H12 = ib::solve<12>(n, F, G); // 本例前缀值都小于 12
    std::cout << H[D.index(10)] << ' ' << H12[D.d] << '\n'; // 27 3
}
```

令 $m=\lfloor\sqrt n\rfloor$，$r=\lfloor n/(m+1)\rfloor$，$d=m+r$。把所有不同的 $\lfloor n/i\rfloor$ 递增排列成 $s_1,\ldots,s_d$。下标从 1 开始，$s_0=0$。

- `D.d` 给出表长，`D.value(i)` 返回 $s_i$，`D.index(x)` 要求 $x$ 已经在表中。
- `F,G,H` 长度都是 $d+1$，第 0 项为 0。$F_i=\sum_{x\le s_i}f(x)\bmod M$，$G_i$ 同理。请将输入规范到 $[0,M)$，换模时需要按新模数准备前缀表。
- $H_i=\sum_{xy\le s_i}f(x)g(y)\bmod M$。接口只读两张输入表，返回一张新表。
- 独立程序依次读入 $n$、$F_1\ldots F_d$、$G_1\ldots G_d$。输出 $H_1\ldots H_d$。独立提交时可改文件顶部的 `ib::mod`。

例如 $n=10$ 且 $f=g=1$，输入为

```text
10
1 2 3 5 10
1 2 3 5 10
```

输出为

```text
1 3 5 10 27
```

## 从两张前缀表到三元组

对 $1\le x\le n$，分块右端点是 $\rho(x)=\lfloor n/\lfloor n/x\rfloor\rfloor$。同一块内 $\lfloor n/x\rfloor$ 恒定，所以固定正整数 $y,t$ 时

$$
xyt\le n\iff yt\le\lfloor n/x\rfloor
\iff \rho(x)yt\le n.
$$

先替换 $x$，再替换 $y$，块内所有权值便可以集中到右端点。对表中端点 $s_i$ 有 $\lfloor n/s_i\rfloor=s_{d+1-i}$，因为这个映射在端点集合上单调递减且是对合。于是查询坐标取值 $s_t$ 时，答案写入 $H_{d+1-t}$。

记 $P_i=(F_i,G_i)$，$w_i=P_i-P_{i-1}$，定义

$$
B(u,v)=u_fv_g+u_gv_f,\qquad Q(u)=u_fu_g.
$$

对三个坐标的**值**排序为 $a\le b\le c$。由于 $ab^2\le n$，必有 $a\le h=\lfloor\sqrt[3]n\rfloor$ 和 $b\le m$。所以 $a,b$ 也是各自的表下标。固定

$$
1\le a\le h,\qquad a\le b\le e_a=\left\lfloor\sqrt{\lfloor n/a\rfloor}\right\rfloor,
\qquad s_j=\lfloor n/(ab)\rfloor,
$$

则 $c$ 在表中的下标恰好落在 $[b,j]$。下面按查询坐标的取值从小到大分三类，若值相等，优先归入前一类。推导中的减法只用环运算。

### 1. 查询取最小值 a

固定 $a$，其余两条输入坐标都至少为 $a$，且其中至少一条不超过 $e_a$。分别枚举其中一条在 $[a,e_a]$，再减掉两条都在这个方形中的重复部分，得到

$$
\sum_{b=a}^{e_a}B(w_b,P_j-P_{a-1})-Q(P_{e_a}-P_{a-1})
=\sum_{b=a}^{e_a}B(w_b,P_j)-Q(P_{e_a})+Q(P_{a-1}).
$$

常数项只在 $b=a$ 的那一块加一次。这也是模板里 `s` 的初值来源。

### 2. 查询取中间值 b，要求 a 小于 b

当 $a<b$ 时，另一个输入坐标可以取 $[b,j]$ 上任意端点，贡献为 $B(w_a,P_j-P_{b-1})$。主循环只加 $B(w_a,P_j)$。固定 $b$，令

$$
p=\min(b-1,\lfloor n/b^2\rfloor).
$$

所有合法的 $a<b$ 正好是 $1,\ldots,p$，所以最后一次性扣掉 $B(P_p,P_{b-1})$。这一步把下界处理从每对一次减到了每个下标一次。

### 3. 查询取最大值 c，要求 c 大于 b

查询下标区间为 $(b,j]$。若 $a<b$，权值为 $B(w_a,w_b)$。若 $a=b$，权值为 $Q(w_b)$。向右端点 $j$ 加一次权值，倒序扫描到 $b$ 时将其扣掉，再写出当前查询。固定 $b$ 时，所有需要扣除的权值合计

$$
B(w_b,P_p)+[b\le h]Q(w_b).
$$

特别地，$j=b$ 时加减在同一点抵消。$a=b=c$ 只归入第一类，$a<b=c$ 只在第二类计算查询 $b$。因此等号处也没有重复贡献。

## 为什么按 j 倒序分块

逐行枚举时，商值下标 $j$ 跳动很大。把 $j$ 分成不跨越 $m$ 的连续区间 $[L,R]$，每一块只缓存相应的前缀对与右端点增量。对应的乘积范围 $[\ell,u]$ 为

| 块的位置 | $\ell$ | $u$ |
| --- | ---: | ---: |
| $R\le m$ | $\lfloor n/(R+1)\rfloor+1$ | $\lfloor n/L\rfloor$ |
| $L>m$ | $d+1-R$ | $d+1-L$ |

固定 $a$ 后，$b$ 的循环范围就是 $[a,e_a]\cap[\lceil\ell/a\rceil,\lfloor u/a\rfloor]$。再用 $a^2\le ab\le u$ 和 $b\le j\le R$ 剪掉不可能的行。不同块的乘积范围互斥，所有合法数对恰好访问一次。

**输出数组可以暂存中间项。** 任何一对对前两类的贡献只会写到 $a,b\le j$。按 $j$ 从大到小处理完整块后，块内所有点的前两类贡献都已收齐，后面的块再也不会访问这些点。因此较大下标的中间项可以直接累加在 $H_{d+1-b}$，出块时覆盖成最终答案。小下标用宽累加器，第三类的区间更新跨块只需一个运行和。

## 整数求商和范围

当 $j>m$ 时直接算 $j=d+1-ab$。当 $j\le m$，热循环设 $U=\lfloor n/a\rfloor$，$2\le b\le2^{19}$，预先算好 $I_b=\lceil 2^{64}/b\rceil$。有

$$
0\le \frac{UI_b}{2^{64}}-\frac Ub < \frac{U}{2^{64}} < \frac1b,
$$

最后一步使用 $Ub < (m+1)b^2\le 10000001\cdot 2^{38}<2^{64}$。$U/b$ 距下一个更大的整数至少为 $1/b$，故 128 位乘积右移 64 位精确给出商。$b=1$ 走对角分支。超过预计算范围的下标直接整除。扩大 $n$ 或倒数表上限时应重新核验这个界。

单个交叉项最多为 $2(M-1)^2$，64 位足够。累计量使用有符号 128 位。即使用 $hm$ 粗估总数对，也小于 $4.65\times10^{11}$，连同扣除项在内远小于 $2^{127}$。根号采用整数 Newton 迭代，各行末列用单调指针预处理。

## 复杂度

内层访问的数对数为

$$
\sum_{a=1}^{h}(e_a-a+1)=\tfrac32 n^{2/3}+O(\sqrt n).
$$

这是对 $\sum_{a\le h}a^{-1/2}=2\sqrt h+O(1)$ 代入求和的结果。块长 $B=\min(m,\max(16384,\lfloor\sqrt m\rfloor))$，每块至多检查 $h$ 行，额外工作 $O((1+m/B)h)=O(n^{7/12})$。预处理和出块扫描合计 $O(\sqrt n)$。总时间 $\Theta(n^{2/3})$，总空间 $O(\sqrt n)$。

在 $n=10^{14}$、`sizeof(Row)=32`、`sizeof(Pair)=8` 的 64 位环境下，三张整型表合计 240,000,000 字节。小下标行表、末列和两个块缓冲另占 17,356,128 字节。合计约 **245.43 MiB**，未含分配器、运行库、标准输入输出和调用方额外副本。256 MiB 限制下要留意这些开销。

## 补充实验 · 两个整数版至 $10^{14}$

这一组独立计时沿用前面的硬件与编译参数。每个规模以 `mt19937(712367)` 生成两张前缀表，元素交替从随机数流中取值并对 998244353 取余。三轮输入相同，奇数轮原版先运行，偶数轮优化版先运行。

下表为各自三轮的中位数，加速比用未舍入的两个中位数相除。计时从调用 `solve` 到返回向量，含内部内存分配与计算，不含生成输入、文件读写、结果比较和摘要。每轮都逐项比较两张完整结果表。

| $n$ | 原版（秒） | 优化版（秒） | 加速比 |
| ---: | ---: | ---: | ---: |
| $10^{8}$ | 0.001518 | 0.000853 | 1.78× |
| $10^{9}$ | 0.007043 | 0.004996 | 1.41× |
| $10^{10}$ | 0.038840 | 0.016855 | 2.30× |
| $10^{11}$ | 0.192014 | 0.071233 | 2.70× |
| $10^{12}$ | 0.872690 | 0.272780 | 3.20× |
| $10^{13}$ | 4.968062 | 1.249850 | 3.97× |
| $10^{14}$ | 26.779807 | 6.050092 | 4.43× |

最大规模含 19,999,999 个有效输出。单独运行优化版的基准程序时，Windows 进程峰值工作集观测值为 249.75 MiB。运行双版本对比需要额外保存第一份结果和原版工作数组，内存需求更高。不同处理器、编译选项和后台负载会影响结果，尤其是毫秒级样本。

独立校验程序共做 6,012 组全表检查。前 6,000 组从逐点函数开始，直接枚举 $ij\le n$ 并求前缀和。另 12 组从任意前缀表开始，用独立的双曲线分拆逐项检查，覆盖块边界、完全平方数及大下标暂存分支。测试模数包括 2、12、998244353、1000000000、1000000007。另做 100 万组整数开方与倒数乘法检查。

算法沿用原版的三元组分解，本文报告该实现的常数和内存改进。补充实验与主表使用不同运行轮次，计时可能略有波动。

## 完整代码

以下代码可以单独提交，也可以定义 `IB_NO_MAIN` 后引用。

```cpp
// 6.3Astra Algorithm Research | Project lead: xiaowang5242 | AI-assisted research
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

int main() {
    long long n;
    if (!io::read(n, ib::max_n) || n < 1) return 1;
    int d = ib::Table(n).d;
    ib::V F(d+1), G(d+1);
    for (auto* p : {&F, &G})
        for (int i = 1; i <= d; ++i)
            if (!io::read((*p)[i], ib::mod-1)) return 1;
    return io::print(ib::solve(n, F, G)) ? 0 : 1;
}
#endif
```

## 研究分工与 AI 使用说明

6.3Astra 是本项目的研究署名。xiaowang5242 提出研究问题，确定性能目标、对照对象和发布范围。研究过程中使用了 Codex 与 ChatGPT，AI 参与三元组分解的推导、原始版本与优化版本的代码实现、证明整理、对拍、性能测试和本文写作。文中实验数据来自实际运行。OI Wiki 参考实现和 AtCoder Library 分别归原项目贡献者所有。
