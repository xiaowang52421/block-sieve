# 块筛卷积 · Block-Sieve Convolution

**王祎慜（xiaowang5242）** · 6.3Astra Algorithm Research

[版权与授权](COPYRIGHT.md) · [引用本项目](CITATION.cff) · [论文与程序的 BibTeX](CITATION.bib)

给定两个数论函数在所有不同的 $\lfloor n/i\rfloor$ 处的前缀和，怎样求出它们的**狄利克雷卷积在同一组位置的全部前缀和**？这里允许两张输入表任意取值，无需假设函数有积性。

[整数模板](integer/IntegerBlockFast.cpp) · [R6.2 竞赛单文件](research/contest/release/r6p2/AstraHybrid.cpp) · [第二版论文](research/paper/paper.pdf) · [Lean 4 证明](lean/README.md) · [研究补编](research/supplement/supplement.pdf) · [分包下载](https://github.com/xiaowang52421/block-sieve/releases)

## 选用代码

| 用途 | 源码 | 输入与环境 |
|---|---|---|
| 通用整数模板，支持合数模数 | [IntegerBlockFast](integer/IntegerBlockFast.cpp) | 一组数据，$1\le n\le 10^{14}$，64 位 GNU C++17，支持 `__int128` |
| 用整数模板读取多组数据 | [Library Checker 版](integer/library-checker/IntegerBlockFast-LibraryChecker.cpp) | 首行给出组数 $T$，默认模数 $998244353$ |
| 针对 [Library Checker 原题](https://judge.yosupo.jp/problem/dirichlet_convolution_and_prefix_sums) 优化 | [AstraHybrid R6.2](research/contest/release/r6p2/) | 按原题多测格式，$n\le 10^{12}$，模数 $998244353$，GNU C++23，x86-64，AVX2、BMI2、LZCNT |

### 试算一组数据

以下命令从仓库根目录运行。整数模板的第一行直接读入 $n$。将所有商值去重后升序排列，接下来两行分别给出两张前缀表。默认模数为 $998244353$，可以在源码中修改。

```sh
g++ -std=gnu++17 -O2 integer/IntegerBlockFast.cpp -o block
./block
```

当 $n=10$ 时，商值依次为 $1,2,3,5,10$。两个函数都恒等于 1，输入为

```text
10
1 2 3 5 10
1 2 3 5 10
```

对每个商值 $q$，答案恰好是满足 $xy\le q$ 的正整数对的数量。因此输出为

```text
1 3 5 10 27
```

使用 R6.2 时，在样例最前面另加一行 `1` 表示测试组数。详见[编译与输入说明](research/contest/release/r6p2/README.md)。

## 读算法和实验

- [整数分块与三元组枚举](articles/IntegerBlockFast-Luogu.md)解释怎样复用一次枚举，附完整代码。[测试方法和原始数据](integer/)列出了与 OI Wiki 参考实现等程序的同机对照。
- [七对贡献，四次查表](articles/AstraHybrid-Luogu.md)从一个小例子推导 $a,2a,4a$ 三行共享商值的条件。[计数程序](articles/count.cpp)可复算表格，统计的是逻辑查表次数。
- [R6.2 算法与证明](research/contest/release/r6p2/算法与证明.md)介绍混合算法。[竞赛核验](research/contest/release/r6p2/核验说明.md)区分默认路径、强制启用的分支和计时条件。[早期 AVX2 版本](integer/library-checker/)也保留在仓库中。

## 研究进展

一张表约有 $2\sqrt n$ 项。**严格的 $O(\sqrt n)$ 时间上界仍然未知。** [第二版的 Lean 4 工程](lean/README.md)证明了固定模数、字长为 $\Theta(\log(n+2))$ 时的两个确定性精确上界。

- 经典路线为 $O_b(\sqrt n\,(\log n)^{1/4}(1+\log\log n)^k)$，其中 $k$ 固定。
- 快速路线由一个不接收 $\varepsilon$ 的有限程序达到 $\sqrt n\,(\log n)^{o(1)}$。这包括论文用到的固定基数 Fourier 构造、表和电路的生成以及精确补漏。

两条路线都对所有合法输入证明了停机和结果正确性，并在形式化的 word RAM 上按最坏停机步数计时。证明采用了若干与原文不同的构造，详见[逐项对照](lean/PROOF_MAP.md)。论文尚未经过外部同行评议。R6.2 使用另一套算法，其实测结果只反映相应实现和测试环境。

| 想了解的内容 | 阅读入口 |
|---|---|
| [结论与材料索引](overview.md) | [19 页正文](research/paper/short.pdf) · [27 页完整版](research/paper/paper.pdf) · [审查记录](research/paper/source/review.md) |
| 完整版的 17 项数学及算法结论 | [主要定理](lean/BSV2/PaperBounds.lean) · [升序输入](lean/BSV2/AscendingBounds.lean) · [证明对照](lean/PROOF_MAP.md) · [核验记录](lean/VERIFICATION.txt) |
| 短窗口、批量读取和未解决的重排问题 | [129 页补编](research/supplement/supplement.pdf) · [两端对齐](research/supplement/review/order_merge.md) |
| 早期的算术电路与固定模数结果 | [算术复杂度](research/prior/块筛卷积的算术复杂度.pdf) · [线性判据](research/prior/固定模数上界与线性判据.pdf) · [源码与复算](archive/early/) |
| 卷积张量与受限计算模型 | [张量研究](research/prior/块筛卷积张量的进一步研究.pdf) · [源码与复算](archive/tensor/) |
| 从短窗口到第二版的推导过程 | [阶段报告](research/prior/块筛卷积精确线性研究_阶段报告.pdf) · [源码与复算](archive/stage/) |

### 如何复核

在未改动的仓库中，从根目录执行以下命令。主论文的有限检查只用 Python 标准库，整数版检查使用 GNU C++17。

```sh
python -B -X utf8 research/verify_files.py
python -B -X utf8 research/paper/source/verify.py
g++ -std=gnu++17 -O2 -D_GLIBCXX_ASSERTIONS integer/check.cpp -o check
./check
```

第一条命令会核对 `research/` 的文件名和内容，请将编译产物放在该目录之外。[完整复现说明](research/README.md)包含补编、Lean 局部证明和 R6.2 独立对照的命令，执行时先进入 `research/`。历史核验包保留原内容。

第二版的整体证明单独放在 [lean/](lean/README.md)。使用 Lean 4.36.0 与 Python 3.11 或更高版本，按[完整说明](lean/VERIFY.md)从空目录重编并复查公理依赖。

```sh
cd lean
python -B fetch_cache.py
lake env python -B -u check.py --locked --jobs 1 --examples
```

## 署名和来源

项目由 **王祎慜（xiaowang5242）** 发起，沿用 **6.3Astra Algorithm Research** 研究署名。使用了 ChatGPT 和 Codex 辅助推导、编程、核验和撰写。R6.2 在 [V7](https://judge.yosupo.jp/submission/427343) 基础上发展，历版贡献及参考来源见源码文件头。对照实验所用的 [OI Wiki](https://oi-wiki.org/math/number-theory/hyperbola/) 与 [AtCoder Library](https://github.com/atcoder/ac-library/tree/v1.6) 由各自项目维护。

© 2026 王祎慜（xiaowang5242）。对本人依法享有著作权的原创内容保留全部权利。引用、转载和申请授权请参阅[版权与引用说明](COPYRIGHT.md)。
