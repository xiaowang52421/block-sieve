# 块筛卷积研究与复核包

**王祎慜（xiaowang5242）** · 6.3Astra Algorithm Research · [版权与引用](https://github.com/xiaowang52421/block-sieve/blob/2026-12-27.1/COPYRIGHT.md)

2026 年 12 月 26 日，六小时研究轮次。本文讨论从两张任意商值前缀表精确求出整张卷积表。本次署名版保留原稿日期和核验记录。

## 先看结论

记 \(m=\lfloor\sqrt n\rfloor\)，\(H=\lceil\log_2(m+1)\rceil\)，一张商值表长 \(2m+O(1)\)。

- 在模数固定、字宽 \(\Theta(\log n)\)、每项一字、所有预处理计费的 word RAM 上，主论文得到单一确定性程序的候选上界 \(mH^{o(1)}\)。对每个固定 \(\varepsilon>0\) 都有 \(O_{b,\varepsilon}(mH^\varepsilon)\)。该论证采用固定素数基数的快速 Fourier 上界，附录重推所需局部环情形。
- 不使用近期快速 Fourier 或窄矩阵乘法预印本的上界，仅依靠逐轴剪切、经典多项式运算和引用的素数轴估计，论文第 7 节得到 \(O_b(mH^{1/4}(\log H)^{O(1)})\)。补编 AA 章把双对数部分在 AA1 写成 \(\ell^{9/4}(1+\ln\ell)^2\)，并在 AA12 进一步收到 \(\ell^2(1+\ln\ell)^{3/4}\)，其中 \(\ell=1+\lceil\log_2 H\rceil\)，局部乘法使用 Harvey–van der Hoeven 的准线性多带上界。这条较弱结果也足以排除这个模型下的 \(\Omega(mH^{1/2})\) 下界。
- 整题严格 \(O(m)\) 仍未证明。逐个输出给 \(\Omega(m)\)。前两条上界没有排除例如 \(m\log H\) 的增长。形式算术门模型没有字内批处理，不能直接套用这些上界。
- 补编 M1–P4 在指定窄矩阵与 Fourier 上界下严格线性处理 \(\min(x,y,t)\le2^{\lfloor H^\gamma\rfloor}\) 的全部贡献，\(\gamma<1/(1+\ln2)\approx0.590616\) 固定。另一个数 \(1/\ln3\approx0.910239\) 只来自候选项数量。它不表示任意输入的线性算法覆盖到了这一指数。
- 补编 W–Y 把两端对齐归结为短键排序。已经证明稳定次序能精确配对，还没有证明所需的排序时间。即使对每个固定 \(\gamma<1\) 解决这一问题，仍要补上 \(\gamma\) 趋于 1 时的统一界。

## 从哪里开始

| 文件 | 用途 |
|---|---|
| [主论文](paper/paper.pdf) | 第 1 节列出模型和结果。第 3 节是多尺度剪切。第 7 节给出平衡后的四分之一幂。附录 A.7 说明怎样不输入 \(\epsilon\)。 |
| [简版](paper/short.pdf) | 19 页，仅正文与文献，适合先看主要思路。 |
| [独立复核](paper/source/review.md) | 来源版本、薄弱点、修订内容、有限实验证据和未覆盖范围。 |
| [研究补编](supplement/supplement.pdf) | 第 2 页是阅读路线。看算法先读 M1；看下界先读 K1、L8、V1；看剩余问题先读 W7、Y1。 |
| [补编复核](supplement/review/extension_review.md) | 短窗口与传送步骤的另一份核算。 |
| [两端对齐](supplement/review/order_merge.md) | 候选充要条件、稳定排序和还原时的精确成本。 |
| [竞赛程序](contest/release/r6p2/AstraHybrid.cpp) | 自包含 GNU C++23 源码，适用于固定模数 998244353、\(1\le n\le10^{12}\)。 |
| [竞赛核验](contest/release/r6p2/核验说明.md) | 972 次计时、重型分支与输入输出极值。 |
| [竞赛证明](contest/release/r6p2/算法与证明.md) | 将字长、精度和数组大小相应扩展时，候选界为 \(O(\sqrt{n\log n\log\log n})\) 时间、\(O(\sqrt n)\) 字空间。 |
| prior/ | 前两轮及本轮阶段稿，便于核对被引用的定义与推导。最新结论以前述论文和补编为准。 |

## 竞赛部分

在同一台 Ryzen 7 8845H 上，六个版本对九组输入各做 18 轮轮换。\(n=10^{12}\) 时，原 V7 的进程中位时间为 135.474 ms，R6.2 为 118.623 ms，降低 12.44%。九组中八组优于 V7，\(10^8\) 一组慢 0.089 ms。比赛上限内的主要改进来自合并商值定位、布置数组和输入输出。渐近算法中的重型路径通过另行强制启动核验。以上时间不能预测线上名次。

x86-64 处理器至少需要 AVX2、BMI2 和 LZCNT。单文件不需外部库。示例编译命令在 [竞赛说明](contest/release/r6p2/README.md)，Windows 上若需静态链接可加 -static。

## 如何重跑

在解压目录运行。主论文检查只用 Python 标准库，补编数据检查和独立竞赛检查还需要 NumPy。Python 保留断言。Lean 使用 4.36.0 及 Std 库，无需 Mathlib。最后一行单独编译封版 C++ 并与独立参考对照。

~~~text
python -B -X utf8 verify_files.py
python -B -X utf8 paper/source/verify.py
python -B -X utf8 paper/source/audit_lean.py
python -B -X utf8 supplement/checks/run_checks.py
lean -DwarningAsError=true supplement/checks/WindowLocal.lean
lean -DwarningAsError=true supplement/checks/OrderChecks.lean
python -B -X utf8 supplement/checks/independent_contest.py contest/release/r6p2/AstraHybrid.cpp
~~~

主论文 72 条 Lean 局部命题、补编两套共 28 条局部命题，均包含辅助引理，部分问题有重合。它们没有覆盖全部数论估计、外部定理、总时间或整个实现。主论文在 1,954 个商值输出上独立检查。补编的核验范围见末尾的有限核验、交叉核查及局部形式验证章节及 checks.txt。独立竞赛检查另有 5,319,891 个输出。Python 参考只检验数学和传送等式，不实例化所有巨大的渐近模板。

## 文件与版本

- 竞赛完整复核步骤保留在 [contest/README.md](contest/README.md)。所有计时原始数据均保留。
- 论文与补编分别以 paper/source/paper.tex 和 supplement/supplement.tex 为编译入口。补编为单个完整的 LaTeX 文件。需 Windows 上的中文字体，使用 Tectonic 或 XeLaTeX 两遍。
- SHA256SUMS.txt 列出包内每个文件的 SHA-256 值，清单自身除外。
- 已独立核查有限数据、局部 Lean 命题和若干费用估计。研究稿尚未经过外部同行评议，未对完整渐近证明做端到端形式化。
