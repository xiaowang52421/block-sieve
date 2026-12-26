# 块筛卷积精确线性研究 · 阶段包

**王祎慜（xiaowang5242）** · 6.3Astra Algorithm Research · [版权与引用](https://github.com/xiaowang52421/block-sieve/blob/2026-12-27.1/COPYRIGHT.md)

[块筛卷积精确线性研究 · 阶段报告](../../research/prior/块筛卷积精确线性研究_阶段报告.pdf)

> 早期稿件。后续结果见[第二版论文与补编](../../research/)。

2026 年 12 月 26 日阶段记录。

先看报告第 1–3 页。F 章为整题候选上界，G 章为宽字与标准字长下的剩余子问题。A–C 章为异质张量乘积和长输出几何，D–E 章处理最小下标很小的范围。推导依赖近期预印本，不代表已获独立同行复核。标准字长严格 O(√n) 仍未证明。证明使用的旧 W14–W22 见[固定模数上界与线性判据](../../research/prior/固定模数上界与线性判据.pdf)。

## 有限核验

code 目录需要 Python 3.10 或更高版本，rare.py 需要 NumPy。在该目录逐一运行下列命令。

    python -B rare.py
    python -B mantissa.py
    python -B mixed.py
    python -B rough.py
    python -B edge.py
    lean ConeChecks.lean

使用 Lean 4.36.0 和自带 Std。Lean 仅含 12 个局部引理。rare.py 检查正常路径、提前停止、多个段长和插值转置。mantissa.py 直接执行小变换，检查混合进制、谱域阈值、转置与修正。mixed.py 检查整数卷积和小环上的变换。rough.py 与 edge.py 对照短窗口。folded.py、labels.py 沿用上轮。未实现 F 章全部渐近电路生成器。

## 竞赛研究

contest/r2 是本阶段最后有校验清单的单文件、配套说明和 V7 对照数据。contest/r1 为较早的对照。两组计时的 Windows 输入输出设置不同，只能分别与同一目录下的参照比较。R2 基线在 CSV 中名为 normalized，R1 为 previous。模 998244353，GNU C++23，x86-64，需 AVX2、BMI2、LZCNT。参考编译命令如下。

    g++ -O2 -std=c++23 -DEVAL -DONLINE_JUDGE -march=native AstraHybrid.cpp -o run

Windows 本地计时另加 -static。当前竞赛版本见 [R6.2](../../research/contest/release/r6p2/)。相应题面及 V7 链接、命中分支和适用范围见算法与证明.md。请勿将本机计时与线上时间直接换算。

tex/checkpoint.tex 是合并的报告源文件，使用 XeLaTeX 或 Tectonic 编译，需宋体及微软雅黑。
