# 块筛卷积本轮结论

**王祎慜（xiaowang5242）** · 6.3Astra Algorithm Research · [版权与引用](https://github.com/xiaowang52421/block-sieve/blob/2026-12-27.1/COPYRIGHT.md)

2026 年 12 月 26 日

> **后续形式化进展**　第二版主论文的经典四分之一上界与单一算法的消失指数上界已有 [Lean 4 证明](lean/README.md)。[证明对照](lean/PROOF_MAP.md)标明 17 项结论、替代构造和计时范围。此更新不扩展到补编和竞赛代码。

**还没有证明整题严格线性。** 对固定模数的标准字长计算，目前的研究稿支持一个更明确的判断。强制多花一个平方根对数因子的说法，与我们得到的上界矛盾。即使不采用近期预印本的快速界，也可以把对数的主指数压到四分之一。

这里要求两张任意前缀表的全部输出都精确，不假定积性。令 $m=\lfloor\sqrt n\rfloor$，$H=\lceil\log_2(m+1)\rceil$。字长为 $\Theta(\log n)$，每个输入、输出各占一字，计算包括准备表和生成算法的成本。

## 最值得先读的三处

1. [27 页主论文](research/paper/paper.pdf) 第 1、7 节和附录 A.7。给出 $O_{b,\varepsilon}(mH^\varepsilon)$ 以及不需要输入 $\varepsilon$ 的单一算法 $mH^{o(1)}$。额外开销小于任何固定的正对数幂，但还不能取 $\varepsilon=0$。
2. [129 页研究补编](research/supplement/supplement.pdf) 第 40 页起和第 104 页起。严格线性覆盖 $\min(x,y,t)\le2^{\lfloor H^\gamma\rfloor}$ 的全部贡献，其中固定 $\gamma<1/(1+\ln2)$。对更大尺度，两张局部表分别生成和按同一短键精确配对的规则已经确定，缺少足够快的批量重排。第 124 页另列经典路线的显式双对数因子。
3. [独立复核报告](research/paper/source/review.md)。主论文用了 [固定素数基数的 Fourier 上界](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/kernel.tex)，附录给出本题所需特例的核查。短窗口的更强局部结论还用了 [窄矩阵乘法上界](https://github.com/izulin/thinmatmul/blob/f0ff8b1c08585df3914ebe0dfd036a4f5131fe49/main.tex)。这是同一研究任务中的交叉检查，尚未正式同行评议。

原始逐项输出给出 $\Omega(m)$ 下界。对一般形式算术电路，本轮未排除平方根对数损失。补编中逐乘积访问的下界、矩阵刚性与范数限制分别都有适用条件。不能把它们累加成一般算术门数或一般字时间的超线性下界。

## 可直接编译的竞赛程序

[取用 R6.2 源码](research/contest/release/r6p2/AstraHybrid.cpp)　[竞赛复核资料](research/contest/)

模数 $998244353$，$1\le n\le10^{12}$。GNU C++23，x86-64，至少 AVX2、BMI2、LZCNT，不依赖外部库。每组给出 $n$ 与按商值升序排列的两张前缀表，首行是测试组数。

~~~sh
g++ -O2 -std=c++23 -DEVAL -DONLINE_JUDGE -march=native AstraHybrid_R6p2.cpp -o block.exe
~~~

在 AMD Ryzen 7 8845H、MinGW-w64 GCC 14.2.0 上，每个输入按六个版本轮换，各 18 次。以下是完整进程的中位时间，包含读写。

| 输入 | 原 V7 | R6.2 | 时间变化 |
|---|---:|---:|---:|
| $1$ 到 $10000$ 各一次 | 34.550 ms | 28.732 ms | 快 16.84% |
| $10^8$ | 6.801 ms | 6.890 ms | 慢 1.31% |
| $10^{10}$ | 14.202 ms | 13.470 ms | 快 5.16% |
| $10^{11}$ | 37.921 ms | 33.853 ms | 快 10.73% |
| $10^{12}$ | 135.474 ms | 118.623 ms | 快 12.44% |

九组有八组中位数优于 V7。比赛数据默认主要依靠商值复用等实现优化。扩展到可增长字长和精度时的候选界为 $O(\sqrt{n\log n\log\log n})$ 字时间与 $O(\sqrt n)$ 字空间。重型分支用另行强制运行核查，不能据正常入口的用时预测其渐近表现。本机没有测试 Linux 映射分支，没有提交线上评测。

## 核验包

[论文源码和 19 页正文版](research/paper/)　[全部论文、代码、测试和前稿](research/)

论文在 1,954 个输出上逐项核对。主论文 72 条、补编 20 条和 8 条 Lean 局部命题包含辅助引理和重合部分。这些数字记录初次发布时的局部核验，第二版新增的证明及公理检查见[独立复验记录](lean/VERIFICATION.txt)。竞赛单文件另以本机指令和限制到 AVX2、BMI2、LZCNT 两种方式独立编译，两版的 5,319,891 个输出分别与独立参考相同。全套复现步骤见[研究目录](research/README.md)。

首版发布前已从总包解压重跑主论文 Python、Lean、补编 Python、补编两套 Lean 和竞赛独立参考。试验结果与包内记录逐行一致。总包内含 141 个列出散列值的文件，另有一份清单。[初次发布的 12 月 26 日研究总包](https://github.com/xiaowang52421/block-sieve/releases/tag/2026-12-27)（block-sieve-all-20261226.zip）的 SHA-256 为 `b087adb88db1126a1f9c7cd71ef7ea722034b84557ec0c04ab645ea8f0232798`。

[下载署名版和对应的校验清单](https://github.com/xiaowang52421/block-sieve/releases/tag/2026-12-27.1)。署名版更新了 PDF、LaTeX 源码、引用信息与配套说明，沿用原有算法和实验数据。
