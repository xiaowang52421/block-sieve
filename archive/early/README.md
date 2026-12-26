# 块筛卷积研究笔记与复算包

**王祎慜（xiaowang5242）** · 6.3Astra Algorithm Research · [版权与引用](https://github.com/xiaowang52421/block-sieve/blob/2026-12-27.1/COPYRIGHT.md)

[块筛卷积的算术复杂度](../../research/prior/块筛卷积的算术复杂度.pdf) · [固定模数上界与线性判据](../../research/prior/固定模数上界与线性判据.pdf)

> 早期稿件。后续结果见[第二版论文与补编](../../research/)。

本包研究 [OI Wiki 的快速块筛卷积](https://oi-wiki.org/math/number-theory/hyperbola/)。输入是两张独立、任意的前缀表。所有输出都要算，不要求原函数有积性。设 $m=\lfloor\sqrt n\rfloor$，一张表长 $d=2m+O(1)$。本文称 $O(m)$ 为线性。

## 当前结论与适用范围

- 对一般精确形式算术电路，这次推导给出 $((17+\sqrt 2)/3-o(1))d$ 个二元门的下界。这个界仍为线性。是否能消去所有对数，或能否证明普遍的半对数下界，都未解决。
- 原张量的归一化平面谱最大值为 $d(1+o(1))$。直接读这个数无法证出发散的乘子。用算术张量几何处理其他构造仍有空间。
- 在实数或复数域的秩一分解中，若各项三条腿欧氏范数乘积的平均值有常数上界，则需要 $\Omega(m\sqrt{\ln n})$ 项。单个算术门的系数有界不足以保证这个条件。
- 在固定模数、字长 $\Theta(\log n)$ 的确定性 word RAM 下，本次研究提出 $m(\ln n)^{1/4+o(1)}$ 的候选上界。这个版本依赖 [多带整数乘法预印本](https://github.com/openai/math/tree/main/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026) 定理 1.1。只用经典整数乘法时，上界为 $O(m\sqrt{\ln n}\,(\ln\ln n)^{O(1)})$。这两种算法允许整除、位操作和按内容查表。
- 文中的新推导尚待独立复核。实验用于排查有限规模的符号、取整与重排错误，不能代替复杂度证明。代码没有实现按理论预算运行的整套通用短表和图灵机模拟器。

## 从哪里开始阅读

| 目标 | 正文或附篇章节 |
|---|---|
| 确认题意、块质量及商代数 | 正文 1 |
| 复核一般下界 | 正文 2–4、26–29、44 |
| 看算术张量几何为什么止步于线性尺度 | 正文 5–7、10–11、16、24 |
| 看普通秩、边界秩和张量幂的区别 | 正文 8–9、23 |
| 看半对数出现的具体条件 | 正文 12–13、45–48 |
| 核对周康阳论文第 4.3 节以及多网格计数 | 正文 17–21、25、32–39 |
| 看一般域电路的单窗口等价，以及窗口的几何规模 | 正文 40–42、50–52 |
| 看固定模数四分之一指数的推导 | 附篇 W1–W9 |
| 看严格线性的普通 Dirichlet 卷积、外层及重排 | 附篇 W10–W23 |
| 继续攻克线性时间 | 附篇 W24–W28 |

正文和附篇的 PDF 均有书签，首页可点击页码。两份 PDF 的最后一页列出外部来源及各自用途。

## 最值得接着做的一步

记 $R=\lceil\log_2(m+1)\rceil$，$A=\lceil m/\lfloor\sqrt R\rfloor\rceil$。固定模数模型下，附篇 W24 给出一种等价归约。只需为任意两张长度 $A$ 的表求出所有

$$B_t=\sum_{x,y\le A,\; n-W<xyt\le n} f_xg_y,\qquad 1\le t\le A.$$

使用经典乘法可取 $W=mR\lceil\log_2 R\rceil$。采用上述预印本时，可对任一固定正有理数 $\epsilon$ 取 $W=m\lceil R^{1/2+\epsilon}\rceil$。两种规则各自适用于充分大的 $n$。

实现入口为 `code/reduce_to_window.py` 的 `window(n, width, f, g, modulus)` 回调。输入、输出长度均为 $A+1$，第 0 项补零。当前 `reference_window` 的复杂度为 $O(A^2)$。若能在 $O(m)$ 时间求这个窗口，依照归约就能返回全题。直接明列每个局部 $(v,t)$ 的结果会触发正文 42 的写入下界。

附篇 W27–W28 进一步对齐窗口边缘，给出通用的 16 次调用版本。模 998244353 时可用四次单位根把调用数降到 3。这个改进由独立程序 `three_calls.py` 复算，原 `reduce_to_window.py` 保留 256 次版本便于比较。

## 复算

在解压目录的 `code` 中执行以下命令。主 Python 核验只用标准库，建议 Python 3.10 或以上。不要关闭断言。

```powershell
python -B -X utf8 check_all.py
python -B -X utf8 three_calls.py
```

以下是独立的可选核验。第一项需 NumPy。两个 C++ 程序用 g++ 14.2.0 测过，其中一处使用 GCC 的奇偶校验内建函数。Windows 下若动态库不在搜索路径，可保留下方的静态链接选项。Lean 文件只需 Lean 4.36.0 自带的 Std 库。

```powershell
python -B -X utf8 norms.py
g++ -std=c++17 -O3 -static packed_dirichlet.cpp -o packed_dirichlet.exe
./packed_dirichlet.exe
g++ -std=c++17 -O3 -static packet_audit.cpp -o packet_audit.exe
./packet_audit.exe
lean BlockSieve.lean
```

| 文件 | 复核内容 |
|---|---|
| `verify.py` 和 `labels.py` | 3052 组分桶对照、商代数、时间展开、进位和 16230 次单边标签检查 |
| `wedge.py` 和 `support.py` | 234 组有限域外幂消元、切片秩和复用界 |
| `folded.py --large` | 755 组常规整表对照和 10 组较大整表对照，含合数模数 |
| `packed_dirichlet.cpp` 和 `prime_rows.py` | 255 组模 2 实际压位计算、318 组按大素数重排及转置 |
| `outer.py` 和 `window.py` | 80 组外层对照、6000 组归并检查、648 组窗口测试 |
| `reduce_to_window.py` | 集成计算 75 组，59021 个输出，包含带权折回和显式窗口 |
| `packet_audit.cpp` | 最大 $n=10^{14}$ 的短区间约数向量访问计数，未在该规模算整张表 |
| `three_calls.py` | 68 组共调用窗口 204 次，对照 3752 个输出，实际触发了两种符号的端点修复 |
| `norms.py` | 对 95 个规模核对切片核范数，在 13 个规模核对 Fourier 分解，另算窗口展平 |
| `BlockSieve.lean` | 42 个定理声明，涵盖部分离散引理。电路下界与解析估计没有全部形式化 |

`results` 保存本次运行摘要和 CSV 数据。有限测试会选择较小的截断参数，使每个分支都有机会运行。测试得到的时间不应外推为论文上界。

## 文件布局

- 正文和固定模数附篇的 PDF 收录在 [前稿目录](../../research/prior/)。
- `tex/study.tex`、`tex/word.tex` 是可单独编译的完整源文件。使用 Tectonic 或 XeLaTeX，所用字体为 Times New Roman、Arial、Consolas、SimSun 和 Microsoft YaHei。XeLaTeX 应运行两遍以更新交叉引用。
- `code` 存放源码，`results` 存放有限检查记录。没有随包分发可执行文件。
- `SHA256SUMS.txt` 逐个列出归档成员的校验值。
