# 固定模数下块筛卷积的近线性字时间算法（第二版） · Lean 4

**王祎慜（xiaowang5242）** · 6.3Astra Algorithm Research

[论文全文](../research/paper/paper.pdf) · [论文到证明的对照表](PROOF_MAP.md) · [主定理的实际依赖](DEPENDENCIES.md) · [按模块检索定理](index/README.md) · [从空目录复验](VERIFY.md) · [第三方来源与改动](vendor/Licenses/README.md) · [版权与引用](../COPYRIGHT.md)

给定 $n$ 和固定的模数 $b\ge 2$，输入是两张表，商值集合为

$$
\mathcal D_n=\{\lfloor n/i\rfloor:1\le i\le n\}.
$$

表中存放前缀和 $F(q),G(q)\in\mathbb Z/b\mathbb Z$。算法只读这两张表，输出全部

$$
C(q)=\sum_{ij\le q} f(i)g(j),\qquad q\in\mathcal D_n.
$$

表值可以任意给定。每一对表都能由某对函数实现，所有实现给出的答案相同。证明不要求函数有积性，也不需要查询商值集合以外的函数值。

## 两个时间上界

记 $m=\lfloor\sqrt n\rfloor$，$H=\lceil\log_2(m+1)\rceil$，$\ell=1+\lceil\log_2 H\rceil$。计时从装有 $n$ 和输入表的合法初态开始，到最后一条指令执行完毕为止。时间取所有合法初态上可达到的最大值。

| 结论 | Lean 入口（升序版在 `BSV2.RAM.Ascending`，其余在 `BSV2.Paper`） | 量词和依赖 |
|---|---|---|
| 经典上界 $O_b(mH^{1/4}\ell^k)$ | [`quarter`](BSV2/PaperBounds.lean#L17) · [`quarter_rom`](BSV2/PaperExecution.lean#L11) · [升序版](BSV2/AscendingBounds.lean#L11) | 每个固定 $b$ 有一个固定程序、固定字长常数和固定 $k$。本路线使用逐轴剪切。 |
| 单一算法 $mH^{o(1)}$ | [`single`](BSV2/PaperBounds.lean#L28) · [`single_rom`](BSV2/PaperExecution.lean#L24) · [升序版](BSV2/AscendingBounds.lean#L23) | 同一个程序自行选取 $j(n)\to\infty$。存在固定 $k$，实际时间为 $O_b(mH^{1/(2j(n))}\ell^k)$。 |
| 对所有 $\varepsilon>0$ 的上界 $O_{b,\varepsilon}(mH^\varepsilon)$ | [`main`](BSV2/PaperBounds.lean#L45) · [升序版](BSV2/AscendingBounds.lean#L39) | 先固定程序，再量化 $\varepsilon$。程序不接收精度参数。 |

[`NearLinear`](BSV2/PaperDecay.lean#L11) 同时给出两种记法。对每个固定 $\varepsilon>0$，时间是 $o(mH^\varepsilon)$，也是 $o(\sqrt n(\log_2 n)^\varepsilon)$。还存在趋于零的实指数函数，使实际时间最终等于 $mH^{\delta(n)}$。改写为 $\sqrt n(\log_2 n)^{o(1)}$ 时可以使用另一条指数函数。由实际输出地址的改变次数得到 $\Omega(m)$ 下界。

**没有得到严格的 $O_b(m)$ 时间界。** 这里的 $o(1)$ 不能直接置为零。条件性转移定理保留了 $\alpha=1/2$ 时的有效剪切生成假设。上表三条结论都没有这一假设，也没有额外的素数供应假设。

## 用一组表理解输入

取 $n=10$、$b=6$。$f$ 和 $g$ 在正整数上都恒为 1。两张前缀表只存 5 项。以 $q=5$ 为例，共有 $5+2+1+1+1=10$ 对正整数满足 $ij\le 5$，所以输出为 $10\bmod 6=4$。

| 商值 $q$ | 1 | 2 | 3 | 5 | 10 |
|---|---:|---:|---:|---:|---:|
| 输入 $F(q)$ | 1 | 2 | 3 | 5 | 4 |
| 输入 $G(q)$ | 1 | 2 | 3 | 5 | 4 |
| 输出 $C(q)$ | 1 | 3 | 5 | 4 | 3 |

[升序版定理](BSV2/AscendingBounds.lean) 把这三行按顺序放在三段连续地址中。本例的两个输入区间为 21 到 25、26 到 30，输出区间为 31 到 35。两次布局转换都计入时间。对任意模数和一般表值，升序版与论文的两条时间上界相同。

## 怎样读这份证明

1. 从 [问题和机器规模](BSV2/PaperModel.lean) 及 [表输入的等价性](BSV2/PaperTables.lean) 入手。对每个 $n$ 保证合法初态存在，未用的内存和寄存器可以有任意初值。
2. 阅读 [经典程序](BSV2/PaperClassical.lean) 和 [自适应程序](BSV2/PaperAdaptive.lean)。两者在同一命令中包含小规模直接计算、参数选择、变换、精确补漏与合并。固定模数各素数幂分量可有不同的固定常数。
3. 查看 [固定指令映像](BSV2/PaperROM.lean) 和 [实际停机关系](BSV2/PaperStored.lean)。字长是 $\Theta(\log(n+2))$。主指令数组和 13 张至多五条指令的微程序表预先固定。每一步只使用有限个字的存取、运算与控制操作。运行时间由 [单步迭代](BSV2/LunaMovesStaticROMStep.lean) 定义，和源命令的预算分开证明。
4. 要核对论文的其他结果，请按 [对照表](PROOF_MAP.md) 检查各引理的假设、生成过程与计时。表中标明了与论文写法不同的实现。

## 证明的边界

- 结论是确定性有限程序的存在、对所有输入的精确性和最坏字时间。形式化的单步是抽象 word RAM 的一步，包含常数次取指和控制。它不预测特定 CPU 的时钟周期。
- 对每个固定模数，程序的有限常数可以依赖该模数。证明使用充分大规模的阈值，并在阈值以下调用直接算法。这里没有给出适合实际部署的数值阈值，亦未从一般存在性证明导出可直接参赛的快速二进制。
- 形式化的对象是第二版主论文的数学和算法结论。原稿、有限核验、后续补编和竞赛实现分别保留。证明不覆盖补编的全部主张和仓库中的 C++ 代码，也不表示已通过外部同行评议。原论文中关于当时仅做局部形式化的说明保留在历史版本中。
- 项目沿用论文署名，使用 ChatGPT 和 Codex 辅助研究、形式化和核验。第三方文件保留其许可证与修改记录。
