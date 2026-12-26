# 竞赛路线一 · 无序对与商值分块

**`blockconv.cpp` 用作交叉校验。** 它只读两张任意块筛前缀表，输出整张卷积前缀表，模数为 $998244353$。计算量为 $\Theta(n^{2/3})$，空间为 $O(\sqrt n)$ 个机器字。带严格更低渐近上界的单文件程序和分支证明见 [R6.2](release/r6p2/README.md)。

[Library Checker 的 Dirichlet Convolution and Prefix Sums](https://judge.yosupo.jp/problem/dirichlet_convolution_and_prefix_sums) 是这道问题的直接测试场景。[题面与参数](https://github.com/yosupo06/library-checker-problems/tree/master/number_theory/dirichlet_convolution_and_prefix_sums) 给出 $n\le10^{12}$，多测时包含 $1$ 到 $10000$ 各一次。[公开讨论](https://github.com/yosupo06/library-checker-problems/issues/1336) 已提及 $O(n^{2/3})$ 时间、$O(\sqrt n)$ 空间的无 FFT 方法，[官方参考程序](https://github.com/yosupo06/library-checker-problems/blob/master/number_theory/dirichlet_convolution_and_prefix_sums/sol/correct.cpp) 按坐标区间处理贡献。本文不主张首创这个指数。具体改进是把三类更新合并到同一个无序对循环，消去重叠项并按商值下标分块。

## 1　同一份表的两个方向

记 $\bar u=\lfloor n/u\rfloor$，$m=\lfloor\sqrt n\rfloor$，$l=\lfloor n/(m+1)\rfloor$，$d=m+l$。不同商值的集合 $D$ 按升序由 $1,\ldots,m,\bar l,\ldots,\bar 1$ 组成。若从 1 编号，$\bar{\phantom{u}}$ 把编号 $j$ 映到 $d+1-j$。记 $u$ 的编号为 $[u]$。对任意 $u\in[1,n]$，

$$
[\bar u]=\begin{cases}d+1-u &u\le l,\\
\lfloor n/u\rfloor &u>l.
\end{cases}
$$

把前缀表 $F,G$ 差分得到块质量 $f,g$，每块的质量放在右端点。这样做不改变该问题所需的任何比较，因为 $xyt\le n$ 等价于 $x\le\lfloor n/(yt)\rfloor$，正阈值总是某块的右端点。分别处理 $x,y$ 即可。目标写成

$$
H_{\bar t}=\sum_{x,y\in D,\ xyt\le n}f_x g_y,\qquad t\in D.
$$

代码只需要 $1$ 到 $m$ 的差分和其余位置的原前缀。

## 2　保留哪些有序对

定义

$$
E=\{(a,b)\in\mathbb N_+^2:ab\max(a,b)\le n\},\qquad
B_a=\left\lfloor\sqrt{\lfloor n/a\rfloor}\right\rfloor,\qquad k=\lfloor\sqrt[3]n\rfloor .
$$

$E$ 内两个下标都不超过 $m$。无序代表恰好为 $1\le a\le k,\ a\le b\le B_a$。定义两个中间量

$$
Z_t=\sum_{(a,b)\in E,\ t\le\overline{ab}}f_ag_b,\qquad
Y_t=\sum_{(t,x)\in E}\big(f_xG_{\overline{tx}}+g_xF_{\overline{tx}}\big).
$$

对 $a<b$，令 $q=\overline{ab}$，计算 $\langle (u,v),(w,z)\rangle=uz+vw$。每次访问一个无序对，同时完成三处更新。

| 地址 | 累加 |
|---|---|
| $\mathrm{tail}_{[q]}$ | $f_ag_b+g_af_b$ |
| $\mathrm{hit}_a$ | $f_bG_q+g_b F_q$ |
| $\mathrm{hit}_b$ | $f_aG_q+g_a F_q$ |

$a=b$ 时第一行只加 $f_ag_a$，后两行只执行一次。$\mathrm{tail}$ 的后缀和就是 $Z_t$，$\mathrm{hit}$ 就是 $Y_t$。共需

$$
\sum_{a\le k}(B_a-a+1)=\tfrac32 n^{2/3}+O(\sqrt n)
$$

次无序对访问，来自 $\sum_{a\le k}a^{-1/2}=2\sqrt k+O(1)$。每对只求一次商的编号，省去三种位置各自找端点的重复劳动。

## 3　非 E 的部分和边界

考虑 $x<y$ 且 $(x,y)\notin E$。这恰好要求 $y>D_x=\max(x,B_x)$。固定 $t,x$ 后，该部分的两个排列共给出

$$
 f_x(G_{\overline{tx}}-G_{D_x})+g_x(F_{\overline{tx}}-F_{D_x}).
$$

这里需有 $\overline{tx}\ge D_x$。当 $(t,x)\in E$，有 $\overline{tx}\ge x$ 且 $t\le B_x$，故 $\overline{tx}\ge B_x$。反过来，若 $y>D_x$ 且 $y\le\overline{tx}$，则 $t<B_x+1$ 且 $t x^2\le n$，所以 $(t,x)\in E$。等号对应空区间。遗漏的非 E 对角线恰是 $x=y>k$ 且 $t x^2\le n$，此时也有 $(t,x)\in E$。

记 $r_t=\max\{x:(t,x)\in E\}$，空集取 0。由于 $E$ 在每一行连续，

$$
r_t=\begin{cases}
B_t & t\le k,\\
\lfloor n/t^2\rfloor &k<t\le m,\\
0&t>m.
\end{cases}
$$

最终公式为

$$
\boxed{H_{\bar t}=Z_t+Y_t-R_{r_t}},\qquad
R_s=\sum_{x=1}^s\big(f_xG_{D_x}+g_xF_{D_x}-\mathbf1_{x>k}f_xg_x\big).
$$

只需预存 $R_0,\ldots,R_k$。因为 $x>k$ 时括号中正好是 $F_xG_x-F_{x-1}G_{x-1}$，所以
$R_s=R_k+F_sG_s-F_kG_k$ 对 $s>k$ 成立。倒扫 $t=m,\ldots,k+1$ 时 $r_t$ 等于满足 $B_x\ge t$ 的最大 $x\le k$，一根指针即可。答案写在升序表的 $d+1-[t]$ 处。

另一个用途是估计双线性乘法数。若线性运算免费，每次交叉积可用 $(u+w)(v+z)-uv-wz$，预先算好所有点的 $uv$、$wz$。因此该分解的非标量乘法数至多 $(9/2)n^{2/3}+O(\sqrt n)$。程序保留每个交叉积两次乘法，方便并行读写。

## 4　让更新命中缓存

宽度 $w=16\lfloor\sqrt m\rfloor$。第一段 $ab\le l$ 时按 $ab$ 分块，地址是 $d+1-ab$。第二段 $ab>l$ 按 $q=\overline{ab}\in[k+1,m]$ 分块。非对角对的 $q\ge k+1$，因为若 $b>k$ 则 $q\ge b$，否则 $ab\le k(k-1)$，故 $q\ge k+1$。商块 $q\in[L,U]$ 等价于

$$
S=\lfloor n/(U+1)\rfloor<ab\le T=\lfloor n/L\rfloor .
$$

由于 $b\le q\le U$，可能的 $a$ 落在 $(S/U,\min(k,\sqrt T)]$。固定 $a$ 后，扫
$\max(a,\lfloor S/a\rfloor)<b\le\min(B_a,\lfloor T/a\rfloor)$。这一步没有改变任何对的贡献。两个方向共 $O((1+m/w)k)=O(n^{7/12})$ 次额外行首尾计算。分块仅优化常数。

## 5　数值边界

- 普通版令 $x=\lfloor n/a\rfloor$，对 $b>1$ 存 $\rho_b=\lceil2^{64}/b\rceil$。有 $0\le x\rho_b/2^{64}-x/b<x/2^{64}<1/b$，因为 $xb\le10^{18}<2^{64}$。截获乘积高 64 位即可求精确商。对角线用原生整数除法。
- AVX2 版在 IEEE 754 binary64、逐次舍入的编译设置下计算 $(x+1/4)(1/b)$，再截到整数。$x+1/4$ 可精确表示。两次舍入的总相对误差小于 $2^{-51}$，乘回 $b$ 后的绝对误差小于 $0.001$。数值严格落在 $x/b$ 与 $(x+1)/b$ 之间，截断正确。不要开启 `-ffast-math`。其余乘加都在整数上进行。
- 令模数 $p=998244353$。标量累加器保持在 $[0,16p^2)$，单次加数小于 $2p^2$，且 $18p^2<2^{64}$。向量槽在加法结果 $\ge2^{63}$ 时减 $2^{33}p$，也保持在 $[0,16p^2)$。两类槽可以混用。整行用无符号 128 位累加，其上界小于 $2^{83}$。这些界与固定模数和 $n\le10^{12}$ 配套。
- 主体内存峰值约为 $56m$ 字节加 $O(n^{1/3})$ 和运行库开销。调用方传入的两张前缀表也算在这里。程序选用 GNU C++17 的无符号 128 位整数。AVX2 选项只适用于支持这些指令的处理器。

实现、复核及计时入口见同目录的 README。
