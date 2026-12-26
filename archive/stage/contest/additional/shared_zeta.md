# 共用子集变换的精确上界

**候选定理**　固定整数模数 $b\ge2$，字长 $\Theta(\log n)$ 的 word RAM 上，两张任意块筛前缀表可以在
$$
O_b\!\left(\sqrt{n\log n\,\log\log n}\right)
$$
次确定性字操作内求出全部精确卷积前缀。模型允许整数乘除、移位、位运算和随机访存，所有表均计构造成本。这里使用一个大小至多 $n^{1/12}$ 的短表，不允许此表时，另见 `packets.md` 的 $O_b(\sqrt{n\log n}\,\log\log n)$ 构造。两个结论都没有给出一般域电路的相同上界。

本稿沿用 `word.md`、`packets.md` 的双向取商、分层标签、低位扣除和筛分。主卷积只调用普通定点 FFT，不依赖近期的复杂度预印本。新增内容是用可重用子集变换代替短区间上的逐整数分字乘法。代码为 `shared_zeta.py`。以下给出独立核验所需的公式。

## 1　保留哪些项

设 $m=\lfloor\sqrt n\rfloor$，$L=\lfloor\log_2 n\rfloor+1$，$\ell=\max(1,\lceil\log_2 L\rceil)$。缩放取二次幂
$$
S\asymp m\sqrt{\ell/L}.
$$
外层仍是 `packets.md` 第二节的加权子集变换与转置，花费 $O(m\ell)$。主卷积和整数标签花费 $O_b(SL+m\ell)$。修正区间写成 $I=(V-H,V]$，有
$$
\sum_I H(1+k)=O(n/S),\qquad
V=n\,2^{-4k(j+1)},\qquad H=4V/(S/2^j).
$$
$k$ 为低位距离，$k=0$ 仅在最后一次补回时出现。只需研究 $k\le10\ell,\ V\ge n^{4/5}$ 的近段。它们满足 $V=n^{1-o(1)}$，$H=n^{1/2+o(1)}$ 以及 $\ln(n/V)=O(\ell^2)$。其余区间与前稿相同，按命中项直接枚举。

在近段 $I$ 内分解
$$
v=s r,\quad s=\prod_{p^a\parallel v,\ a\ge2}p^a,\qquad r=\prod_{p\parallel v}p.
$$
$r$ 平方自由。令 $T=12\ell$，约定以下两类整数直接枚举。

- 若 $q=\omega(r)>T$，则 $\tau(v)>L^{12}$。由 $\tau_3(v)\le\tau(v)^2$ 和 [Shiu 定理](https://projecteuclid.org/journals/acta-mathematica/volume-180/issue-1/Short-sums-of-certain-arithmetic-functions/10.1007/BF02392880.pdf#page=1) 对 $\tau^3$ 的估计，这些整数的三元组总数是 $O(HL^{-5})$。
- 若 $s>L^{120}$，则 $v$ 有某个 $d^2$ 作因子，$d\ge s^{1/3}>L^{40}$。参照 `packets.md` 第四节，先处理 $\tau(v)>L^{12}$ 的全部情形作上界，再对其余项用 $L^{24}$ 的逐点三元组上界。代价为 $O(HL^{-16}+n^{1/3+o(1)})$。实现无需真的查找平方约数。

下面令 $s\le L^{120}$、$q\le T$。对每种有序分配 $a b' c=s$，按素集 $U=\{p:p\mid r\}$ 的不交划分 $X\sqcup Y\sqcup Z=U$ 求和。记 $\pi(X)=\prod_{p\in X}p$。输入下标是 $a\pi(X)$ 与 $b'\pi(Y)$，输出下标是 $c\pi(Z)$。超过支撑时按零处理。整次本地修正取模 $C=b^{k+1}$，这里 $b'$ 与固定模数 $b$ 不同。

## 2　三个方向共用一个分母

先忽略标签，保留一组任意掩码后的输入。所有内部数在环 $\mathbb Z/C^{T+1}\mathbb Z$ 上计算。对子集 $S'\subseteq U$，令
$$
F_a(S')=\sum_{X\subseteq S'} C^{|X|} f_{a\pi(X)},\qquad
G_{b'}(S')=\sum_{Y\subseteq S'} C^{|Y|} g_{b'\pi(Y)} .
$$
形成 $W(S')=C^{T-q} F_a(S') G_{b'}(S')$。给输出 $c\pi(Z)$ 的数为
$$
C^{|Z|}\sum_{S'\supseteq Z}(-1)^{q-|S'|}W(S').
$$
反演消去所有 $X\cup Y\cup Z\ne U$ 的项，留下的各项都含 $C^T$。恰好不交时指数为 $T$，有重叠时至少为 $T+1$，在当前环中已消失。单个 $v$ 会有不同的 $q$，但整段都用了同一分母 $C^T$。所以可以先合并许多 $v$ 的输出，最后每个实际下标只作一次整除，再模 $C$。这里整除规范整数代表，没有在环中把非单位当成可逆元。

**标签在整段内的唯一性。** 第 $j$ 层记 $s_0=S/2^j$，周期 $P=4s_0(j+1)$，标签和 $B=A_{s_0}(x)+A_{s_0}(y)+C_{s_0}(t)$。局部区间为 $(V(1-4/s_0),V]$，其中 $V=n 2^{-4k(j+1)}$。因为 $s_0\ge8$，每个标签均只向上偏移且误差小于 $3/2$，整个区间内同时有
$
-8<s_0\log_2(v/V)\le B+kP<4.5 .
$
整数 $B+kP$ 只有 $-7$ 至 4 共 12 种取值，$16\mid P$。故在同一近段上，$B\bmod 16$ 唯一确定 $B+kP$，无须在合并前保存不同 $v$ 的标签。最终补回取 $B\in\{1,2,3,4\}$。全标签低位扣除要求 $C_{s_0}(t)$ 为奇数且 $B+kP=0$，奇标签低位扣除要求两个输入标签均为奇数且 $B+kP=-(C_{s_0}(t)\bmod2)$。

**标签向量。** 输入按 $A(x)\bmod16$、$A(y)\bmod16$ 拆为常数个方向，乘积按两个标签之和模 16 合并。最终补回时保留所有输入类别。低位扣除时直接去掉两个偶标签的组合。对留下的组合，标签和为偶数等价于两个输入标签均为奇数。这样，下降到实际 $t$ 后只需读 $C_s(t)\bmod16$，即可判定是全标签低位卷积、奇标签低位卷积，还是无需处理。判别与 `word.md` 第二、四节相同。上述 $C_s(t)$ 仍记对数标签，与局部模数 $C$ 分开使用。

## 3　向量和短表

每个槽用 $\lambda=\lceil\log_2 C^{T+1}\rceil=O_b((1+k)\ell)$ 位。取 $K$ 为不超过 $L/(24\lambda)$ 的最大二次幂，若不足 1 则取 $K=1$。每个向量按连续 $K$ 个槽一字存储，短尾补零。两个 $K$ 槽字的逐槽加、减、乘均通过一张表完成。$K\ge2$ 时键宽 $2K\lambda\le L/12$。枚举所有键、直接按槽生成，成本 $2^{L/12}L^{O(1)}=o(m)$。$K=1$ 使用常数字整数算术。表在整个近段共用。即使每个近段重建，总成本仍是 $o(m)$。

子集列表按素数递增、小素数在低位排列，长度总是二次幂。合并的两半要么都占完整字，要么都能用移位在一个字内处理。长 $D$ 的一次向量操作耗费
$$
O_b(1+D/K),\qquad 1/K=O_b((1+k)\ell/L).
$$
第二项是读写全部槽的成本，第一项是一个空尾或不满一字时的固定成本。必须分别估计两者。

## 4　哪些变换能提前计算

固定步长 $a\le L^{120}$。对每个平方自由 $d\le m/a$，按 $(a,d,i)$ 存记录。$P_i$ 是 $d$ 最小的 $i$ 个素因子的积，$0\le i\le\min(T,\omega(d))$。写 $u=d/P_i$。这条记录保存变量素集 $P_i$ 上的 $F_{a u}$、$G_{a u}$ 及待反向传播的若干输出向量。

设末轴为 $p=p_i$。若两个子记录的正向向量是 $L_0,R_0$，父记录为
$$
(L_0,\ L_0+C R_0).
$$
这里左子记录是 $(a,d/p,i-1)$，右子记录是 $(a,d,i-1)$。$i=0$ 时就是 $f_{ad},g_{ad}$。反向传播切开两个子段 $X,Y$，分别向左、右子记录增加
$$
(Y-X,\ C Y).
$$
这正是第二节中附带符号的转置，根向量已经乘过 $C^{T-q}$。建表按 $d,i$ 递增执行，回收按反序。所有实际出现的步长相同的记录都能共享。实现按需创建整个步长表，无需提前猜测哪些 $a$ 会出现。

因为 $\sum_{i\le\omega(d)}2^i\le2\tau(d)$，每个近段的表成本至多
$$
\sum_{a\le\min(m,L^{120})}\sum_{d\le m/a}
 O_b(1+\omega(d)+\tau(d)/K)
\ll_b m\ell^2+mL\ell/K=O_b(m\ell^3).
$$
这里使用 $\sum_{a\le L^{120}}1/a=O(\ell)$。该表按整个近段复用。分段筛可以按长度 $m$ 流式送入，但不能对每一小块重复收取这里的建表费。

## 5　跨界时如何展开

给定 $v=s r$ 和当前有序分配。令 $p_1<\cdots<p_q$ 为 $r$ 的素因子，$P_i=\prod_{h\le i}p_h$。对第一输入，根为 $(u,i)=(1,q)$，其中 $u\mid r/P_i$。规则如下。

1. $a u>m$ 时，整个输入子向量为零。
2. $a u P_i\le m$ 时，直接取 $(a,uP_i,i)$ 的记录。
3. 若 $a u\le m<a uP_i$，访问两个孩子 $(u,i-1)$、$(u p_i,i-1)$，按第四节合成。

第三种称为跨界结点。第二输入和输出使用各自的步长，输出方向同一规则逆向执行。对于固定 $v$、步长、分配和 $i$，不同路径对应的 $u$ 互异，因为高位子集由其乘积唯一确定。由于每个跨界结点仅有两个孩子，叶子的访问和子向量合并代价可以算在父结点及根的费用中。

设全近段的跨界结点数是 $N_0$，按向量长度 $2^i$ 加权后的结点总数是 $N_1$，三条腿都计入。不含预制表的总成本是
$$
O_b\left(N_0+N_1/K+\sum_{v\in I}\tau_3(s)(1+\omega(r)+2^{\omega(r)}/K)\right).
$$
对根项用 Shiu 定理。素数处 $\tau_3(s)=1$、$\tau_3(s)2^{\omega(r)}=2$，按任意合数幂均受固定次幂约数函数控制。加上 $\omega(r)\le12\ell$，根项花费 $O_b(H(1+k)\ell)$。

## 6　分组和两个尾估计

按 $z\le p_i<z^2$ 分组，$z=2^{2^j}$，共 $O(\ell)$ 个组。记
$$
\delta=\ln z/L,\qquad J_z=\lceil\delta^{-1/2}\rceil,\qquad
R_z=\prod_{\substack{p\parallel v\\p\le z^2}}p,\qquad
X_z=\#\{p\parallel v:z\le p<z^2\}.
$$
以 $r_{\ge z}$ 表示 $r$ 的大于等于 $z$ 的素因子之积。逐组有
$$
\begin{aligned}
\sum_{v\in I}\tau_3(s)\tau(r)\,2^{X_z} R_z^{1/\ln z}&\ll H L,\\
\sum_{v\in I}\tau_3(s)\tau(r_{\ge z})\,2^{X_z}R_z^{1/\ln z}&\ll H/\delta,\\
\sum_{v\in I}\tau(v)\tau_3(s)^2 X_z^2&\ll H L.
\end{aligned}
$$
证明是直接套用 Shiu 定理。第三式先以 $X_z^2\ll2^{X_z}$ 控制。第一、二式中，$p\le z^2$ 时额外因子 $p^{1/\ln z}\le e^2$。其对素数倒数和的增加为
$$
O\left(\frac1{\ln z}\sum_{p\le z^2}\frac{\ln p}p\right)=O(1).
$$
同一组的 $\sum1/p=O(1)$。第一、三式在素数处的基本权为 2，第二式在 $p<z$ 上为 1，其余为 2。故三式成立。所用权非负积性，素数幂有统一指数界，且对全部参数都受某个固定次幂的 $\tau$ 控制，常数一致。素数倒数和与对数加权估计可参见 [Mertens 估计](https://web.williams.edu/Mathematics/lg5/mertens.pdf)。

当 $R_z>z^{J_z}$ 时，$R_z^{1/\ln z}>\exp J_z$。对每个 $v$、有序分配和固定层 $i$，最多有 $\tau(r)/2^i$ 个不同的 $u$，全部加权长度至多 $\tau(r)$。不计权时则至多有 $\tau(r_{\ge z})$ 个 $u$。层数至多 $X_z$。因此大 $R_z$ 的加权贡献是 $O(HL e^{-J_z})$，无权贡献是 $O(H\delta^{-1} e^{-J_z})=O(H)$。

## 7　加权结点只花 $O(HL)$ 加低阶项

只剩 $R_z\le z^{J_z}$。固定一个跨界结点 $(u,i)$，把长度 $2^i$ 的代价分别记给下列实际约数
$$
d=a u t,\qquad t\mid P_i.
$$
它们都除 $v$，且
$$
m/P_i<d\le mP_i,\qquad P_i\le z^{J_z}.
$$
同层不同路径不重计，因为 $d/a$ 唯一拆成高位积 $u$ 与低位积 $t$。定义 $M_z(v)$ 为 $(m/z^{J_z}, m z^{J_z}]$ 中 $v$ 的约数个数。每个 $v$ 的加权结点贡献至多为三倍 $\tau_3(s) X_z M_z(v)$。

在 $d,v/d$ 中选不超过 $m$ 的一个，原来的 $d$ 至多有两种可能。因为 $v>V/2$，选出的约数至少 $\min(m,V/(2m))/z^{J_z}$。逐个约数计倍数，得到
$$
\sum_{v\in I} M_z(v)
\ll H(1+J_z\ln z+\ln(n/V))+m
\ll H(L\sqrt{\delta}+\ell^2)+m.
$$
使用 Cauchy 不等式以及 $M_z(v)\le\tau(v)$，得
$$
\sum_{v\in I}\tau_3(s)X_z M_z(v)
\ll H L\,\delta^{1/4}+H\sqrt L\,\ell+\sqrt{H L m}.
$$
不同组的 $\delta$ 每次翻倍且有常数上界，故 $\sum_z\delta^{1/4}=O(1)$，$\sum_z e^{-J_z}=O(1)$。其余项用 $\ell^2=O(\sqrt L)$、$2\ell\sqrt{HLm}\le HL+m\ell^2$，得到
$$
\boxed{N_1\ll HL+m\ell^2.}
$$

## 8　无权结点所需的双曲线计数

大组 $\ln z>L/\sqrt\ell$ 时，直接用第六节第二式。有序分配的个数和全部层数都算进去，大组成本之和至多
$\sum H/\delta\ll H\sqrt\ell$。小组仍考虑 $R_z\le z^{J_z}$，于是 $z^{J_z}=n^{o(1)}$，这一估计随小组一致成立。

给出一个计数工具。若 $s,d,h=n^{o(1)}$，$U=n^{1/2+o(1)}$ 且 $U/z=n^{1/2+o(1)}$，则
$$
\#\{ U/z<u\le U,\ d\mid u,\ h\mid w,\ uw\in I/s\}
=\frac{H\ln z}{s d h}+O(n^{1/3+o(1)}).
$$
把 $u=dv,w=hj$ 代入，对 $v$ 求 $\lfloor X/v\rfloor$ 在 $X=V/(sdh),(V-H)/(sdh)$ 的差。主项由调和和给出，端点误差 $n^{o(1)}$。在每个二倍段 $v\asymp M=n^{1/2+o(1)}$ 上，对 $1\le t\le n^{1/6}$，[van der Corput 二阶导数估计](https://people.math.harvard.edu/~elkies/M259.02/vdc.pdf) 给出
$$
\left|\sum_v e^{2\pi i t X/v}\right|
\ll M(tX/M^3)^{1/2}+(tX/M^3)^{-1/2}
\ll n^{1/4+o(1)}(\sqrt t+1/\sqrt t).
$$
应用 [Erdős–Turán 不等式](https://imsarchives.nus.edu.sg/oldwww2/events/2019/equi/files/igor.pdf) 并截到 $n^{1/6}$，小数部分计数偏差为 $O(n^{1/3+o(1)})$。积分得小数部分总和与项数一半的偏差同阶。两个端点相减，一半项数抵消，二倍段数只贡献 $n^{o(1)}$。

现在额外要求 $u$ 的全部素因子大于 $z$。记 $\mu,\varphi$ 为 Möbius 函数与 Euler 函数。取
$$
G=\sum_{q\le z}\frac{\mu^2(q)}{\varphi(q)},\quad
y_q=\frac{\mu(q)}{G\varphi(q)},\quad
\lambda_d=d\sum_{\substack{q\le z\\d\mid q}}\mu(q/d)y_q.
$$
把每个正整数拆为平方自由数乘一个平方，即知 $G\gg\ln z$。$\lambda_1=1$，$\lambda_d$ 仅在平方自由 $d\le z$ 处非零，且 $|\lambda_d|\le z$。用 $(\sum_{d\mid u}\lambda_d)^2$ 上界所需指示函数。因为
$$
\sum_{d,e}\frac{\lambda_d\lambda_e}{[d,e]}
=\sum_{q\le z}\varphi(q)\left(\sum_{q\mid d}\lambda_d/d\right)^2
=\sum_{q\le z}\varphi(q)y_q^2=1/G,
$$
对每个 $[d,e]$ 调用上面的双曲线计数，就得到
$$
\#\{ U/z<u\le U,\ P^-(u)>z,\ h\mid w,\ uw\in I/s\}
\ll \frac H{sh}+n^{1/3+o(1)}. \tag{1}
$$
约定 $P^-(1)=+\infty$。这里 $z=n^{o(1)}$，所以层数、系数和误差项都能统一求和。筛只用于分析，算法不运行这一筛。

## 9　三阶矩把近界层数求和

固定 $s,a,b',c$，把 $r=u w$。跨界时 $u$ 只含大于 $p_i\ge z$ 的素因子，$P_i\mid w$。按
$$
\frac m{a z^{j+1}}<u\le\frac m{a z^j},\qquad 0\le j\le J_z
$$
分层。所有实际 $u$ 在这些层内。定义
$$
Y(w)=\frac1{\ln z}\sum_{\substack{p\mid w\\p\le z^2}}\ln p.
$$
因为 $a u P_i>m$，故 $Y(w)>j$。当前素数分组中可出现的层号个数至多 $Y(w)$，只要出现就有 $Y(w)\ge1$。因此固定 $u,w$ 的贡献至多
$$
\frac{Y(w)^3}{\max(1,j)^2}.
$$
展开立方得到至多 $z^6$ 项。对每一项，令 $h$ 为涉及的三个素数的最小公倍数，即可用 (1) 估计。主项的加权和有绝对界，
$$
\sum_{p_1,p_2,p_3\le z^2}
\frac{\prod_{i=1}^3\ln p_i}{(\ln z)^3 [p_1,p_2,p_3]}=O(1).
$$
把三个素数按相等关系分组，每一组只需 $\sum_{p\le z^2}(\ln p)^t/p\ll(\ln z)^t$，$t=1,2,3$。再对 $j$ 求和，得到每组、每个强幂分配 $O(H/s+n^{1/3+o(1)})$ 个跨界结点。$s\le L^{120}$，并且
$\sum_{s\text{ 为强幂数}}\tau_3(s)/s<\infty$，这是从各素数的二次幂开始的收敛欧拉乘积。三条腿交换后完全相同。加上所有小组、大组和大 $R_z$ 的尾部，得到
$$
\boxed{N_0\ll H\ell.}
$$

## 10　合并

两个框中的估计表明，每个近段扣除公共建表费后只有
$$
O_b\big(H(1+k)\ell + m\ell^2\big)
$$
次字操作。建表、逆向传播和回收为 $O_b(m\ell^3)$，全程共 $O(\ell^2)$ 个近段。因此总成本
$$
O_b\left(SL+(n/S)\ell+m\ell^5\right)
=O_b(m\sqrt{L\ell}).
$$
这里 $\ell^5=o(\sqrt{L\ell})$。每次只需保留一个区间的公用记录。分段筛可以按长度 $m$ 进行，所以字空间 $O_b(m\ell^3)$。递归只针对一个固定 $v$，额外向量至多为 $L^{O(1)}$ 个字。

## 11　测试能证明什么

`python -B check_zeta.py --large` 依次核对短表、强幂分配和共同分母、正逆变换、混合模数、底层卷积与完整输出。小规模时理论槽宽相对机器字很大，完整流程自然会取 $K=1$。为了确实执行短表分支，独立测试使用已知小秩的局部问题并直接生成全部短表。这项测试记录了 `max_lanes` 和 `table_intervals`。所有数值检查都只是有限实例，最终指数依赖第六至十节的证明。
