# 第二版论文与 Lean 证明对照

[第二版全文](../research/paper/paper.pdf) · [论文源码](../research/paper/source/paper.tex) · [主定理依赖表](DEPENDENCIES.md) · [全量复验](VERIFY.md) · [项目首页](README.md)

本表按完整版中的 17 个带标签的定理、引理、命题和推论排列。每一行都链接到声明所在的源码，短名称在文件开头所示命名空间中查找。后面列出贯穿各节的依赖和实现差异。形式化以结论、参数范围、生成和收费要求为准。若中间步骤采用不同证明，原稿中的具体推导仍可单独检验。

## 论文结果

页码采用 [27 页完整版](../research/paper/paper.pdf)。单击编号可跳到原文的 TeX 声明。[19 页正文版](../research/paper/short.pdf) 的命题 7.1、推论 7.2 分别在第 17、18 页，未附命题 A.1 和推论 A.2。

| 原文与页码 | 证明入口 | 覆盖范围 |
|---|---|---|
| [定理 1.1](../research/paper/source/paper.tex#L123) · `thm:main`<br>第 1 页 | [`Paper.main`](BSV2/PaperBounds.lean#L45) · [`Ascending.main`](BSV2/AscendingBounds.lean#L39) | 每个固定 $b\ge2$，同一个有限程序对所有 $\varepsilon>0$ 都满足上界。适用于任意商值表。 |
| [定理 1.2](../research/paper/source/paper.tex#L145) · `thm:transfer`<br>第 2 页 | [`Paper.effective_transfer`](BSV2/PaperEffective.lean#L29) · [生成条件](BSV2/ShearBigO.lean) · [`Paper.transfer`](BSV2/PaperTransfer.lean#L21) | $1/2\le\alpha\le1$，各分量有有效剪切门表生成器时，时间为 $O(mH^{\alpha-1/2}\ell^k)$。 |
| [引理 2.1](../research/paper/source/reduction.tex#L12) · `lem:mass`<br>第 2 页 | [`dual_involutive`](BSV2/Base.lean#L54) · [`mass_reduction`、`quotient_answer`](BSV2/Mass.lean#L132) | 商值对合、按块求和及 $xyt\le n$ 三线性式。 |
| [引理 2.2](../research/paper/source/reduction.tex#L68) · `lem:labels`<br>第 3 页 | [`label_properties`、`unit_label_lemma`](BSV2/LunaEdgesLabelsUnitLemma.lean#L33) · [`Labels.mask`](BSV2/Labels.lean#L184) | 同一程序建表并回答两类查询。预处理和表空间为 $o(m)$，每次查询为 $O(1)$。单边误差至多 2，高位至多 $H+2$，第 $j$ 层至多 $2^{j+1}$ 个原下标。 |
| [引理 2.3](../research/paper/source/reduction.tex#L102) · `lem:poly`<br>第 4 页 | [`short_multiply`](BSV2/LunaSelectPolyUnitProduct.lean#L7) · [`prime_linear`、`prime_division`](BSV2/LunaSelectPolyUnitFixed.lean#L8) | 固定素数幂环上的双线性短乘法、固定乘数、固定首一除式的带余除法，含生成程序。绝对对数幂可取 34，参见 [门数界](BSV2/PolyTapePrime.lean) 和 [除法](BSV2/PolyFixedDivision.lean)。 |
| [引理 3.1](../research/paper/source/sparse.tex#L26) · `lem:dense`<br>第 5 页 | [`dense_prime_power_of_listing`](BSV2/ListedGridPaper.lean#L67) · [`builds_physical_layout`](BSV2/LunaRateDenseUnitPaper.lean#L25) · [`Layout.read`](BSV2/LunaRateDenseStorageLayout.lean#L59) | 任意所选轴上的连续子程序及其基环转置。门表采用分层存储，实际生成计时见下文。 |
| [引理 3.2](../research/paper/source/sparse.tex#L108) · `lem:hit`<br>第 6 页 | [`hit_paper`](BSV2/LunaRateHitPaper.lean#L35) · [`paper_partition_sum`](BSV2/LunaRateHitPaperCount.lean#L64) | 原文实数阈值、上取整、二进尺度和分段计数。满足尺度可容纳条件时给出命中位置，超过轴数时费用证明使用全长分支。 |
| [定理 3.3](../research/paper/source/sparse.tex#L184) · `thm:sparse`<br>第 8 页 | [`sparse_unit_of_listing`、`sparse_unit`](BSV2/LunaReachSparseUnitTheorem.lean#L39) · [`gateCost`](BSV2/GridGatesInput.lean#L20) · [平表输入](BSV2/FlatSparse.lean) | 共同支撑的 $r$ 组输入及转置。分别证明线性门数和有限字程序的停机步数。 |
| [引理 4.1](../research/paper/source/fourier.tex#L24) · `lem:shear`<br>第 9 页 | [`Paper.shear`、`listings`](BSV2/PaperShear.lean#L13) · [`shear_primePower`](BSV2/LunaSectionShearPrime.lean#L10) | 每个固定素数幂、$1/2<\alpha\le1$ 的有效剪切构造。通用门表与内部存储转换保持门表和常数。 |
| [引理 4.2](../research/paper/source/fourier.tex#L137) · `lem:workspace`<br>第 10 页 | [`Paper.workspace`](BSV2/PaperWorkspace.lean#L11) | 每个保留的候选素数和环中任一相应相位，使用至多 $16q$ 个坐标，层数至多 $4818(2+\log_2 q)$，辅助坐标初值任意且恢复。 |
| [引理 5.1](../research/paper/source/mainterm.tex#L65) · `lem:lambda`<br>第 13 页 | [`functional_card`、`lambda_lemma`](BSV2/LambdaPaper.lean#L14) · [`Paper.coefficient_units`](BSV2/PaperConstruction.lean#L38) · [`recover_three`](BSV2/Spectral.lean#L111) | 证明恢复总和等价。每个频率至多 12005 种泛函，给出实际系数存储、坐标读回和时间界。 |
| [引理 6.1](../research/paper/source/correction.tex#L23) · `lem:moments`<br>第 14 页 | [`tau_sum_le`、`tau_moment_le`](BSV2/BoundaryMoments.lean#L114) | 纸面窗口及更宽的 $W\ge m$ 窗口。两界分别为 $6WH$ 与 $96WH^{16}$，第二式使用 $13/5$ 次矩。 |
| [引理 6.2](../research/paper/source/correction.tex#L117) · `lem:split`<br>第 16 页 | [`adjoint`、`scatter_batch`](BSV2/SplitTranspose.lean#L32) · [`split_window_bigO`](BSV2/LunaSectionPacketWindow.lean#L41) · [`packet_sum`](BSV2/DirectTime.lean#L24) · [`Space.recover_ok`](BSV2/RecoverAll.lean#L49) | 请求、递归拆分、回填累加、例外处理和实际存取。$S=m$ 时费用为 $O(m\ell^9)$，可变窗口时按 $W$ 计费。 |
| [命题 7.1](../research/paper/source/balance.tex#L8) · `prop:resolution`<br>第 18 页 | [`Paper.resolution`](BSV2/PaperResolution.lean#L28) · [`variable_bound`](BSV2/ResolutionUnit.lean#L25) | 程序收到 $n,S$。在 $mH^{-1/4}\le S\le m$ 上，同一组常数给出 $O(m+(SH^{\alpha-1/2}+n/S)\ell^k)$。 |
| [推论 7.2](../research/paper/source/balance.tex#L68) · `cor:balance`<br>第 19 页 | [`Paper.rational`](BSV2/PaperResolution.lean#L34) · [`Paper.balance`](BSV2/PaperTransfer.lean#L28) · [`quarter_rom`](BSV2/PaperExecution.lean#L11) | 固定有理指数时自行计算分辨率，沿用同一卷积体。指数为 $(\alpha-1/2)/2$。经典 $\alpha=1$ 路线独立核验。 |
| [命题 A.1](../research/paper/source/kernelcheck.tex#L14) · `prop:kernel`<br>第 20 页 | [`kernel`、`kernel_encoded`](BSV2/KernelRadixPaper.lean#L27) · [`kernel_units`](BSV2/KernelRadixUnit.lean#L29) | 固定自由扩环、剩余域、$\lambda=2,3$、$p\ne\lambda$ 和指定剩余阶的单位根。对任意固定 $\theta>1/2$，给出门数及生成时间。 |
| [推论 A.2](../research/paper/source/uniform.tex#L3) · `cor:uniform`<br>第 24 页 | [`uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) · [`single_rom`](BSV2/PaperExecution.lean#L24) · [`Ascending.single`](BSV2/AscendingBounds.lean#L23) | 固定程序按输入规模选择阶段，计入验证和生成成本。指数随输入趋于零，额外的 $\ell$ 幂固定。 |

## 从输入表到机器执行

[`LunaMovesTables`](BSV2/LunaMovesTables.lean) 选取一种与输入一致的函数代表，证明商值上的答案与代表无关。[`PaperTables`](BSV2/PaperTables.lean) 证明两种输入规范等价。[`PaperModel`](BSV2/PaperModel.lean) 将整数参数接到实数对数，并给出 $2m-1\le|\mathcal D_n|\le2m$。

有两种输入布局，均为一个系数一字。两者的计时各自在自己的合法初态上取最大值。

- **交错表。** [`RAMLayout`](BSV2/RAMLayout.lean) 令 $s=m+\lfloor n/(m+1)\rfloor$。对 $q\le m$ 用槽 $q$，其余用槽 $m+\lfloor n/q\rfloor$。槽 $i$ 中的两输入和输出地址是 $3i,3i+1,3i+2$。
- **三段升序表。** [`AscendingBase`](BSV2/LunaReachAscendingBase.lean) 将各段的第 $i$ 字（从 1 起）放在 $6m+3+cs+i-1$，其中 $c=0,1,2$。每段的商值严格递增，见 [`entry_sorted_strictMonoOn`](BSV2/LunaReachQuotientOrder.lean#L98)。[`unpack` 与 `pack`](BSV2/LunaReachAscending.lean#L6) 由 $n$ 计算长度和地址。[`wrap_ok`](BSV2/AscendingWrap.lean#L14) 把这两段命令包在原算法外面，计入各 $10000(m+1)$ 的源预算。前两个数组在计算后不要求保留。

寄存器 0 给出 $n$。可变分辨率版本另由寄存器 1 给出 $S$。程序不读取任何额外的函数值。定义允许未指定的字有任意初值。[`UnitStepMachine`](BSV2/UnitStepMachine.lean) 的状态记录主程序计数器、有限寄存器、有限内存以及算术或分支所处的阶段。[`StaticROMStep`](BSV2/LunaMovesStaticROMStep.lean) 直接读取固定好的数组。微程序跳转项预先以 3 位编码，只需零扩展取到的那一项。两种语义逐步相等。

[`PaperCompile`](BSV2/PaperCompile.lean) 和 [`AscendingCompile`](BSV2/AscendingCompile.lean) 将源命令上界乘以统一常数 160。证明目标中的时间是实际停机步数的最大值。计时集合没有要求终态正确，另证所有输入都停机、结果正确且时间和终态唯一。用一次脉冲输入把原本全零的输出区变成全 1，逐步数改变过的输出位置，得到 [交错布局](BSV2/LunaEdgesPrimitiveChange.lean) 和 [升序布局](BSV2/LunaSpaceAscendingLower.lean) 各自的写出下界。

## 生成假设与分辨率

本文把 $\mathcal U_R(\alpha)$ 的“可生成”落实为按拓扑顺序写出的[线性门表](BSV2/ShearListing.lean)。第一个字为门数，每门四字记录两个系数和两个来源，末尾为有序的输出引用。每个[二输入加权门](BSV2/Network.lean)只需至多两次乘常数和一次相加。减法可用系数 $-1$。固定生成程序只收到宽度 $j$。一个程序处理所有宽度，可以依赖素数幂和 $\alpha$。论文没有规定输出的二进制文件格式，本工程明确选用了这种编码。

在这种编码下，[`AsymptoticShear`](BSV2/ShearBigO.lean#L38) 直接对实际生成轨迹的运行时间和最大字的位数取大 $O$，要求门数为 $O(2^j(j+1)^\alpha)$、时间为 $O(2^j(j+2)^d)$、位数为 $O(j+1)$。它不要求程序先提供卷积所用的临时空间布局。[`effective_iff`](BSV2/PaperEffective.lean#L16) 证明这与内部的逐宽度显式界等价，转换保持同一程序和同一门表。[`effective_transfer`](BSV2/PaperEffective.lean#L29) 用这组渐近条件同时给出转移、平衡和可变分辨率的结论。

[`Paper.transfer` 和 `Paper.balance`](BSV2/PaperTransfer.lean#L21) 的条件结论使用交错表和单步语义。[`Paper.resolution`](BSV2/PaperResolution.lean#L28) 对所有 [`PaperRange`](BSV2/LunaRateInputSRange.lean#L10) 的 $S$ 都保证正确性，渐近界对 $S$ 一致。[`Paper.rational`](BSV2/PaperResolution.lean#L34) 给出固定有理 $\alpha$ 时的[整数选择器](BSV2/LunaMovesRationalSelect.lean)，包括按位移位和上取整。选择后[调用同一卷积命令](BSV2/LunaMovesRationalProgram.lean)。任意实 $\alpha$ 的 `balance` 声明给出相应时间上界，不要求机器从输入读入实数。单列的三段升序版本针对无条件的两个上界。

## 数论、扩环与系数准备

令 $P(L)=\prod_{q\text{ 为素数},\,q-1\mid L}q$。工程保留了旧的 `PrimeSupply` 接口，现由 [`Cost.prime_supply`](BSV2/APR.lean#L7) 证明。实际程序还要用到更紧的界。

- [`pair_weight`](BSV2/APRWeights.lean#L104) 对互补约数上的角色加权配对。[`one_sided`](BSV2/APRVaughan.lean#L15) 处理例外角色的单边误差。[`mean_bound` 与 `sharp_supply`](BSV2/APRSharpEnd.lean#L8) 再使用本地编译的 Vaughan 平均值定理。两项分析数论输入及改动列在[来源表](vendor/Licenses/README.md)。
- [`Primes.apr`](BSV2/APRPaper.lean#L26) 对充分大的 $m$ 给出 $P(L)>m^4$ 和 $\log_2(L+1)\le224\ell\log_2(\ell+1)$。[`uniform_apr`](BSV2/APRUniform.lean#L28) 对固定素数 $p$ 证明删去 $2,3,p$ 后乘积大于 $m^3$、$e\mid L\varphi(a_*)$，并以 454 代替 224 给出 $e+1$ 的对数界。
- 搜索实际保留截止线内**最后一个**成功的 $L$。存在小解本身不能保证这一选择也小。[`RAMDiscover`](BSV2/RAMDiscover.lean) 使用较短的截止线。[`tight_limit`](BSV2/DiscoveryMaximal.lean#L40) 还利用倍数也能通过的性质，证明截止线至多为所取 $L$ 的两倍。[`Paper.discovery`](BSV2/PaperArithmetic.lean#L11) 把主程序和独立搜索器的结果接到同一个 $L$，同时对固定 $b$ 的全部素数幂分量成立。
- [独立搜索器](BSV2/PaperDiscoveryUnit.lean) 包含快速整数平方根，实际单步费用是 $m^{o(1)}$。卷积主程序另有计算 $m$ 的线性启动，计入总价。[`SeedOrders`](BSV2/SeedOrders.lean)、[`SeedLift`](BSV2/SeedLift.lean) 与 [`GenSeed`](BSV2/GenSeed.lean) 通过商环运算逐步扩大所需的阶、提升首一关系并取幂得到根。这条构造与原文逐次分解和 Hensel 提升的写法有差别。
- [`extension_units` 和 `coefficient_units`](BSV2/PaperConstruction.lean#L14) 的两个独立程序只接收 $n,S$，每个程序都承担自己的启动成本。前者写出首一关系、根、归一化因子和轴表，用时 $O((HeL)^k)$。后者写出权重，含启动用时 $O(N(HeL)^k)$。各自的 $k$ 固定。[`period_absorb`](BSV2/LambdaUniformCost.lean#L22) 证明后者在合法的整个分辨率区间上为 $o(S)$。[`full_exact`](BSV2/SpectralMain.lean#L109) 连接变换和总和恢复。

实际构造将剩余域的最小多项式逐系数作首一提升。记商环中变量的像为 $\eta$，模数为 $p^{d+1}$，全部所需阶的公倍数为 $J$。用 $\eta$ 的幂作坐标基，$N\mid J$ 时的相位为 $(\eta^{p^d})^{J/N}$。这两种元素各有用途，见 [`gen_eq`、`root_eq`](BSV2/SeedDesign.lean#L87) 与 [`ring_ok`](BSV2/SeedLift.lean#L41)。程序无需枚举整个剩余域。

[`primitive_basis`](BSV2/SeedHensel.lean#L51) 也给出原稿所需的生成元。令 $D=L\varphi(a_*)$，则 $\xi=\eta^{p^{D(d+1)}}$ 是唯一模 $p$ 同余于 $\eta$ 且满足 $\xi^J=1$ 的元素，阶恰为 $J$。它的前 $e$ 个幂从 $1$ 起构成同阶自由基。[换基证明](BSV2/PowerBasisLift.lean) 利用新旧基变换之差的幂零性。实际程序使用的相位等于 $(\xi^{p^d})^{J/N}$，因而无须执行换基，也不单独断言对逐级 Hensel 提升实现的计时。

## 稠密、稀疏和精确补漏

**多项式门表。** [短乘法程序](BSV2/LunaSelectPolyUnitProduct.lean) 生成[分层记录](BSV2/LunaSpacePolyListBase.lean)，[读回定理](BSV2/LunaSectionPolyRead.lean) 恢复各层系数和配对，[`Plan.bilinear`](BSV2/LunaRatePolyCost.lean#L40) 证明对应双线性电路的门数。这里采用每层共用信息的表示。

**门数与字时间。** [`DenseBound`](BSV2/ListedGridPaper.lean#L21) 和 [`Layout.read`](BSV2/LunaRateDenseStorageLayout.lean#L59) 支持任意选定的一组轴及任意连续的层区间。这里的门表有表头、逐层记录、可复用的剪切页和单项层页，每个副本可读出相同的接线。生成时间按实际写出的分层表示计为 $V(HeL)^{O(1)}$。不额外声称在同一次执行中还输出一份全局展开的逐门四字表。对一般输入域，物理执行要求初始寄存器和内存能以所选字长表示，[`fits_iff`](BSV2/LunaRateDenseUnitCore.lean#L22) 刻画这个条件。主算法的契约直接量化有限字初态。

一般稀疏子问题约定每条轴的长度为正，允许零条轴、零层和空支撑。支撑用地址位图给出，见 [`Input`](BSV2/GridRunInput.lean#L13)。对每个请求，需要由轴序号、层号、位置查到来源、可选配对及标量坐标。主算法使用自己的生成程序证明这些接口。

[`flat_sparse_of_shear` 与 `flat_sparse`](BSV2/FlatSparse.lean#L57) 还允许直接给出两个普通生成程序。[头表](BSV2/LunaReachFlatMeta.lean) 记录层数、轴数、秩、各轴长度和首一多项式的低位系数。[矩形表](BSV2/LunaScaleFlatLocalRows.lean) 按层、轴、轴上位置排列，每条记录有 $e+2$ 个字，保存来源、配对和标量的 $e$ 个坐标。每条轴用已知的共同步长，缺少配对时以轴长作标记。

[`WritesArray`](BSV2/GeneratedArray.lean#L12) 要求每个生成器从两个可计算的标量参数和任意初始内存出发，以局部规模的多项式时间在私有区写出给定数组。各程序可以使用宽字，修改的地址限于局部规模的多项式长度。[`SourceRuns.get_wide`](BSV2/LunaMovesFlatWideGet.lean#L39) 允许移动私有区、重新运行并取一个字。[`generated_local_tables`](BSV2/FlatGridInput.lean#L15) 由实际写出的数据和逐字段正确性推出所有查询接口。这个充分条件明确规定了表的编码、步长和可用参数，不要求算法把任意未知格式转换成这套表示。

[原始尺寸条件](BSV2/LunaSectionGridPadBounds.lean) 写出 $g\le H$、$\log N=O(H)$、$0\le h\le H$、共同支撑至多 $N2^{-h}$、$r\ge2^{\ell^8}$、$\log r=\ell^{O(1)}$ 及局部规模限制。空程序可补一个恒等层，轴数可用单点轴补齐。与论文一样，稀疏子问题给定支撑，并要求局部操作及索引可有效产生。具体用 `Ext`、`Atlas` 和 `LocalTables` 表述。证明不把任意不可计算的局部表当成免费输入。

令 $A=\min\{H^\alpha,(H/(1+h))^{2\alpha}\}$。原始坐标的门数为 $O(Ner A\ell^k)$，对应的 [`Original.time`](BSV2/GridRunUnpack.lean#L48) 费用为 $O(Ner A\ell^{k'}/H)$。这里输入组数的下界允许吸收生成费用。正向产生全体输出，反向只需共同支撑上的输出。[`UnitScalarResult`](BSV2/LunaReachSparseUnit.lean#L24) 同时给出宏步和单步执行。`UnitSparseTheorem` 分别给出双向电路和运行时间证明。程序按阶段生成并重用局部记录，计入其实际总时间。该定理不要求运行时把门数证明中存在的整张稀疏电路另外写入内存，也没有单独声明以 $N(HeL)^{O(1)}$ 时间导出整张电路。主算法另证具体支撑与具体局部表的准备，不能仅凭稀疏定理省略这一阶段。

**标签和窗口。** [`Labels`](BSV2/Labels.lean#L14) 证明主项不会多算，漏项都在 $W=\lceil 8n/S\rceil$ 的窗口中，用模 64 的常数类判别。独立程序的 [`concreteMidLabels`](BSV2/LunaEdgesLabelsConcrete.lean#L23) 可建一次表反复查询。主程序采用 [`Grid.labels`](BSV2/Grid.lean#L114)，通过 [`write_tags`](BSV2/RAMTagRows.lean#L88) 与 [`prepare_ok`](BSV2/RAMGridProgram.lean#L70) 生成数据，按自身费用计时。二者都满足标签引理所用的精度条件，具体舍入值可以不同。[`usingLabels_exact`](BSV2/Algorithm.lean#L103) 给出最终和式相等。

**请求及转置。** [例外集合](BSV2/BoundaryExceptions.lean) 有 $H^2\sum\tau(v)^2\le99W$。其余请求使用 [遍历计数](BSV2/BoundaryPackets.lean)、[批量向量编码](BSV2/LunaSpacePacketBatch.lean)、[实际读取](BSV2/LunaEdgesPacketRead.lean)、[建表](BSV2/BundleBuild.lean)、[请求值](BSV2/BundleTable.lean) 与 [反向累加](BSV2/BundleReverse.lean)。[`split_charge_le`](BSV2/LunaSectionPacketSplit.lean#L30) 对 $W\ge m$ 给出拆分费用，[`split_window_bigO`](BSV2/LunaSectionPacketWindow.lean#L41) 单独给出 $S=m$ 时普通分支的拆分上界。[`exceptional_sum`](BSV2/DirectLoop.lean#L58) 的例外费用与普通部分在 [`packet_sum`](BSV2/DirectTime.lean#L24) 合并。[`Site.process_ok`](BSV2/DirectRun.lean#L21) 和 [`Space.ask_ok`](BSV2/RecoverQuery.lean#L41) 给出真实执行，[`Recovery.bound`](BSV2/RecoverRates.lean#L12) 控制包含补漏的恢复阶段。用可变 $S$ 时，仍按真实窗口计价。

## 附录 A 的有效性与一致性

**固定环、固定指数。** 证明覆盖附录所需的有限局部扩环以及基数 2、3。论文引用的外部预印本在无限环上的一般定理不在这次形式化的范围内。 [`kernel_units`](BSV2/KernelRadixUnit.lean#L29) 的有限程序只接收深度 $k$。它生成门数、每门四个字段和有序的输出引用。生成时间至多 $160\lambda^k(k+2)^d$ 个单步，门数至多 $C\lambda^k(1+k)^\theta$。$C,d$ 和固定编码可以依赖环及指数。声明没有把任意环或实指数的编码当成运行时输入。

谱预测与检验可从 [尾部界](BSV2/AppendixTail.lean)、[低次预测](BSV2/AppendixPrediction.lean)、[矩阵预测](BSV2/AppendixMatrix.lean)、[幂修复](BSV2/AppendixLocal.lean)、[校验恢复](BSV2/AppendixPlan.lean) 和 [插值点](BSV2/AppendixLift.lean) 追踪。形式化采用 [矩形分解](BSV2/AppendixRectangles.lean) 和 [正交探针](BSV2/AppendixEmbed.lean) 实现部分中间构造。随后由 [有限脚本](BSV2/AppendixFiniteScript.lean)、[调用计数](BSV2/AppendixCount.lean)、[递归界](BSV2/AppendixRate.lean) 和 [实际门表生成](BSV2/KernelRadixEmit.lean) 得出固定基数上界。

**实际剪切源。** 卷积程序经 [`engine_exists`](BSV2/AppendixEngineExists.lean#L73) 和 [`ofCompiler`](BSV2/LunaSectionShearCompiler.lean#L9) 产生剪切。奇素数用基环和基数 2。$p=2$ 时使用 [`mod2_lift`](BSV2/FixedRings.lean#L23) 构造次数在 1 到 6 之间的首一扩环及三次、九次相位，再用 [三元配方](BSV2/AppendixTwinRecipe.lean)。这条路线只需相应单位与阶的证书，未要求得到原文所列的同一六次多项式或相同的中间矩阵。这里的固定小环、附录内的插值环和随 $n$ 改变的主变换扩环各有不同用途。

**同一程序处理全部规模。** 固定 $\theta$ 的生成命题单独不能给出一致结论。形式化用 [有限证书](BSV2/AppendixSearch.lean)、[预算内选取](BSV2/AppendixUniformCharge.lean)、[带指数计数的验证器](BSV2/LunaSectionSlowVerifier.lean) 和 [实际选择表达式](BSV2/RAMStage.lean) 取代原文逐位模拟的写法。证书内部使用带余量的整数不等式。实际有 $3^{j(n)}\le\operatorname{spent}(j(n))\le\ell$ 及 $j(n)\to\infty$。[`adaptive_choice`](BSV2/PaperChoice.lean#L32) 还给出分辨率取整。搜索、验证、地址和门表生成都包含在预算里。这里证明了同一程序的统一界，没有假定所有固定指数算法的隐常数一致。
