# 块筛卷积竞赛资料

**王祎慜（xiaowang5242）** · 6.3Astra Algorithm Research · [版权与引用](https://github.com/xiaowang52421/block-sieve/blob/2026-12-27.1/COPYRIGHT.md)

**直接使用 [R6.2 单文件](release/r6p2/AstraHybrid.cpp)。** GNU C++23，x86-64，至少支持 AVX2、BMI2、LZCNT，无第三方库。输入与运行示例见 [快速说明](release/r6p2/README.md)。

本机最大数据上，已有 V7 和 R6.2 的 18 轮中位用时为 135.474 与 118.623 毫秒。额外的求解内核实验显示，竞赛上限内最大的收益来自复用相同商值和改善访问次序。强制关闭中央分支的版本在本机最大数据略快，但若把中央分支永久去除，渐近时间会回到 $\Theta(n^{2/3})$。

可扩展 word RAM 算法的候选上界为 $O(\sqrt{n\log n\log\log n})$ 时间、$O(\sqrt n)$ 字空间。它尚未达到严格的 $O(\sqrt n)$ 时间。文件与结果均只作本地核对，未提交在线评测。

- [完整算法、证明及模型](release/r6p2/算法与证明.md)
- [竞赛对照与重型压力核验](release/r6p2/核验说明.md)
- [复核命令](audit/README.md)
- [完整程序计时](release/r6p2/quartiles.md)
- [进程内求解对照](release/r6p2/kernel.md)

`blockconv.cpp` 是独立的交叉校验程序。目录中较早版本的源文件用于复现实验。只需编译最新单文件便可计算答案。
