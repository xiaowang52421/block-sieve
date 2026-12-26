# R6.2 · 块筛卷积

**王祎慜（xiaowang5242）** · 6.3Astra Algorithm Research · [版权与引用](https://github.com/xiaowang52421/block-sieve/blob/2026-12-27.1/COPYRIGHT.md)

[单文件源码](AstraHybrid.cpp) 直接读取两张任意块筛前缀表，按商值升序输出整张卷积前缀表。**只需这一份 C++ 文件，无外部库、网络、预计算文件或生成步骤。** 目标为 GNU C++23，x86-64 CPU 至少支持 AVX2、BMI2、LZCNT。支持额外指令时可在编译期启用 AVX-512 路径。

## 运行

在含有源码的目录编译。Windows 环境若缺少 MinGW 运行库，可以再加 `-static`。

```sh
g++ -O2 -std=c++23 -DEVAL -DONLINE_JUDGE -march=native AstraHybrid.cpp -o block.exe
```

输入首行为测试数 $T$。每组依次给出 $n$ 和两行长度均为 $d$ 的整数。将 $\{\lfloor n/i\rfloor:1\le i\le n\}$ 去重升序得到 $a_1,\ldots,a_d$，两行分别是这些位置的前缀值 $F(a_i)$、$G(a_i)$。取 $1\le n\le10^{12}$，模数 $p=998244353$。负系数先化为 $0,\ldots,p-1$ 中的标准剩余类。按[原题](https://judge.yosupo.jp/problem/dirichlet_convolution_and_prefix_sums) 的多测方式，若 $T>1$，则为 $n=1,\ldots,10000$ 各一组。

例如 $n=10$ 时商值为 $1,2,3,5,10$。两输入都取常数函数 1 的前缀。

```text
1
10
1 2 3 5 10
1 2 3 5 10
```

每组一行对应的卷积前缀。此例输出为

```text
1 3 5 10 27
```

## 如何理解结果

- 在可随规模扩展的 $\Theta(\log n)$ 位 word RAM 上，[候选证明](算法与证明.md) 给出 $O(\sqrt{n\log n\log\log n})$ 字时间和 $O(\sqrt n)$ 字空间。这个结果没有证明严格线性时间或超线性下界，也不是原域算术门数结论。
- $10^{12}$ 的本机 18 轮独立进程实验中，V7 和本版中位用时为 135.474 与 118.623 毫秒。$10^8$ 这组本版慢 0.089 毫秒。比赛规模的优势主要来自复用商值定位等处理。详见[核验说明](核验说明.md)、[整程序计时](quartiles.md)和[剔除文本读写的内核对照](kernel.md)。从未上传或提交评测。

## 复核

在竞赛复核包根目录运行。Python 3.10 以上，仅用标准库。第一条只读，第二条临时编译封版程序并核对输出，第三条独立用任意精度整数检查保留位数、乘法和进位。

```sh
python -B -X utf8 audit/check_report.py
python -B -X utf8 recheck.py r6p2 --large --grid
python -B -X utf8 audit/slots.py
```

[外部输入与重路径复现方法](../../audit/README.md) 包括大规模强制折回、最大因子轴数、负系数和零前缀检查。若只想算题，直接编译本页的单文件即可。
