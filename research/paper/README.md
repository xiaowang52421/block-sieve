# 固定模数下块筛卷积的近线性字时间算法（第二版）

**王祎慜（xiaowang5242）** · 6.3Astra Algorithm Research · [版权与引用](https://github.com/xiaowang52421/block-sieve/blob/2026-12-27.1/COPYRIGHT.md)

建议先阅读第 1 节和第 7 节。第二版在保留第一版 S=m 推导的基础上，平衡主变换与精确修正的费用。即使只用经典逐轴剪切，也有四分之一对数幂乘以若干次双对数的上界。第 3 节证明稀疏变换，附录 A.7 专门说明如何得到一个无需输入 ε 的单一算法。

## 文件

- `paper.pdf` 为 27 页完整版，含时间汇总、固定基数 Fourier 上界的局部环推导、单一算法和有限核验说明。
- `short.pdf` 为 19 页正文版，直接引用已有的固定基数定理。
- `source/paper.tex` 和 `source/short.tex` 为编译入口，其余 TeX 文件由它们直接或间接引用。参考文献在 `source/references.tex`。
- `source/review.md` 为独立审查报告，列出证明依赖、费用核对、验证范围和剩余损失。
- `source/verify.py` 为有限检查入口，`algebra.py`、`sparse_checks.py`、`block_checks.py`、`kernel_checks.py` 是其本地模块。`checks.txt` 为一次完整运行的实际输出。
- `source/LocalChecks.lean` 是仅依赖 Std 的局部形式证明。核验程序为 `audit_lean.py`，其输出为 `lean-checks.txt`。
- `SHA256SUMS.txt` 记录随附文件的 SHA-256 值。

新版汇总了 1954 个商值对照结果，并用 Lean 检查了包括辅助引理在内的 72 个局部命题。

正文是研究稿。定理适用于固定模数、确定性字 RAM、所有前缀表项显式输入和输出的模型，预处理计时。尚未得到严格线性上界。有限检查脚本侧重代数和索引的正确性，没有实现巨大有限模板的全部渐近构造。

## 复现检查

进入 `source` 子目录执行下列命令。只用 Python 标准库，本次在 Python 3.14 上运行。保留断言，不要启用优化模式。

```text
python -B -X utf8 verify.py
```

末行应为 `PASS`。随机种子固定。不同 Python 版本的抽样细节可能影响内部计数，正确性断言仍应全部成立。

## Lean 核验

在 `source` 目录使用 Lean 4.36.0 运行以下命令。首行仅检查本地证明，第二行还会打印全部公理依赖，不需要 Mathlib。

```text
lean -DwarningAsError=true LocalChecks.lean
python -B -X utf8 audit_lean.py
```

若 Lean 未加入 PATH，可给第二行追加 `--lean "完整可执行文件路径"`。已验证的命题边界见审查报告。

## 编译

使用支持 XeTeX 的 TeX 环境。本文指定 Windows 字体 SimSun、SimHei、KaiTi、Times New Roman、Arial 和 Consolas。
其他平台可按需在 `paper.tex` 中替换为已安装的中西文字体，分页可能随字体变化。

进入 `source` 目录，创建空的 `build` 子目录后，使用 Tectonic 执行

```text
tectonic -X compile --outdir build --untrusted paper.tex
tectonic -X compile --outdir build --untrusted short.tex
```

亦可使用 XeLaTeX 对两个入口分别编译两遍。不需要 BibTeX、外部图片或其他工作区文件。PDF 链接直接指向对应文献或带固定修订号的源码。
