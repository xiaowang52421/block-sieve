# 从空目录复验

[主要结论](README.md) · [论文与源码对照](PROOF_MAP.md) · [本次核验记录](VERIFICATION.txt)

所有命令从这里的 `lean/` 目录执行。需要 Git、可运行 Lake 的 Lean 4.36.0 工具链、Python 3.11 或以上版本。Python 脚本只用标准库。首次准备依赖需要网络。Windows 建议选较短的目录，预留依赖仓库、Mathlib 缓存和编译对象的空间。

## 标准检查

```sh
python -B fetch_cache.py
lake env python -B -u check.py --locked --jobs 1 --examples
```

第一条命令按 [Lake 锁文件](lake-manifest.json) 取得依赖，检查固定版本和干净的 Git 工作树，准备工程用到的 Mathlib 缓存。它通过 Lean 解释器运行 Mathlib 的缓存工具。第二条命令从新的临时目录编译全部本地证明模块，再检查根模块、公理、依赖分支和独立样例。**应以最后的 `PASS ... project modules ...` 和退出码 0 为准。** 日志中间的 `OK` 与样例的 `PASS` 只表示相应阶段成功。`TIME` 各行分别给出编译、全量公理检查、分支依赖检查和样例运行的耗时。内存允许时可把 `--jobs 1` 改成 `--jobs 2`，并行检查没有依赖关系的模块。

复验所说的空目录指本项目和 `vendor/` 的 Lean 编译输出目录。Lean 工具链以及固定版本的 Mathlib 和其依赖使用已安装的库与缓存。复验没有从源码重建 Lean 编译器，也没有重新证明整个 Mathlib。

若希望保留经过检查的对象，可在第二条命令中额外加 `--objects checked`。`checked` 必须是空目录或尚不存在，已装有旧对象的目录会被拒绝。检查结束后可用同一组对象浏览定理。下面的做法适合在一个未执行过其他本项目构建的检出目录中使用。

```sh
lake env python -B -u check.py --locked --jobs 1 --examples --objects checked
```

在 `lean/` 下创建自己的 `Inspect.lean`，例如

```lean
import BSV2

#check BSV2.Paper.quarter
#check BSV2.Paper.single
#check BSV2.Paper.main
#check BSV2.Paper.quarter_rom
#check BSV2.Paper.single_rom
#check BSV2.RAM.Ascending.quarter
#check BSV2.RAM.Ascending.single
#print axioms BSV2.Paper.main
#print axioms BSV2.Primes.apr
```

在同一目录执行

```sh
lake env python -B -c "import check,os,subprocess,pathlib; os.environ['LEAN_PATH']=os.pathsep.join(map(str,[pathlib.Path('checked').resolve(),*check.locked_paths()])); subprocess.run(['lean','Inspect.lean'],check=True)"
```

## 各项检查的含义

- [`check.py`](check.py) 递归枚举本项目及三棵随附依赖源码。读取导入有向图、检查闭包和无环性、比较 [`BSV2.lean`](BSV2.lean) 与全部顶层入口，核对随附源码映射。锁定模式只从新建对象目录和锁定的依赖对象目录导入，不读取旧项目对象。每个文件都以 `-DwarningAsError=true` 检查。
- [`Audit.lean`](Audit.lean) 遍历根模块、本项目与随附依赖的每一个本地声明，逐一收集传递公理。遇到本地公理声明或白名单之外的依赖即报错。允许的只有 `propext`、`Classical.choice` 和 `Quot.sound`。源码还单独检查未完成证明、用户公理、原生判定和跳过内核检查等禁用项。
- [`Dependencies.lean`](Dependencies.lean) 从结果声明的类型、定义体、证明、构造子和递归规则追踪常量依赖。它检查经典及自适应路线、数论依据、固定指令映像和升序读写，区分文件导入与实际声明依赖。只在可能引用项目常量的模块内继续展开，边界常量仍会记录。[主定理依赖表](DEPENDENCIES.md) 给出 12 个入口所需的判断及两个算法入口的 25 条实际证明路径。与此独立，公理检查跨越这一边界。
- 项目署名定理及引理数量是 `BSV2/` 内按源码声明行计数的结果。`CHECKED` 行来自 Lean 所见的全部目标模块，含根模块和第三方代码。定理常量还包含自动生成的证明。三种计数口径不能相互替代。
- `INPUT SHA256` 在检查开始和结束时各计算一次。输入包含全部证明源文件的模块名及内容、第三方映射、根模块、检查脚本、工具链与版本配置、审计文件和样例。每个文件先按字节计算 SHA-256。项目和第三方模块分别按保留大小写、以 `/` 分隔的相对路径排序，随后依次加入来源表与固定文件，聚合顺序见 `inventory()`。文档和编译对象不参加这项摘要。

## 有限运行与证明的区别

独立样例由 Lean 解释执行。它们核对小模数下的直接算法、有限变换、短乘法、前缀请求、分段和打包等环节。单步模拟器还用独立双重求和核对直接分支的输出。有限样例无法覆盖渐近阈值以上的任意输入。主上界来自内核检查的程序正确性、时间和极限证明。

## 版本与使用范围

工具链的提交号为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Mathlib 为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。随附的解析数论代码有独立的[版本记录、许可和逐文件来源表](vendor/Licenses/README.md)。论文的历史验证包在 [`research/paper/`](../research/paper/README.md)，其局部 Lean 证明与这里的整套工程分别检查。
