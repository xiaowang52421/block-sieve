# 竞赛版的独立复核

下列命令都从包的根目录执行。运行需要 GNU C++23 和 Python 3.10 以上，脚本只使用标准库。正式求解只需要 [R6.2 的单文件](../release/r6p2/AstraHybrid.cpp)。

## 先检验报告和默认输出

```sh
python -B -X utf8 audit/check_report.py
python -B -X utf8 recheck.py r6p2 --large --grid
python -B -X utf8 audit/extremes.py --full --out local-extremes.csv
python -B -X utf8 audit/slots.py
```

第一条核对封版 SHA-256、轮换顺序、输出散列、分位表和外部检查计数。第二条把正式单文件置于检查模式运行。`--large` 增加最大规模表，`--grid` 增加全部固定长度区间和临界值检查。

第三条从独立的 [extreme_cases.cpp](extreme_cases.cpp) 构造输入、真值，调用两次单文件程序，分别经过标准文件流和管道。输出文件必须是未使用的新路径。去掉 `--full` 可做较短版本。脚本运行时逐组生成和删除临时数据，不需要保留大文件。第四条用 Python 的任意精度整数计算混合轴压缩槽的精确结果，再以带断言和溢出陷阱的 AVX2 程序比对。

## 另开重型检查

这两项在诊断模式中主动改变参数，不能与默认用时混用。在 Linux 或 MSYS2 终端中可以按下列方式运行，PowerShell 中同样可用。若使用 MinGW 且没有相应动态库，可在编译行增加 `-static`。

```sh
g++ -std=c++23 -O2 -march=native -DCHECK_R6P2 audit/check_axes.cpp -o axes.exe
./axes.exe
g++ -std=c++23 -O2 -march=native -DCHECK_R6P2 audit/check_full_lift.cpp -o lift.exe
./lift.exe
```

- `axes.exe` 默认依次运行六个单点，也可用 `./axes.exe 4` 单跑真实 11 轴、16 类标签的用例。记录中的峰值是每个编号单独启动进程测得。第 3 和第 6 号为人工标签压力，其余四个取真实标签。预期各项带有 `OK`。
- `lift.exe` 只把阈值改到 $A=1$，在 $n=996469412672$ 上运行完整折回及大坐标转置，独立双曲线法逐项检查。参考运行约三分钟。预期 1,996,465 个输出全部相等，并出现第二低位扣除。
- 对应记录见 [axes.txt](../release/r6p2/axes.txt) 及 [full-lift.txt](../release/r6p2/full-lift.txt)。运行时间及工作集由原实验的进程外监测附加，程序本身输出检查计数。

## 复现计时

若要重跑程序间对照，先在本地准备用户自己的 [V7 对应提交](https://judge.yosupo.jp/submission/427343) 的 `v7.cpp`，或者使用[公开记录](https://v3.api.judge.yosupo.jp/submissions/427343) 的本地 JSON 文件替换命令中的 `v7.cpp`。所附脚本不访问网络。它会先验证原始源码的 LF 规范化 SHA-256，再生成 Windows 对照文件。V7 原始全文没有打入本包。

下面是 Windows PowerShell 的主实验。选择尚不存在的输出目录。各版本均为本地编译，完整六版实验约需几分钟。

```powershell
$ErrorActionPreference = "Stop"
New-Item -ItemType Directory -Path local-check
python -B -X utf8 normalize_v7.py v7.cpp local-check/normalized.cpp
if ($LASTEXITCODE -ne 0) { throw "V7 源码验证失败" }
$flags = @("-std=c++23","-O2","-DEVAL","-DONLINE_JUDGE","-march=native","-static")
g++ @flags generate.cpp -o local-check/gen.exe
if ($LASTEXITCODE -ne 0) { throw "生成器编译失败" }
g++ @flags local-check/normalized.cpp -o local-check/normalized.exe
if ($LASTEXITCODE -ne 0) { throw "V7 编译失败" }
foreach ($id in @("r2","r4","r5","r6","r6p2")) {
    g++ @flags "release/$id/AstraHybrid.cpp" -o "local-check/$id.exe"
    if ($LASTEXITCODE -ne 0) { throw "编译失败 $id" }
}
python -B -X utf8 bench.py --gen local-check/gen.exe --program local-check/normalized.exe --program local-check/r2.exe --program local-check/r4.exe --program local-check/r5.exe --program local-check/r6.exe --program local-check/r6p2.exe --out local-check/wall.csv --sizes many 100000000 10000000000 100000000000 458162758193 594000000000 799999999999 999999999989 1000000000000 --repeat 18
if ($LASTEXITCODE -ne 0) { throw "程序输出不一致或运行失败" }
python -B -X utf8 summarize.py local-check/wall.csv
```

AVX2 补测把 V7 和 R6.2 的 `-march=native` 同时替换为 `-mavx2 -mbmi2 -mlzcnt`，只保留两版，以 `--sizes many 10000000000 458162758193 1000000000000 --repeat 10` 运行。

进程内计时只比较 V7、R6.2 和临时关闭中央分支的 R6.2。脚本先核对 V7 源码，再提取求解函数。每轮对照所有输出，另外核对主实验输出散列。

```sh
python -B -X utf8 audit/kernel.py v7.cpp --out local-kernel.csv
python -B -X utf8 summarize.py local-kernel.csv
```

## 核对分文件实现

主文件可以由相同的模块重新打包。下面只写新文件，不修改封版。最后一步应显示 `True`。

```sh
python -B -X utf8 bundle.py local-combined.cpp
python -B -c "from pathlib import Path; print(Path('local-combined.cpp').read_bytes()==Path('release/r6p2/AstraHybrid.cpp').read_bytes())"
```

根目录的 `check_mixed.cpp`、`check_lifts.cpp`、`check_band.cpp`、`check_io.cpp` 等直接编译即可。完整 NTT 检查运行 `check_ntt.exe 23`，定点测试运行 `check_word_fft.exe 17`，末标签与第二低位回归运行 `check_heavy.exe --full`。编译时使用与单文件相同的参数。旧版的纯整数低轴实现仅为了 `check_area.cpp` 的交叉校验保留，不参与正式入口。
