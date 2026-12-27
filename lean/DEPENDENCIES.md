# 主定理的实际依赖

[证明对照](PROOF_MAP.md) · [检查程序](Dependencies.lean) · [核验方法](VERIFY.md) · [运行记录](VERIFICATION.txt)

下面的路径来自 Lean 读到的声明类型、定义体、证明和归纳类型相关规则。每个箭头表示左边的声明直接引用了右边的声明。中间可能经过正确性、时间或规模估计，因此路径不表示运行时调用栈。一个模块出现在导入列表中，单凭这一点不能推断它参与了证明。

## 12 个入口分别检查什么

对每个入口，程序检查 23 个指定声明的依赖状态，并逐一检查是否用到指定的 30 个快速 Fourier 模块，合计 636 项判断。表内“有”表示所列组中每个目标均须出现，“无”表示每个目标都须缺席。

| 入口 | 经典 2 项 | 自适应 11 项 | 数论 6 项 | 固定映像 2 项 | 升序转换 2 项 | 快速模块 30 项 |
|---|---|---|---|---|---|---|
| [`RAM.Machine.UnitStep.classical`](BSV2/UnitStepMain.lean#L10) | 有 | 无 | 有 | 无 | 无 | 无 |
| [`Paper.classical_algorithm`](BSV2/PaperClassical.lean#L9) | 有 | 无 | 有 | 无 | 无 | 无 |
| [`Paper.quarter`](BSV2/PaperBounds.lean#L17) | 有 | 无 | 有 | 无 | 无 | 无 |
| [`Paper.quarter_rom`](BSV2/PaperExecution.lean#L11) | 有 | 无 | 有 | 有 | 无 | 无 |
| [`RAM.Ascending.quarter`](BSV2/AscendingBounds.lean#L11) | 有 | 无 | 有 | 有 | 有 | 无 |
| [`RAM.Machine.UnitStep.uniform`](BSV2/UnitStepMain.lean#L23) | 无 | 有 | 有 | 无 | 无 | 有 |
| [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) | 无 | 有 | 有 | 无 | 无 | 有 |
| [`Paper.single`](BSV2/PaperBounds.lean#L28) | 无 | 有 | 有 | 无 | 无 | 有 |
| [`Paper.main`](BSV2/PaperBounds.lean#L45) | 无 | 有 | 有 | 无 | 无 | 有 |
| [`Paper.single_rom`](BSV2/PaperExecution.lean#L24) | 无 | 有 | 有 | 有 | 无 | 有 |
| [`RAM.Ascending.single`](BSV2/AscendingBounds.lean#L23) | 无 | 有 | 有 | 有 | 有 | 有 |
| [`RAM.Ascending.main`](BSV2/AscendingBounds.lean#L39) | 无 | 有 | 有 | 有 | 有 | 有 |

两条路线都追踪到了一致选参、平均值估计和带例外角色的单边估计。下表只说明所列声明和模块的依赖状态。它不排除两种实现共享其他代数、编译或执行代码。

### 指定声明

**经典剪切**

[`Main.staged_classical`](BSV2/RAMPrimePrograms.lean#L19) · [`Provider.classical_valid`](BSV2/AppendixScaleFactoryStandard.lean#L27)

**自适应剪切与生成**

[`Main.staged_adaptive`](BSV2/RAMPrimePrograms.lean#L25) · [`Provider.adaptive_valid`](BSV2/AppendixScaleFactoryAdaptive.lean#L39) · [`Gen.machines_exist`](BSV2/AppendixEngineExists.lean#L80) · [`Gen.suite_exists`](BSV2/AppendixUniformSearch.lean#L19) · [`Bank.compilers`](BSV2/AppendixBankProgram.lean#L55) · [`Gen.engine_exists`](BSV2/AppendixEngineExists.lean#L73) · [`Gen.accepted`](BSV2/AppendixSearch.lean#L50) · [`Engine.table_correct`](BSV2/AppendixEngine.lean#L69) · [`Engine.selected_correct`](BSV2/AppendixUniformCharge.lean#L71) · [`Gen.compile_good`](BSV2/AppendixGenerate.lean#L40) · [`Gen.generated`](BSV2/AppendixGenerate.lean#L76)

**选参与数论**

[`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41) · [`Primes.sharp_supply`](BSV2/APRSharpEnd.lean#L11) · [`Primes.one_sided`](BSV2/APRVaughan.lean#L15) · [`Primes.mean_bound`](BSV2/APRSharpEnd.lean#L8) · [`VaughanMeanValue.vaughanMeanValue`](vendor/BombieriVinogradov/Assembly/VaughanMeanValue/RealEndpoint/Main.lean#L18) · [`SiegelWalfisz.characterChebyshevExceptional`](vendor/BombieriVinogradov/Assembly/SiegelWalfisz/CharacterEstimate/ExceptionalMain.lean#L33)

**固定指令映像**

[`Paper.stored_image`](BSV2/PaperROM.lean#L23) · [`StaticROM.stepROM_eq`](BSV2/LunaMovesStaticROMStep.lean#L85)

**升序转换**

[`Ascending.unpack_ok`](BSV2/LunaReachAscending.lean#L37) · [`Ascending.pack_ok`](BSV2/LunaReachAscending.lean#L56)

### 快速 Fourier 模块

[`AppendixEngine`](BSV2/AppendixEngine.lean) · [`AppendixEngineExists`](BSV2/AppendixEngineExists.lean) · [`AppendixSearch`](BSV2/AppendixSearch.lean) · [`AppendixUniformCharge`](BSV2/AppendixUniformCharge.lean) · [`AppendixGenerate`](BSV2/AppendixGenerate.lean)

[`AppendixBank`](BSV2/AppendixBank.lean) · [`AppendixBankProgram`](BSV2/AppendixBankProgram.lean) · [`AppendixUniformSearch`](BSV2/AppendixUniformSearch.lean) · [`AppendixFiniteScript`](BSV2/AppendixFiniteScript.lean) · [`AppendixPencilScript`](BSV2/AppendixPencilScript.lean)

[`AppendixRepairScript`](BSV2/AppendixRepairScript.lean) · [`AppendixSaving`](BSV2/AppendixSaving.lean) · [`AppendixRate`](BSV2/AppendixRate.lean) · [`AppendixPrediction`](BSV2/AppendixPrediction.lean) · [`AppendixFactors`](BSV2/AppendixFactors.lean)

[`AppendixMatrix`](BSV2/AppendixMatrix.lean) · [`AppendixAmplify`](BSV2/AppendixAmplify.lean) · [`AppendixPlan`](BSV2/AppendixPlan.lean) · [`AppendixSubspace`](BSV2/AppendixSubspace.lean) · [`AppendixOrthogonal`](BSV2/AppendixOrthogonal.lean)

[`AppendixShared`](BSV2/AppendixShared.lean) · [`AppendixLabels`](BSV2/AppendixLabels.lean) · [`AppendixBinomial`](BSV2/AppendixBinomial.lean) · [`AppendixRule`](BSV2/AppendixRule.lean) · [`AppendixRecurrence`](BSV2/AppendixRecurrence.lean)

[`AppendixChannelScripts`](BSV2/AppendixChannelScripts.lean) · [`AppendixSpectralScript`](BSV2/AppendixSpectralScript.lean) · [`AppendixKernel`](BSV2/AppendixKernel.lean) · [`AppendixDFT`](BSV2/AppendixDFT.lean) · [`AppendixShearTable`](BSV2/AppendixShearTable.lean)

## 两个算法入口的 25 条证明路径

检查程序从每个入口沿已使用的常量广度优先搜索，遇到同一声明时只保留首次记录的前驱。这里列出两个算法入口到各自要求出现的指定声明的一条路径。点击任一节点可直接查看它的 Lean 声明。

### 经典算法 · [`Paper.classical_algorithm`](BSV2/PaperClassical.lean#L9)

1. [`Paper.classical_algorithm`](BSV2/PaperClassical.lean#L9) → [`Main.staged_classical`](BSV2/RAMPrimePrograms.lean#L19)

2. [`Paper.classical_algorithm`](BSV2/PaperClassical.lean#L9) → [`Main.staged_classical`](BSV2/RAMPrimePrograms.lean#L19) → [`Provider.classical_valid`](BSV2/AppendixScaleFactoryStandard.lean#L27)

3. [`Paper.classical_algorithm`](BSV2/PaperClassical.lean#L9) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41)

4. [`Paper.classical_algorithm`](BSV2/PaperClassical.lean#L9) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41) → [`Primes.sharp_supply`](BSV2/APRSharpEnd.lean#L11)

5. [`Paper.classical_algorithm`](BSV2/PaperClassical.lean#L9) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41) → [`Primes.sharp_supply`](BSV2/APRSharpEnd.lean#L11) → [`Primes.sharp_supply_of_mean`](BSV2/APRVaughan.lean#L19) → [`Primes.one_sided`](BSV2/APRVaughan.lean#L15)

6. [`Paper.classical_algorithm`](BSV2/PaperClassical.lean#L9) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41) → [`Primes.sharp_supply`](BSV2/APRSharpEnd.lean#L11) → [`Primes.mean_bound`](BSV2/APRSharpEnd.lean#L8)

7. [`Paper.classical_algorithm`](BSV2/PaperClassical.lean#L9) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41) → [`Primes.sharp_supply`](BSV2/APRSharpEnd.lean#L11) → [`Primes.mean_bound`](BSV2/APRSharpEnd.lean#L8) → [`VaughanMeanValue.vaughanMeanValue`](vendor/BombieriVinogradov/Assembly/VaughanMeanValue/RealEndpoint/Main.lean#L18)

8. [`Paper.classical_algorithm`](BSV2/PaperClassical.lean#L9) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41) → [`Primes.sharp_supply`](BSV2/APRSharpEnd.lean#L11) → [`Primes.sharp_supply_of_mean`](BSV2/APRVaughan.lean#L19) → [`Primes.one_sided`](BSV2/APRVaughan.lean#L15) → [`SiegelWalfisz.characterChebyshevExceptional`](vendor/BombieriVinogradov/Assembly/SiegelWalfisz/CharacterEstimate/ExceptionalMain.lean#L33)

### 单一自适应算法 · [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24)

1. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Main.staged_adaptive`](BSV2/RAMPrimePrograms.lean#L25)

2. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Main.staged_adaptive`](BSV2/RAMPrimePrograms.lean#L25) → [`Provider.adaptive_valid`](BSV2/AppendixScaleFactoryAdaptive.lean#L39)

3. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Gen.machines_exist`](BSV2/AppendixEngineExists.lean#L80)

4. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Gen.suite_exists`](BSV2/AppendixUniformSearch.lean#L19)

5. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Bank.compilers`](BSV2/AppendixBankProgram.lean#L55)

6. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Gen.machines_exist`](BSV2/AppendixEngineExists.lean#L80) → [`Gen.engine_exists`](BSV2/AppendixEngineExists.lean#L73)

7. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Gen.machines_exist`](BSV2/AppendixEngineExists.lean#L80) → [`Gen.engine_exists`](BSV2/AppendixEngineExists.lean#L73) → [`Gen.two_engine`](BSV2/AppendixEngineExists.lean#L18) → [`Gen.accepted`](BSV2/AppendixSearch.lean#L50)

8. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Main.staged_adaptive`](BSV2/RAMPrimePrograms.lean#L25) → [`Provider.adaptive_valid`](BSV2/AppendixScaleFactoryAdaptive.lean#L39) → [`Bank.eventual_compatibility`](BSV2/AppendixCubeCoefficients.lean#L39) → [`Cache.uniform`](BSV2/AppendixCubeCoefficients.lean#L35) → [`Cache.paid`](BSV2/AppendixCubeLaw.lean#L63) → [`Book.good`](BSV2/AppendixBank.lean#L74) → [`Engine.selected_correct`](BSV2/AppendixUniformCharge.lean#L71) → [`Engine.table_correct`](BSV2/AppendixEngine.lean#L69)

9. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Main.staged_adaptive`](BSV2/RAMPrimePrograms.lean#L25) → [`Provider.adaptive_valid`](BSV2/AppendixScaleFactoryAdaptive.lean#L39) → [`Bank.eventual_compatibility`](BSV2/AppendixCubeCoefficients.lean#L39) → [`Cache.uniform`](BSV2/AppendixCubeCoefficients.lean#L35) → [`Cache.paid`](BSV2/AppendixCubeLaw.lean#L63) → [`Book.good`](BSV2/AppendixBank.lean#L74) → [`Engine.selected_correct`](BSV2/AppendixUniformCharge.lean#L71)

10. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Bank.compilers`](BSV2/AppendixBankProgram.lean#L55) → [`Bank.compiler_exists`](BSV2/AppendixBank.lean#L91) → [`Emit.generate_command`](BSV2/AppendixGenerator.lean#L37) → [`Parameters.generate`](BSV2/AppendixGenerator.lean#L28) → [`Parameters.fourier`](BSV2/AppendixFourierPages.lean#L16) → [`Parameters.write`](BSV2/AppendixStock.lean#L70) → [`Parameters.step`](BSV2/AppendixStock.lean#L57) → [`Available.compile`](BSV2/AppendixIndexedCompile.lean#L68) → [`Gen.compile_good`](BSV2/AppendixGenerate.lean#L40)

11. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Bank.compilers`](BSV2/AppendixBankProgram.lean#L55) → [`Bank.compiler_exists`](BSV2/AppendixBank.lean#L91) → [`Emit.generate_command`](BSV2/AppendixGenerator.lean#L37) → [`Parameters.generate`](BSV2/AppendixGenerator.lean#L28) → [`Parameters.fourier`](BSV2/AppendixFourierPages.lean#L16) → [`Parameters.write`](BSV2/AppendixStock.lean#L70) → [`Job.table_fit`](BSV2/AppendixPageBounds.lean#L28) → [`Job.table_count`](BSV2/AppendixPageBounds.lean#L18) → [`Gen.generated`](BSV2/AppendixGenerate.lean#L76)

12. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41)

13. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41) → [`Primes.sharp_supply`](BSV2/APRSharpEnd.lean#L11)

14. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41) → [`Primes.sharp_supply`](BSV2/APRSharpEnd.lean#L11) → [`Primes.sharp_supply_of_mean`](BSV2/APRVaughan.lean#L19) → [`Primes.one_sided`](BSV2/APRVaughan.lean#L15)

15. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41) → [`Primes.sharp_supply`](BSV2/APRSharpEnd.lean#L11) → [`Primes.mean_bound`](BSV2/APRSharpEnd.lean#L8)

16. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41) → [`Primes.sharp_supply`](BSV2/APRSharpEnd.lean#L11) → [`Primes.mean_bound`](BSV2/APRSharpEnd.lean#L8) → [`VaughanMeanValue.vaughanMeanValue`](vendor/BombieriVinogradov/Assembly/VaughanMeanValue/RealEndpoint/Main.lean#L18)

17. [`Paper.uniform_algorithm`](BSV2/PaperAdaptive.lean#L24) → [`Paper.assemble`](BSV2/PaperAssemble.lean#L11) → [`Recovery.overhead_ok`](BSV2/RAMAssembly.lean#L35) → [`Preparation.executes`](BSV2/RAMBootstrap.lean#L37) → [`RAM.initialize_ok`](BSV2/RAMPreamble.lean#L50) → [`RAM.parameter_eventually`](BSV2/RAMDiscover.lean#L41) → [`Primes.sharp_supply`](BSV2/APRSharpEnd.lean#L11) → [`Primes.sharp_supply_of_mean`](BSV2/APRVaughan.lean#L19) → [`Primes.one_sided`](BSV2/APRVaughan.lean#L15) → [`SiegelWalfisz.characterChebyshevExceptional`](vendor/BombieriVinogradov/Assembly/SiegelWalfisz/CharacterEstimate/ExceptionalMain.lean#L33)

## 检查范围

声明追踪会记录从工程抵达第三方库的边界常量。只有可能直接或间接导入本工程的模块才会继续展开。这使得能检查上面的 30 个本地模块及直接引用的第三方定理。全量公理审计独立进行，追溯传递公理时不使用这个模块边界。

更换证明时，依赖路径的中间节点和先后次序可能变化。复核时以运行 [`Dependencies.lean`](Dependencies.lean) 产生的 `PATH` 与 `DEPENDENCY` 行为准。
