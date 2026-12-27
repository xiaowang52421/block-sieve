# 指令语义、编译、有限字长与最坏时间

[全部主题](README.md) · [论文结论对照](../PROOF_MAP.md)

114 个模块，364 条署名定理及引理。单击文件名可看完整源码，单击名称可定位到声明。

## `BSV2.RAM.FiniteWords`

| 源码 | 声明 |
|---|---|
| [LunaMovesFinite](../BSV2/LunaMovesFinite.lean) | [`liftMem_at`](../BSV2/LunaMovesFinite.lean#L24) · [`liftMem_bound`](../BSV2/LunaMovesFinite.lean#L27) · [`project_lift`](../BSV2/LunaMovesFinite.lean#L33) · [`lift_project_at`](../BSV2/LunaMovesFinite.lean#L38) · [`lift_project_regs`](../BSV2/LunaMovesFinite.lean#L42) · [`runWord_of_eval`](../BSV2/LunaMovesFinite.lean#L58) |
| [LunaMovesPeakCmd](../BSV2/LunaMovesPeakCmd.lean) | [`cmd_low_ext`](../BSV2/LunaMovesPeakCmd.lean#L8) |
| [LunaMovesPeakExpr](../BSV2/LunaMovesPeakExpr.lean) | [`LowRegs.push`](../BSV2/LunaMovesPeakExpr.lean#L10) · [`expr_low_ext`](../BSV2/LunaMovesPeakExpr.lean#L17) |
| [LunaMovesPeakRegs](../BSV2/LunaMovesPeakRegs.lean) | [`eval_projectRegs_of_peak`](../BSV2/LunaMovesPeakRegs.lean#L8) · [`runWord_of_peak`](../BSV2/LunaMovesPeakRegs.lean#L25) |
| [LunaSpaceFiniteCmd](../BSV2/LunaSpaceFiniteCmd.lean) | [`sim_bind`](../BSV2/LunaSpaceFiniteCmd.lean#L10) · [`loop_sim`](../BSV2/LunaSpaceFiniteCmd.lean#L20) · [`expr_sim`](../BSV2/LunaSpaceFiniteCmd.lean#L37) · [`cmd_sim`](../BSV2/LunaSpaceFiniteCmd.lean#L43) |
| [LunaSpaceFiniteExpr](../BSV2/LunaSpaceFiniteExpr.lean) | [`expr_out_le`](../BSV2/LunaSpaceFiniteExpr.lean#L8) · [`bind_ext`](../BSV2/LunaSpaceFiniteExpr.lean#L39) · [`loop_ext`](../BSV2/LunaSpaceFiniteExpr.lean#L43) · [`seek_ext`](../BSV2/LunaSpaceFiniteExpr.lean#L58) · [`expr_ext`](../BSV2/LunaSpaceFiniteExpr.lean#L77) |
| [LunaSpaceFiniteHeap](../BSV2/LunaSpaceFiniteHeap.lean) | [`heap_write`](../BSV2/LunaSpaceFiniteHeap.lean#L10) · [`loop_heap`](../BSV2/LunaSpaceFiniteHeap.lean#L22) · [`cmd_heap`](../BSV2/LunaSpaceFiniteHeap.lean#L34) · [`runs_heap`](../BSV2/LunaSpaceFiniteHeap.lean#L66) |

## `BSV2.RAM.Lower`

| 源码 | 声明 |
|---|---|
| [LunaEdgesLowerBasic](../BSV2/LunaEdgesLowerBasic.lean) | — |
| [LunaEdgesLowerExpr](../BSV2/LunaEdgesLowerExpr.lean) | [`seek_spec`](../BSV2/LunaEdgesLowerExpr.lean#L6) · [`exprCode_ok`](../BSV2/LunaEdgesLowerExpr.lean#L36) |
| [LunaEdgesLowerExprCode](../BSV2/LunaEdgesLowerExprCode.lean) | — |
| [LunaEdgesLowerExprCore](../BSV2/LunaEdgesLowerExprCore.lean) | [`lit_spec`](../BSV2/LunaEdgesLowerExprCore.lean#L11) · [`reg_spec`](../BSV2/LunaEdgesLowerExprCore.lean#L17) · [`load_spec`](../BSV2/LunaEdgesLowerExprCore.lean#L27) · [`op_spec`](../BSV2/LunaEdgesLowerExprCore.lean#L50) · [`Sim.guarded`](../BSV2/LunaEdgesLowerExprCore.lean#L93) · [`branch_spec`](../BSV2/LunaEdgesLowerExprCore.lean#L114) · [`save_spec`](../BSV2/LunaEdgesLowerExprCore.lean#L151) |
| [LunaEdgesLowerSeekBody](../BSV2/LunaEdgesLowerSeekBody.lean) | [`seekBody_exec`](../BSV2/LunaEdgesLowerSeekBody.lean#L32) · [`seekBody_ok`](../BSV2/LunaEdgesLowerSeekBody.lean#L44) |
| [LunaEdgesLowerSeekCode](../BSV2/LunaEdgesLowerSeekCode.lean) | [`seekCode_ok`](../BSV2/LunaEdgesLowerSeekCode.lean#L6) |
| [LunaEdgesLowerSeekLoop](../BSV2/LunaEdgesLowerSeekLoop.lean) | [`seekLoop_ok`](../BSV2/LunaEdgesLowerSeekLoop.lean#L12) |
| [LunaEdgesLowerSim](../BSV2/LunaEdgesLowerSim.lean) | [`Cfg.set_mem`](../BSV2/LunaEdgesLowerSim.lean#L18) · [`Cfg.set_same`](../BSV2/LunaEdgesLowerSim.lean#L19) · [`Cfg.set_other`](../BSV2/LunaEdgesLowerSim.lean#L21) · [`Agree.mono`](../BSV2/LunaEdgesLowerSim.lean#L25) · [`Below.mono`](../BSV2/LunaEdgesLowerSim.lean#L29) · [`Agree.keep`](../BSV2/LunaEdgesLowerSim.lean#L33) · [`Agree.push`](../BSV2/LunaEdgesLowerSim.lean#L38) · [`Below.push`](../BSV2/LunaEdgesLowerSim.lean#L46) |
| [LunaReachLowerFold](../BSV2/LunaReachLowerFold.lean) | [`foldPrefix_ticks`](../BSV2/LunaReachLowerFold.lean#L8) · [`foldPrefix_valid`](../BSV2/LunaReachLowerFold.lean#L13) · [`foldPrefix_peak`](../BSV2/LunaReachLowerFold.lean#L17) · [`foldPrefix_step_peak`](../BSV2/LunaReachLowerFold.lean#L23) · [`foldPrefix_out`](../BSV2/LunaReachLowerFold.lean#L28) · [`foldLoop_ok`](../BSV2/LunaReachLowerFold.lean#L38) |
| [LunaReachLowerFoldCode](../BSV2/LunaReachLowerFoldCode.lean) | [`foldHead_out`](../BSV2/LunaReachLowerFoldCode.lean#L16) · [`foldHead_peak`](../BSV2/LunaReachLowerFoldCode.lean#L20) · [`foldHead_at`](../BSV2/LunaReachLowerFoldCode.lean#L25) · [`foldCode_exec`](../BSV2/LunaReachLowerFoldCode.lean#L39) · [`foldCode_ok`](../BSV2/LunaReachLowerFoldCode.lean#L54) |
| [LunaReachLowerFoldLoop](../BSV2/LunaReachLowerFoldLoop.lean) | [`foldBody_exec`](../BSV2/LunaReachLowerFoldLoop.lean#L28) · [`foldBody_ok`](../BSV2/LunaReachLowerFoldLoop.lean#L34) |
| [LunaReachLowerFoldSpec](../BSV2/LunaReachLowerFoldSpec.lean) | [`fold_spec`](../BSV2/LunaReachLowerFoldSpec.lean#L7) |
| [LunaSelectLowerCmd](../BSV2/LunaSelectLowerCmd.lean) | [`cmdCode_ok`](../BSV2/LunaSelectLowerCmd.lean#L6) · [`cmdCode_runs`](../BSV2/LunaSelectLowerCmd.lean#L16) |
| [LunaSelectLowerCmdBasic](../BSV2/LunaSelectLowerCmdBasic.lean) | [`cmdSkip`](../BSV2/LunaSelectLowerCmdBasic.lean#L9) · [`cmdStore`](../BSV2/LunaSelectLowerCmdBasic.lean#L14) · [`cmdSeq`](../BSV2/LunaSelectLowerCmdBasic.lean#L51) |
| [LunaSelectLowerCmdCode](../BSV2/LunaSelectLowerCmdCode.lean) | — |
| [LunaSelectLowerCmdRepeat](../BSV2/LunaSelectLowerCmdRepeat.lean) | [`expr_ticks_pos`](../BSV2/LunaSelectLowerCmdRepeat.lean#L8) · [`cmdRepeat`](../BSV2/LunaSelectLowerCmdRepeat.lean#L36) |
| [LunaSelectLowerCmdScope](../BSV2/LunaSelectLowerCmdScope.lean) | [`cmdBranch`](../BSV2/LunaSelectLowerCmdScope.lean#L8) · [`cmdSave`](../BSV2/LunaSelectLowerCmdScope.lean#L67) |
| [LunaSelectLowerLoop](../BSV2/LunaSelectLowerLoop.lean) | [`bind_assoc`](../BSV2/LunaSelectLowerLoop.lean#L13) · [`loop_forward`](../BSV2/LunaSelectLowerLoop.lean#L23) · [`loop_forward_zero`](../BSV2/LunaSelectLowerLoop.lean#L38) · [`forward_length`](../BSV2/LunaSelectLowerLoop.lean#L42) · [`advance_exec`](../BSV2/LunaSelectLowerLoop.lean#L64) · [`advance_spec`](../BSV2/LunaSelectLowerLoop.lean#L67) · [`count_exec_at`](../BSV2/LunaSelectLowerLoop.lean#L96) |

## `BSV2.RAM.Machine`

| 源码 | 声明 |
|---|---|
| [LunaEdgesMachineWrite](../BSV2/LunaEdgesMachineWrite.lean) | [`set_mem_eq`](../BSV2/LunaEdgesMachineWrite.lean#L6) · [`wordAct_write`](../BSV2/LunaEdgesMachineWrite.lean#L14) · [`wordNext_write`](../BSV2/LunaEdgesMachineWrite.lean#L83) · [`wordRun_write`](../BSV2/LunaEdgesMachineWrite.lean#L100) · [`Stops.write_bound`](../BSV2/LunaEdgesMachineWrite.lean#L124) |
| [LunaEdgesScalarRun](../BSV2/LunaEdgesScalarRun.lean) | [`scalarData_models`](../BSV2/LunaEdgesScalarRun.lean#L17) · [`runWord_machine_in`](../BSV2/LunaEdgesScalarRun.lean#L25) · [`runWord_machine`](../BSV2/LunaEdgesScalarRun.lean#L55) |
| [LunaRateMachineCode](../BSV2/LunaRateMachineCode.lean) | [`flatten_length`](../BSV2/LunaRateMachineCode.lean#L26) · [`left`](../BSV2/LunaRateMachineCode.lean#L37) · [`right`](../BSV2/LunaRateMachineCode.lean#L42) · [`head`](../BSV2/LunaRateMachineCode.lean#L49) · [`self`](../BSV2/LunaRateMachineCode.lean#L53) |
| [LunaRateMachineProof](../BSV2/LunaRateMachineProof.lean) | [`flatten_path`](../BSV2/LunaRateMachineProof.lean#L8) · [`flatten_ok`](../BSV2/LunaRateMachineProof.lean#L122) |
| [LunaRateMachineWord](../BSV2/LunaRateMachineWord.lean) | [`wordOp_fin`](../BSV2/LunaRateMachineWord.lean#L28) · [`wordAct_of_act`](../BSV2/LunaRateMachineWord.lean#L33) · [`wordNext_of_next`](../BSV2/LunaRateMachineWord.lean#L52) · [`wordRun_of_run`](../BSV2/LunaRateMachineWord.lean#L65) |
| [LunaReachMachineShift](../BSV2/LunaReachMachineShift.lean) | [`wordOp_shl_large`](../BSV2/LunaReachMachineShift.lean#L6) · [`wordOp_shr_large`](../BSV2/LunaReachMachineShift.lean#L11) |
| [LunaReachMachineWord](../BSV2/LunaReachMachineWord.lean) | [`wordOp_toNat`](../BSV2/LunaReachMachineWord.lean#L21) |
| [LunaReachScalarStatic](../BSV2/LunaReachScalarStatic.lean) | [`field_le_fold`](../BSV2/LunaReachScalarStatic.lean#L7) · [`field_le_rom`](../BSV2/LunaReachScalarStatic.lean#L16) · [`staticAt_of_large`](../BSV2/LunaReachScalarStatic.lean#L26) |
| [LunaReachSparseUnit](../BSV2/LunaReachSparseUnit.lean) | [`Stops.unit`](../BSV2/LunaReachSparseUnit.lean#L10) · [`ScalarAlgorithm.unit`](../BSV2/LunaReachSparseUnit.lean#L44) |
| [LunaScaleMachineFields](../BSV2/LunaScaleMachineFields.lean) | [`lit_fields_lt`](../BSV2/LunaScaleMachineFields.lean#L9) · [`mov_fields_lt`](../BSV2/LunaScaleMachineFields.lean#L14) · [`load_fields_lt`](../BSV2/LunaScaleMachineFields.lean#L19) · [`store_fields_lt`](../BSV2/LunaScaleMachineFields.lean#L24) · [`op_fields_lt`](../BSV2/LunaScaleMachineFields.lean#L29) · [`bz_fields_lt`](../BSV2/LunaScaleMachineFields.lean#L35) · [`jump_field_lt`](../BSV2/LunaScaleMachineFields.lean#L40) |
| [LunaScaleMachineRoom](../BSV2/LunaScaleMachineRoom.lean) | [`rom_fits`](../BSV2/LunaScaleMachineRoom.lean#L23) · [`mem_le_fold_max`](../BSV2/LunaScaleMachineRoom.lean#L29) · [`length_lt_word`](../BSV2/LunaScaleMachineRoom.lean#L38) · [`slots_add_lt_word`](../BSV2/LunaScaleMachineRoom.lean#L42) · [`field_lt_word`](../BSV2/LunaScaleMachineRoom.lean#L46) · [`fields_lt_word`](../BSV2/LunaScaleMachineRoom.lean#L53) |
| [LunaScaleMachineSlow](../BSV2/LunaScaleMachineSlow.lean) | [`slow_exact`](../BSV2/LunaScaleMachineSlow.lean#L8) |
| [LunaScaleMachineSlowCompiled](../BSV2/LunaScaleMachineSlowCompiled.lean) | [`slow_exact_compiled`](../BSV2/LunaScaleMachineSlowCompiled.lean#L8) |
| [LunaSectionMachineArray](../BSV2/LunaSectionMachineArray.lean) | [`array_fetch_eq`](../BSV2/LunaSectionMachineArray.lean#L9) · [`toArray_fetch_eq`](../BSV2/LunaSectionMachineArray.lean#L14) · [`nextArray_eq`](../BSV2/LunaSectionMachineArray.lean#L24) · [`runArray_eq`](../BSV2/LunaSectionMachineArray.lean#L33) |
| [LunaSectionMachineCurve](../BSV2/LunaSectionMachineCurve.lean) | [`ProgramAt.maximum`](../BSV2/LunaSectionMachineCurve.lean#L14) · [`Curve.maximum`](../BSV2/LunaSectionMachineCurve.lean#L22) |
| [LunaSectionMachineLayout](../BSV2/LunaSectionMachineLayout.lean) | [`array_instruction_slots`](../BSV2/LunaSectionMachineLayout.lean#L8) · [`array_load_slots`](../BSV2/LunaSectionMachineLayout.lean#L12) · [`array_store_slots`](../BSV2/LunaSectionMachineLayout.lean#L18) · [`array_op_slots`](../BSV2/LunaSectionMachineLayout.lean#L24) · [`put_at`](../BSV2/LunaSectionMachineLayout.lean#L30) · [`put_other`](../BSV2/LunaSectionMachineLayout.lean#L33) |
| [LunaSectionMachineROM](../BSV2/LunaSectionMachineROM.lean) | [`array_size_eq`](../BSV2/LunaSectionMachineROM.lean#L8) · [`nextROM_eq`](../BSV2/LunaSectionMachineROM.lean#L19) · [`runROM_eq`](../BSV2/LunaSectionMachineROM.lean#L30) |
| [LunaSectionMachineSlots](../BSV2/LunaSectionMachineSlots.lean) | [`Instr.act_slots`](../BSV2/LunaSectionMachineSlots.lean#L8) · [`next_slots`](../BSV2/LunaSectionMachineSlots.lean#L54) · [`load_act`](../BSV2/LunaSectionMachineSlots.lean#L66) · [`store_act`](../BSV2/LunaSectionMachineSlots.lean#L71) |
| [LunaSectionMachineUnique](../BSV2/LunaSectionMachineUnique.lean) | [`next_deterministic`](../BSV2/LunaSectionMachineUnique.lean#L7) · [`run_deterministic`](../BSV2/LunaSectionMachineUnique.lean#L11) · [`run_add`](../BSV2/LunaSectionMachineUnique.lean#L15) · [`run_stop_succ`](../BSV2/LunaSectionMachineUnique.lean#L26) · [`stop_times_unique`](../BSV2/LunaSectionMachineUnique.lean#L30) · [`halts_unique`](../BSV2/LunaSectionMachineUnique.lean#L52) · [`halts_exact_unique`](../BSV2/LunaSectionMachineUnique.lean#L58) |
| [LunaSectionMachineWordArray](../BSV2/LunaSectionMachineWordArray.lean) | [`wordArrayNext_eq`](../BSV2/LunaSectionMachineWordArray.lean#L16) · [`wordArrayRun_eq`](../BSV2/LunaSectionMachineWordArray.lean#L27) · [`wordArrayRun_of_run`](../BSV2/LunaSectionMachineWordArray.lean#L37) |
| [LunaSectionMachineWordToArray](../BSV2/LunaSectionMachineWordToArray.lean) | [`wordArrayRun_toArray_eq`](../BSV2/LunaSectionMachineWordToArray.lean#L7) · [`wordArrayRun_toArray_stop_unique`](../BSV2/LunaSectionMachineWordToArray.lean#L11) |
| [LunaSectionMachineWordUnique](../BSV2/LunaSectionMachineWordUnique.lean) | [`wordRun_add`](../BSV2/LunaSectionMachineWordUnique.lean#L9) · [`wordRun_stop_succ`](../BSV2/LunaSectionMachineWordUnique.lean#L20) · [`wordStop_times_unique`](../BSV2/LunaSectionMachineWordUnique.lean#L24) · [`wordArrayStop_times_unique`](../BSV2/LunaSectionMachineWordUnique.lean#L46) · [`wordRuns_stop_unique_of_run`](../BSV2/LunaSectionMachineWordUnique.lean#L52) |
| [LunaSpaceMachineAct](../BSV2/LunaSpaceMachineAct.lean) | [`act_ok`](../BSV2/LunaSpaceMachineAct.lean#L7) |
| [LunaSpaceMachineModel](../BSV2/LunaSpaceMachineModel.lean) | [`Models.read`](../BSV2/LunaSpaceMachineModel.lean#L8) · [`Models.set`](../BSV2/LunaSpaceMachineModel.lean#L12) · [`Models.put`](../BSV2/LunaSpaceMachineModel.lean#L25) |
| [MachineBalanced](../BSV2/MachineBalanced.lean) | [`rational_exponent`](../BSV2/MachineBalanced.lean#L12) · [`Linked.rational`](../BSV2/MachineBalanced.lean#L32) · [`Linked.curve`](../BSV2/MachineBalanced.lean#L40) |
| [MachineBounds](../BSV2/MachineBounds.lean) | [`at_rate`](../BSV2/MachineBounds.lean#L18) · [`transfer_bound`](../BSV2/MachineBounds.lean#L24) · [`balance_bound`](../BSV2/MachineBounds.lean#L30) · [`of_paper_solves`](../BSV2/MachineBounds.lean#L42) · [`rational_bound`](../BSV2/MachineBounds.lean#L51) |
| [MachineCertified](../BSV2/MachineCertified.lean) | [`compile_ok`](../BSV2/MachineCertified.lean#L9) · [`executes`](../BSV2/MachineCertified.lean#L12) |
| [MachineCompile](../BSV2/MachineCompile.lean) | [`path_simulation`](../BSV2/MachineCompile.lean#L13) · [`compile_of_expressions`](../BSV2/MachineCompile.lean#L17) |
| [MachineIO](../BSV2/MachineIO.lean) | [`pulse_goal`](../BSV2/MachineIO.lean#L13) · [`Computes.fits_cell`](../BSV2/MachineIO.lean#L24) · [`Computes.goal`](../BSV2/MachineIO.lean#L41) |
| [MachineMain](../BSV2/MachineMain.lean) | [`quarter`](../BSV2/MachineMain.lean#L12) · [`single`](../BSV2/MachineMain.lean#L27) · [`subpower`](../BSV2/MachineMain.lean#L47) · [`main_bound`](../BSV2/MachineMain.lean#L54) |
| [MachinePath](../BSV2/MachinePath.lean) | [`next_eq`](../BSV2/MachinePath.lean#L14) · [`Path.finite`](../BSV2/MachinePath.lean#L20) · [`Path.halts`](../BSV2/MachinePath.lean#L34) |
| [MachinePhysical](../BSV2/MachinePhysical.lean) | [`Stored.holds`](../BSV2/MachinePhysical.lean#L18) · [`Computes.stored`](../BSV2/MachinePhysical.lean#L24) · [`Computes.answers`](../BSV2/MachinePhysical.lean#L38) |
| [MachineProblem](../BSV2/MachineProblem.lean) | [`Computes.physical`](../BSV2/MachineProblem.lean#L15) · [`Exact.solution`](../BSV2/MachineProblem.lean#L36) |
| [MachineProfile](../BSV2/MachineProfile.lean) | [`profile_of_solves`](../BSV2/MachineProfile.lean#L34) · [`selected_of_solves`](../BSV2/MachineProfile.lean#L45) · [`linked_of_solves`](../BSV2/MachineProfile.lean#L54) · [`linked_of_main`](../BSV2/MachineProfile.lean#L60) |
| [MachineProgram](../BSV2/MachineProgram.lean) | [`Handles.computes`](../BSV2/MachineProgram.lean#L34) · [`program`](../BSV2/MachineProgram.lean#L43) · [`program_at`](../BSV2/MachineProgram.lean#L49) |
| [MachineRegisters](../BSV2/MachineRegisters.lean) | [`load_exists`](../BSV2/MachineRegisters.lean#L16) · [`frame_read`](../BSV2/MachineRegisters.lean#L25) · [`Loaded.models`](../BSV2/MachineRegisters.lean#L34) |
| [MachineResolution](../BSV2/MachineResolution.lean) | [`Compiles.resolution`](../BSV2/MachineResolution.lean#L18) · [`Compiles.resolution_bound`](../BSV2/MachineResolution.lean#L45) |
| [MachineRuntime](../BSV2/MachineRuntime.lean) | [`worst_quarter`](../BSV2/MachineRuntime.lean#L15) · [`worst_subpower`](../BSV2/MachineRuntime.lean#L26) |
| [MachineStatic](../BSV2/MachineStatic.lean) | [`fits_width`](../BSV2/MachineStatic.lean#L20) · [`solve_cmd`](../BSV2/MachineStatic.lean#L26) · [`paper_widen`](../BSV2/MachineStatic.lean#L33) · [`solve_at`](../BSV2/MachineStatic.lean#L41) |
| [MachineStep](../BSV2/MachineStep.lean) | [`Path.one`](../BSV2/MachineStep.lean#L45) · [`Path.trans`](../BSV2/MachineStep.lean#L50) · [`Path.pc_le`](../BSV2/MachineStep.lean#L58) · [`slots_le`](../BSV2/MachineStep.lean#L63) |
| [MachineTables](../BSV2/MachineTables.lean) | [`Handles.result`](../BSV2/MachineTables.lean#L23) · [`Compiles.handles`](../BSV2/MachineTables.lean#L31) · [`Compiles.solves`](../BSV2/MachineTables.lean#L55) |
| [MachineTransfer](../BSV2/MachineTransfer.lean) | [`transfer`](../BSV2/MachineTransfer.lean#L23) · [`Halts.mono`](../BSV2/MachineTransfer.lean#L38) |
| [MachineWord](../BSV2/MachineWord.lean) | — |
| [MachineWorst](../BSV2/MachineWorst.lean) | [`Computes.time_le`](../BSV2/MachineWorst.lean#L18) · [`Computes.attained`](../BSV2/MachineWorst.lean#L24) · [`Computes.maximum`](../BSV2/MachineWorst.lean#L33) · [`Program.maximum`](../BSV2/MachineWorst.lean#L42) · [`Program.worst_cost`](../BSV2/MachineWorst.lean#L51) |
| [MeterExponent](../BSV2/MeterExponent.lean) | [`exponent_limit`](../BSV2/MeterExponent.lean#L12) · [`sqrt_le_card`](../BSV2/MeterExponent.lean#L37) |
| [MeterImpulse](../BSV2/MeterImpulse.lean) | [`Stored.blank`](../BSV2/MeterImpulse.lean#L14) · [`output_changed`](../BSV2/MeterImpulse.lean#L21) · [`AnswerCost.impulse`](../BSV2/MeterImpulse.lean#L43) |
| [MeterLinked](../BSV2/MeterLinked.lean) | [`ResolutionProfile.measured`](../BSV2/MeterLinked.lean#L32) · [`Selected.measured`](../BSV2/MeterLinked.lean#L37) · [`Linked.measured`](../BSV2/MeterLinked.lean#L50) · [`MeasuredTradeoff.rational`](../BSV2/MeterLinked.lean#L54) |
| [MeterLiteral](../BSV2/MeterLiteral.lean) | [`literal_uniform_time`](../BSV2/MeterLiteral.lean#L14) |
| [MeterLower](../BSV2/MeterLower.lean) | [`AnswerCost.output_lower`](../BSV2/MeterLower.lean#L10) · [`RunsProblem.output_lower`](../BSV2/MeterLower.lean#L17) · [`RunsProblem.sqrt_lower`](../BSV2/MeterLower.lean#L21) · [`RunsProblem.floor_lower`](../BSV2/MeterLower.lean#L25) |
| [MeterMain](../BSV2/MeterMain.lean) | [`Exact.runs`](../BSV2/MeterMain.lean#L17) · [`RunsProblem.rate`](../BSV2/MeterMain.lean#L20) · [`classical_time`](../BSV2/MeterMain.lean#L27) · [`uniform_time`](../BSV2/MeterMain.lean#L38) · [`main_time`](../BSV2/MeterMain.lean#L53) |
| [MeterNext](../BSV2/MeterNext.lean) | [`meteredNext_spec`](../BSV2/MeterNext.lean#L18) |
| [MeterRun](../BSV2/MeterRun.lean) | [`meteredRun_spec`](../BSV2/MeterRun.lean#L10) · [`Stops.measured`](../BSV2/MeterRun.lean#L34) · [`Measured.stops`](../BSV2/MeterRun.lean#L43) · [`Measured.unique`](../BSV2/MeterRun.lean#L52) |
| [MeterStep](../BSV2/MeterStep.lean) | [`macro_positive`](../BSV2/MeterStep.lean#L25) · [`Tracks.unit`](../BSV2/MeterStep.lean#L28) · [`meteredAct_spec`](../BSV2/MeterStep.lean#L34) |
| [MeterWorst](../BSV2/MeterWorst.lean) | [`cost_time`](../BSV2/MeterWorst.lean#L15) · [`Computes.primitive_cost`](../BSV2/MeterWorst.lean#L21) · [`Computes.by_cost`](../BSV2/MeterWorst.lean#L49) |

## `BSV2.RAM.Machine.BitCost`

| 源码 | 声明 |
|---|---|
| [LunaReachBitCost](../BSV2/LunaReachBitCost.lean) | [`macroCode_eval`](../BSV2/LunaReachBitCost.lean#L71) · [`macroCode_cost`](../BSV2/LunaReachBitCost.lean#L83) · [`macroCode_shl_large`](../BSV2/LunaReachBitCost.lean#L87) · [`macroCode_shr_large`](../BSV2/LunaReachBitCost.lean#L92) · [`totalCost_le`](../BSV2/LunaReachBitCost.lean#L102) |

## `BSV2.RAM.Machine.BitCost.Primitive`

| 源码 | 声明 |
|---|---|
| [LunaMovesPrimitiveArray](../BSV2/LunaMovesPrimitiveArray.lean) | [`arrayStep_eq`](../BSV2/LunaMovesPrimitiveArray.lean#L16) · [`arrayRun_eq`](../BSV2/LunaMovesPrimitiveArray.lean#L22) · [`array_compile_run`](../BSV2/LunaMovesPrimitiveArray.lean#L33) · [`array_macro_run`](../BSV2/LunaMovesPrimitiveArray.lean#L42) · [`macro_array_size`](../BSV2/LunaMovesPrimitiveArray.lean#L51) |
| [LunaMovesPrimitiveBase](../BSV2/LunaMovesPrimitiveBase.lean) | [`addr_val`](../BSV2/LunaMovesPrimitiveBase.lean#L29) · [`primValue_eq`](../BSV2/LunaMovesPrimitiveBase.lean#L52) · [`run_add`](../BSV2/LunaMovesPrimitiveBase.lean#L77) · [`step_at`](../BSV2/LunaMovesPrimitiveBase.lean#L89) · [`next_val`](../BSV2/LunaMovesPrimitiveBase.lean#L94) |
| [LunaMovesPrimitiveBranch](../BSV2/LunaMovesPrimitiveBranch.lean) | [`run_one`](../BSV2/LunaMovesPrimitiveBranch.lean#L6) · [`run_join`](../BSV2/LunaMovesPrimitiveBranch.lean#L11) · [`branch_run`](../BSV2/LunaMovesPrimitiveBranch.lean#L18) |
| [LunaMovesPrimitiveCompile](../BSV2/LunaMovesPrimitiveCompile.lean) | [`compile_length`](../BSV2/LunaMovesPrimitiveCompile.lean#L28) · [`left`](../BSV2/LunaMovesPrimitiveCompile.lean#L44) · [`right`](../BSV2/LunaMovesPrimitiveCompile.lean#L49) · [`head`](../BSV2/LunaMovesPrimitiveCompile.lean#L57) · [`self`](../BSV2/LunaMovesPrimitiveCompile.lean#L61) |
| [LunaMovesPrimitiveCorrect](../BSV2/LunaMovesPrimitiveCorrect.lean) | [`leaf_run`](../BSV2/LunaMovesPrimitiveCorrect.lean#L6) · [`branch_yes`](../BSV2/LunaMovesPrimitiveCorrect.lean#L17) · [`branch_no`](../BSV2/LunaMovesPrimitiveCorrect.lean#L24) · [`compile_run`](../BSV2/LunaMovesPrimitiveCorrect.lean#L37) · [`macro_size_le`](../BSV2/LunaMovesPrimitiveCorrect.lean#L99) · [`macro_run`](../BSV2/LunaMovesPrimitiveCorrect.lean#L102) |

## `BSV2.RAM.Machine.MeterRate`

| 源码 | 声明 |
|---|---|
| [LunaReachMeterRates](../BSV2/LunaReachMeterRates.lean) | [`transfer_bound`](../BSV2/LunaReachMeterRates.lean#L11) · [`balance_bound`](../BSV2/LunaReachMeterRates.lean#L23) · [`ResolutionProfile.meter`](../BSV2/LunaReachMeterRates.lean#L37) |

## `BSV2.RAM.Machine.RuntimeRate`

| 源码 | 声明 |
|---|---|
| [LunaMovesMachineRate](../BSV2/LunaMovesMachineRate.lean) | [`logs`](../BSV2/LunaMovesMachineRate.lean#L10) · [`ell_literal`](../BSV2/LunaMovesMachineRate.lean#L30) · [`literal_target`](../BSV2/LunaMovesMachineRate.lean#L43) · [`of_atRate`](../BSV2/LunaMovesMachineRate.lean#L49) · [`transfer_bound`](../BSV2/LunaMovesMachineRate.lean#L61) · [`balance_bound`](../BSV2/LunaMovesMachineRate.lean#L71) |

## `BSV2.RAM.Machine.UnitStep`

| 源码 | 声明 |
|---|---|
| [LunaEdgesPrimitiveChange](../BSV2/LunaEdgesPrimitiveChange.lean) | [`advance_mem`](../BSV2/LunaEdgesPrimitiveChange.lean#L9) · [`set_mem`](../BSV2/LunaEdgesPrimitiveChange.lean#L17) · [`arithmetic_mem`](../BSV2/LunaEdgesPrimitiveChange.lean#L25) · [`set_advance_mem`](../BSV2/LunaEdgesPrimitiveChange.lean#L42) · [`dispatch_write`](../BSV2/LunaEdgesPrimitiveChange.lean#L51) · [`step_write`](../BSV2/LunaEdgesPrimitiveChange.lean#L129) · [`run_write_bound`](../BSV2/LunaEdgesPrimitiveChange.lean#L138) · [`Solves.output_lower`](../BSV2/LunaEdgesPrimitiveChange.lean#L161) |
| [LunaEdgesUnitControl](../BSV2/LunaEdgesUnitControl.lean) | [`metered_simple`](../BSV2/LunaEdgesUnitControl.lean#L6) · [`dispatch_simple`](../BSV2/LunaEdgesUnitControl.lean#L14) · [`control_run`](../BSV2/LunaEdgesUnitControl.lean#L24) |
| [LunaMovesUnitArithmetic](../BSV2/LunaMovesUnitArithmetic.lean) | [`macro_cost_pos`](../BSV2/LunaMovesUnitArithmetic.lean#L7) · [`arithmetic_run`](../BSV2/LunaMovesUnitArithmetic.lean#L11) |
| [LunaMovesUnitArithmeticSim](../BSV2/LunaMovesUnitArithmeticSim.lean) | [`arrayRun_none_at_end`](../BSV2/LunaMovesUnitArithmeticSim.lean#L10) · [`step_inside`](../BSV2/LunaMovesUnitArithmeticSim.lean#L19) · [`step_ready`](../BSV2/LunaMovesUnitArithmeticSim.lean#L29) · [`resume`](../BSV2/LunaMovesUnitArithmeticSim.lean#L42) · [`simulate_arithmetic`](../BSV2/LunaMovesUnitArithmeticSim.lean#L82) |
| [LunaReachPaperTables](../BSV2/LunaReachPaperTables.lean) | [`any_tables_prefix`](../BSV2/LunaReachPaperTables.lean#L9) · [`stored_iff_onTable`](../BSV2/LunaReachPaperTables.lean#L13) · [`convolution_prefix`](../BSV2/LunaReachPaperTables.lean#L23) · [`tableTimes_eq_times`](../BSV2/LunaReachPaperTables.lean#L35) · [`tableTime_eq_time`](../BSV2/LunaReachPaperTables.lean#L46) · [`worstTime_eq_tableTime`](../BSV2/LunaReachPaperTables.lean#L50) · [`SolvesAt.tables`](../BSV2/LunaReachPaperTables.lean#L63) · [`Solves.tables`](../BSV2/LunaReachPaperTables.lean#L77) |
| [LunaScaleNoPowerLower](../BSV2/LunaScaleNoPowerLower.lean) | [`two_littleO_bounds`](../BSV2/LunaScaleNoPowerLower.lean#L9) · [`uniform_no_power_lower`](../BSV2/LunaScaleNoPowerLower.lean#L33) |
| [LunaScaleUnitUnique](../BSV2/LunaScaleUnitUnique.lean) | [`run_append`](../BSV2/LunaScaleUnitUnique.lean#L8) · [`step_stop`](../BSV2/LunaScaleUnitUnique.lean#L22) · [`end_unique`](../BSV2/LunaScaleUnitUnique.lean#L26) · [`StopsAfter.unique`](../BSV2/LunaScaleUnitUnique.lean#L56) |
| [UnitStepBuffers](../BSV2/UnitStepBuffers.lean) | [`with_buffer`](../BSV2/UnitStepBuffers.lean#L18) |
| [UnitStepExact](../BSV2/UnitStepExact.lean) | [`times_eq`](../BSV2/UnitStepExact.lean#L8) · [`solve_at`](../BSV2/UnitStepExact.lean#L19) · [`solved`](../BSV2/UnitStepExact.lean#L31) |
| [UnitStepFetch](../BSV2/UnitStepFetch.lean) | [`fetch`](../BSV2/UnitStepFetch.lean#L10) · [`unroll`](../BSV2/UnitStepFetch.lean#L30) |
| [UnitStepListing](../BSV2/UnitStepListing.lean) | [`depth_fit`](../BSV2/UnitStepListing.lean#L10) · [`list_program`](../BSV2/UnitStepListing.lean#L21) |
| [UnitStepListingFit](../BSV2/UnitStepListingFit.lean) | [`listing_fit`](../BSV2/UnitStepListingFit.lean#L8) |
| [UnitStepMachine](../BSV2/UnitStepMachine.lean) | — |
| [UnitStepMain](../BSV2/UnitStepMain.lean) | [`classical`](../BSV2/UnitStepMain.lean#L10) · [`uniform`](../BSV2/UnitStepMain.lean#L23) · [`main`](../BSV2/UnitStepMain.lean#L39) · [`literal`](../BSV2/UnitStepMain.lean#L49) |
| [UnitStepMemory](../BSV2/UnitStepMemory.lean) | [`execute_memory`](../BSV2/UnitStepMemory.lean#L10) · [`initial_exists`](../BSV2/UnitStepMemory.lean#L28) |
| [UnitStepOperands](../BSV2/UnitStepOperands.lean) | [`operands`](../BSV2/UnitStepOperands.lean#L10) |
| [UnitStepProblem](../BSV2/UnitStepProblem.lean) | [`fixed_of_size`](../BSV2/UnitStepProblem.lean#L38) |
| [UnitStepSimulate](../BSV2/UnitStepSimulate.lean) | [`one`](../BSV2/UnitStepSimulate.lean#L13) · [`simulate`](../BSV2/UnitStepSimulate.lean#L22) · [`measured_stop`](../BSV2/UnitStepSimulate.lean#L33) |
| [UnitStepStandalone](../BSV2/UnitStepStandalone.lean) | [`standalone`](../BSV2/UnitStepStandalone.lean#L14) |
| [UnitStepSubroutine](../BSV2/UnitStepSubroutine.lean) | [`execute`](../BSV2/UnitStepSubroutine.lean#L10) · [`static`](../BSV2/UnitStepSubroutine.lean#L22) |
| [UnitStepTradeoff](../BSV2/UnitStepTradeoff.lean) | [`profile`](../BSV2/UnitStepTradeoff.lean#L26) · [`selection`](../BSV2/UnitStepTradeoff.lean#L38) · [`tradeoff`](../BSV2/UnitStepTradeoff.lean#L45) · [`Tradeoff.rational`](../BSV2/UnitStepTradeoff.lean#L49) |
| [UnitStepTransfer](../BSV2/UnitStepTransfer.lean) | [`transfer`](../BSV2/UnitStepTransfer.lean#L12) · [`balance`](../BSV2/UnitStepTransfer.lean#L26) |
| [UnitStepWidth](../BSV2/UnitStepWidth.lean) | [`width_of_one`](../BSV2/UnitStepWidth.lean#L8) · [`width`](../BSV2/UnitStepWidth.lean#L21) · [`macro_fits`](../BSV2/UnitStepWidth.lean#L24) |

## `BSV2.RAM.Machine.UnitStep.StaticROM`

| 源码 | 声明 |
|---|---|
| [LunaMovesStaticROMCode](../BSV2/LunaMovesStaticROMCode.lean) | [`widen_addr`](../BSV2/LunaMovesStaticROMCode.lean#L17) · [`widen_compile`](../BSV2/LunaMovesStaticROMCode.lean#L25) · [`micro_widen`](../BSV2/LunaMovesStaticROMCode.lean#L48) · [`eight_le`](../BSV2/LunaMovesStaticROMCode.lean#L55) |
| [LunaMovesStaticROMFetch](../BSV2/LunaMovesStaticROMFetch.lean) | [`widened_array`](../BSV2/LunaMovesStaticROMFetch.lean#L14) · [`microStep_eq`](../BSV2/LunaMovesStaticROMFetch.lean#L18) |
| [LunaMovesStaticROMImage](../BSV2/LunaMovesStaticROMImage.lean) | [`bank_get`](../BSV2/LunaMovesStaticROMImage.lean#L17) · [`Image.main_eq`](../BSV2/LunaMovesStaticROMImage.lean#L29) · [`Image.micro_get`](../BSV2/LunaMovesStaticROMImage.lean#L32) |
| [LunaMovesStaticROMStep](../BSV2/LunaMovesStaticROMStep.lean) | [`advanceROM_eq`](../BSV2/LunaMovesStaticROMStep.lean#L16) · [`micro_size`](../BSV2/LunaMovesStaticROMStep.lean#L31) · [`arithmeticROM_eq`](../BSV2/LunaMovesStaticROMStep.lean#L35) · [`dispatchROM_eq`](../BSV2/LunaMovesStaticROMStep.lean#L75) · [`stepROM_eq`](../BSV2/LunaMovesStaticROMStep.lean#L85) · [`runROM_eq`](../BSV2/LunaMovesStaticROMStep.lean#L97) · [`stopsROM_iff`](../BSV2/LunaMovesStaticROMStep.lean#L111) |
