# 标签、分辨率与选择器

[全部主题](README.md) · [论文结论对照](../PROOF_MAP.md)

80 个模块，245 条署名定理及引理。单击文件名可看完整源码，单击名称可定位到声明。

## `BSV2.Grid`

| 源码 | 声明 |
|---|---|
| [Grid](../BSV2/Grid.lean) | [`lookup_error`](../BSV2/Grid.lean#L7) · [`denominator`](../BSV2/Grid.lean#L25) · [`raw_error`](../BSV2/Grid.lean#L38) · [`round_error`](../BSV2/Grid.lean#L73) · [`inputTag_error`](../BSV2/Grid.lean#L87) · [`outputTag_error`](../BSV2/Grid.lean#L97) |
| [Harmonic](../BSV2/Harmonic.lean) | [`step`](../BSV2/Harmonic.lean#L14) · [`begin_table`](../BSV2/Harmonic.lean#L19) · [`floor_bracket`](../BSV2/Harmonic.lean#L21) · [`log_step`](../BSV2/Harmonic.lean#L27) · [`per_summand`](../BSV2/Harmonic.lean#L41) · [`cumulative_error`](../BSV2/Harmonic.lean#L59) · [`slot_range`](../BSV2/Harmonic.lean#L77) · [`frac_bounds`](../BSV2/Harmonic.lean#L90) · [`scaled_frac`](../BSV2/Harmonic.lean#L101) · [`slot_error`](../BSV2/Harmonic.lean#L107) |
| [LunaEdgesLabels](../BSV2/LunaEdgesLabels.lean) | [`log_linear_bounds`](../BSV2/LunaEdgesLabels.lean#L5) · [`midpointA_bounds`](../BSV2/LunaEdgesLabels.lean#L27) · [`midpointRaw_error`](../BSV2/LunaEdgesLabels.lean#L93) |
| [LunaEdgesLabelsConcrete](../BSV2/LunaEdgesLabelsConcrete.lean) | [`midpointSum_pos`](../BSV2/LunaEdgesLabelsConcrete.lean#L7) · [`concreteMidLayers`](../BSV2/LunaEdgesLabelsConcrete.lean#L27) · [`concreteMidHigh`](../BSV2/LunaEdgesLabelsConcrete.lean#L32) |
| [LunaEdgesLabelsRate](../BSV2/LunaEdgesLabelsRate.lean) | [`midSize_four`](../BSV2/LunaEdgesLabelsRate.lean#L6) · [`midSize_enough`](../BSV2/LunaEdgesLabelsRate.lean#L11) |
| [LunaEdgesLabelsSpec](../BSV2/LunaEdgesLabelsSpec.lean) | [`inputFrom_error`](../BSV2/LunaEdgesLabelsSpec.lean#L11) · [`outputFrom_error`](../BSV2/LunaEdgesLabelsSpec.lean#L24) |
| [LunaRateMid](../BSV2/LunaRateMid.lean) | [`midBits_pos`](../BSV2/LunaRateMid.lean#L10) · [`midBits_bounds`](../BSV2/LunaRateMid.lean#L12) · [`midSize_sq_lower`](../BSV2/LunaRateMid.lean#L17) · [`lt_midSize_pow`](../BSV2/LunaRateMid.lean#L25) · [`midSize_le`](../BSV2/LunaRateMid.lean#L34) · [`midSize_sq_upper`](../BSV2/LunaRateMid.lean#L46) · [`midSize_little`](../BSV2/LunaRateMid.lean#L58) · [`height_little`](../BSV2/LunaRateMid.lean#L76) |
| [LunaRateMidSum](../BSV2/LunaRateMidSum.lean) | [`midSum_little`](../BSV2/LunaRateMidSum.lean#L7) |
| [LunaSelectMid](../BSV2/LunaSelectMid.lean) | [`midpointSum_succ`](../BSV2/LunaSelectMid.lean#L10) · [`midpointSum_zero`](../BSV2/LunaSelectMid.lean#L15) |
| [LunaSelectMidBounds](../BSV2/LunaSelectMidBounds.lean) | [`midpoint_log`](../BSV2/LunaSelectMidBounds.lean#L9) · [`midpoint_summand`](../BSV2/LunaSelectMidBounds.lean#L45) · [`midpointSum_bounds`](../BSV2/LunaSelectMidBounds.lean#L67) · [`midpointSum_abs`](../BSV2/LunaSelectMidBounds.lean#L83) |
| [LunaSelectMidTagBounds](../BSV2/LunaSelectMidTagBounds.lean) | [`midpointA_le`](../BSV2/LunaSelectMidTagBounds.lean#L10) · [`midpointRaw_le`](../BSV2/LunaSelectMidTagBounds.lean#L26) · [`midTag_room`](../BSV2/LunaSelectMidTagBounds.lean#L57) |
| [LunaSpaceMidHeaderBase](../BSV2/LunaSpaceMidHeaderBase.lean) | [`height_log`](../BSV2/LunaSpaceMidHeaderBase.lean#L7) |

## `BSV2.RAM.AtResolution`

| 源码 | 声明 |
|---|---|
| [LunaEdgesInputSAssemble](../BSV2/LunaEdgesInputSAssemble.lean) | [`assemble_ok`](../BSV2/LunaEdgesInputSAssemble.lean#L18) |
| [LunaEdgesInputSFiniteOn](../BSV2/LunaEdgesInputSFiniteOn.lean) | [`finiteOn_of_solvesOn`](../BSV2/LunaEdgesInputSFiniteOn.lean#L23) · [`solves_finite`](../BSV2/LunaEdgesInputSFiniteOn.lean#L34) |
| [LunaEdgesInputSFinitePaper](../BSV2/LunaEdgesInputSFinitePaper.lean) | [`Solves.paperSteady`](../BSV2/LunaEdgesInputSFinitePaper.lean#L19) · [`PaperSteady.complete`](../BSV2/LunaEdgesInputSFinitePaper.lean#L24) · [`Solves.paper`](../BSV2/LunaEdgesInputSFinitePaper.lean#L48) · [`paperSolves_finite`](../BSV2/LunaEdgesInputSFinitePaper.lean#L52) · [`Solves.paper_finite`](../BSV2/LunaEdgesInputSFinitePaper.lean#L56) |
| [LunaEdgesInputSFinitePaperBudget](../BSV2/LunaEdgesInputSFinitePaperBudget.lean) | [`Budget.paper`](../BSV2/LunaEdgesInputSFinitePaperBudget.lean#L13) · [`Budget.guarded`](../BSV2/LunaEdgesInputSFinitePaperBudget.lean#L20) · [`Solves.paper_finite_budget`](../BSV2/LunaEdgesInputSFinitePaperBudget.lean#L30) |
| [LunaEdgesInputSFiniteRegs](../BSV2/LunaEdgesInputSFiniteRegs.lean) | [`inputRegs_tail`](../BSV2/LunaEdgesInputSFiniteRegs.lean#L11) · [`FiniteOn.run_regs`](../BSV2/LunaEdgesInputSFiniteRegs.lean#L36) |
| [LunaEdgesInputSFiniteResult](../BSV2/LunaEdgesInputSFiniteResult.lean) | [`wordResult_agree`](../BSV2/LunaEdgesInputSFiniteResult.lean#L21) · [`solvesOn_word_run`](../BSV2/LunaEdgesInputSFiniteResult.lean#L31) · [`solves_word_run`](../BSV2/LunaEdgesInputSFiniteResult.lean#L68) |
| [LunaEdgesInputSGuard](../BSV2/LunaEdgesInputSGuard.lean) | [`Steady.complete`](../BSV2/LunaEdgesInputSGuard.lean#L12) |
| [LunaEdgesInputSLayout](../BSV2/LunaEdgesInputSLayout.lean) | [`after_eq`](../BSV2/LunaEdgesInputSLayout.lean#L19) · [`saved_eq`](../BSV2/LunaEdgesInputSLayout.lean#L22) · [`done_eq`](../BSV2/LunaEdgesInputSLayout.lean#L25) · [`context_eq`](../BSV2/LunaEdgesInputSLayout.lean#L28) |
| [LunaEdgesInputSPrefix](../BSV2/LunaEdgesInputSPrefix.lean) | [`setup_ok`](../BSV2/LunaEdgesInputSPrefix.lean#L12) · [`initialize_ok`](../BSV2/LunaEdgesInputSPrefix.lean#L45) |
| [LunaEdgesInputSPrepare](../BSV2/LunaEdgesInputSPrepare.lean) | [`prepares_ok`](../BSV2/LunaEdgesInputSPrepare.lean#L17) |
| [LunaEdgesInputSProgram](../BSV2/LunaEdgesInputSProgram.lean) | [`program_of_main`](../BSV2/LunaEdgesInputSProgram.lean#L9) |
| [LunaEdgesInputSRecover](../BSV2/LunaEdgesInputSRecover.lean) | [`executes`](../BSV2/LunaEdgesInputSRecover.lean#L20) |
| [LunaMovesInputSStages](../BSV2/LunaMovesInputSStages.lean) | [`finish`](../BSV2/LunaMovesInputSStages.lean#L31) · [`sqrt_budget`](../BSV2/LunaMovesInputSStages.lean#L50) · [`cost_log`](../BSV2/LunaMovesInputSStages.lean#L54) · [`visits_budget`](../BSV2/LunaMovesInputSStages.lean#L65) · [`fast`](../BSV2/LunaMovesInputSStages.lean#L78) |
| [LunaRateInputSBudget](../BSV2/LunaRateInputSBudget.lean) | [`Budget.mono`](../BSV2/LunaRateInputSBudget.lean#L9) · [`Budget.raise`](../BSV2/LunaRateInputSBudget.lean#L18) · [`Budget.add`](../BSV2/LunaRateInputSBudget.lean#L26) · [`Budget.scale`](../BSV2/LunaRateInputSBudget.lean#L37) · [`Budget.linear`](../BSV2/LunaRateInputSBudget.lean#L49) |
| [LunaRateInputSBudgetOverhead](../BSV2/LunaRateInputSBudgetOverhead.lean) | [`overhead_budget`](../BSV2/LunaRateInputSBudgetOverhead.lean#L10) |
| [LunaRateInputSRange](../BSV2/LunaRateInputSRange.lean) | [`paperRange_resolution`](../BSV2/LunaRateInputSRange.lean#L13) · [`inputAmount_le_terms`](../BSV2/LunaRateInputSRange.lean#L34) |
| [LunaRateInputSRangeCounter](../BSV2/LunaRateInputSRangeCounter.lean) | [`paperRange_not_surjective`](../BSV2/LunaRateInputSRangeCounter.lean#L11) |
| [LunaScaleInputSBudget](../BSV2/LunaScaleInputSBudget.lean) | [`mask_input_budget`](../BSV2/LunaScaleInputSBudget.lean#L11) · [`long_of_masked`](../BSV2/LunaScaleInputSBudget.lean#L19) |
| [LunaScaleInputSMask](../BSV2/LunaScaleInputSMask.lean) | [`maskTime_input_eq`](../BSV2/LunaScaleInputSMask.lean#L17) · [`MaskedLayers.toLayers`](../BSV2/LunaScaleInputSMask.lean#L32) |
| [LunaSectionInputSQuote](../BSV2/LunaSectionInputSQuote.lean) | [`le_quoted`](../BSV2/LunaSectionInputSQuote.lean#L16) · [`quoted_le_goal`](../BSV2/LunaSectionInputSQuote.lean#L27) |
| [LunaSectionInputSQuoteBudget](../BSV2/LunaSectionInputSQuoteBudget.lean) | [`height_rpow_bound`](../BSV2/LunaSectionInputSQuoteBudget.lean#L8) · [`inputAmount_compare`](../BSV2/LunaSectionInputSQuoteBudget.lean#L20) · [`quote_budget`](../BSV2/LunaSectionInputSQuoteBudget.lean#L38) |
| [LunaSelectInputSSum](../BSV2/LunaSelectInputSSum.lean) | [`small_cost`](../BSV2/LunaSelectInputSSum.lean#L25) · [`empty_sum`](../BSV2/LunaSelectInputSSum.lean#L29) · [`ExistsSum.insert`](../BSV2/LunaSelectInputSSum.lean#L37) · [`accumulate`](../BSV2/LunaSelectInputSSum.lean#L54) · [`complete`](../BSV2/LunaSelectInputSSum.lean#L60) |
| [LunaSelectInputSWrite](../BSV2/LunaSelectInputSWrite.lean) | [`zero_ok`](../BSV2/LunaSelectInputSWrite.lean#L23) · [`update_ok`](../BSV2/LunaSelectInputSWrite.lean#L31) |
| [LunaSpaceInputSLoop](../BSV2/LunaSpaceInputSLoop.lean) | [`Layers.loop`](../BSV2/LunaSpaceInputSLoop.lean#L31) |
| [LunaSpaceInputSProgram](../BSV2/LunaSpaceInputSProgram.lean) | — |
| [LunaSpaceInputSRun](../BSV2/LunaSpaceInputSRun.lean) | [`forward_layers`](../BSV2/LunaSpaceInputSRun.lean#L15) · [`backward_layers`](../BSV2/LunaSpaceInputSRun.lean#L34) · [`LongProgram.stages`](../BSV2/LunaSpaceInputSRun.lean#L42) |
| [LunaSpaceRationalBudget](../BSV2/LunaSpaceRationalBudget.lean) | [`balanced_terms`](../BSV2/LunaSpaceRationalBudget.lean#L9) · [`paperTime_balanced`](../BSV2/LunaSpaceRationalBudget.lean#L33) · [`PaperBound.balanced`](../BSV2/LunaSpaceRationalBudget.lean#L67) |
| [LunaSpaceRationalRange](../BSV2/LunaSpaceRationalRange.lean) | [`balanced_le_sqrt`](../BSV2/LunaSpaceRationalRange.lean#L9) · [`paperRange_balanced`](../BSV2/LunaSpaceRationalRange.lean#L18) |
| [LunaSpaceRationalWords](../BSV2/LunaSpaceRationalWords.lean) | [`balanced_words`](../BSV2/LunaSpaceRationalWords.lean#L7) |
| [ResolutionAssemble](../BSV2/ResolutionAssemble.lean) | [`paper_steady`](../BSV2/ResolutionAssemble.lean#L12) · [`guarded_total`](../BSV2/ResolutionAssemble.lean#L19) · [`explicit_guard`](../BSV2/ResolutionAssemble.lean#L28) · [`paper_of_main`](../BSV2/ResolutionAssemble.lean#L36) |
| [ResolutionComponent](../BSV2/ResolutionComponent.lean) | — |
| [ResolutionContracts](../BSV2/ResolutionContracts.lean) | — |
| [ResolutionExecute](../BSV2/ResolutionExecute.lean) | [`main_of_stages`](../BSV2/ResolutionExecute.lean#L14) · [`executes_of_stages`](../BSV2/ResolutionExecute.lean#L18) · [`executes_of_shears`](../BSV2/ResolutionExecute.lean#L25) · [`executes_strict`](../BSV2/ResolutionExecute.lean#L29) · [`paper_of_stages`](../BSV2/ResolutionExecute.lean#L33) · [`paper_of_shears`](../BSV2/ResolutionExecute.lean#L38) · [`paper_strict`](../BSV2/ResolutionExecute.lean#L42) · [`paper_of_listings`](../BSV2/ResolutionExecute.lean#L45) |
| [ResolutionLaunch](../BSV2/ResolutionLaunch.lean) | [`Staged.component`](../BSV2/ResolutionLaunch.lean#L13) |
| [ResolutionLaunchBudget](../BSV2/ResolutionLaunchBudget.lean) | [`launch_budget`](../BSV2/ResolutionLaunchBudget.lean#L9) |
| [ResolutionMachine](../BSV2/ResolutionMachine.lean) | [`linked_of_stages`](../BSV2/ResolutionMachine.lean#L11) · [`linked_of_listings`](../BSV2/ResolutionMachine.lean#L16) · [`linked_strict`](../BSV2/ResolutionMachine.lean#L20) · [`variable_resolution`](../BSV2/ResolutionMachine.lean#L23) · [`strict_resolution`](../BSV2/ResolutionMachine.lean#L27) · [`rational_selection`](../BSV2/ResolutionMachine.lean#L30) |
| [ResolutionPaper](../BSV2/ResolutionPaper.lean) | [`PaperBudget.terms`](../BSV2/ResolutionPaper.lean#L14) · [`paper_of_solves`](../BSV2/ResolutionPaper.lean#L30) |
| [ResolutionStages](../BSV2/ResolutionStages.lean) | [`stages_of_provider`](../BSV2/ResolutionStages.lean#L18) · [`staged`](../BSV2/ResolutionStages.lean#L41) · [`staged_strict`](../BSV2/ResolutionStages.lean#L46) |
| [ResolutionUnit](../BSV2/ResolutionUnit.lean) | [`variable_units`](../BSV2/ResolutionUnit.lean#L12) · [`strict_units`](../BSV2/ResolutionUnit.lean#L16) · [`rational_units`](../BSV2/ResolutionUnit.lean#L19) · [`variable_bound`](../BSV2/ResolutionUnit.lean#L25) |

## `BSV2.RAM.Lookup`

| 源码 | 声明 |
|---|---|
| [LunaMovesHigh](../BSV2/LunaMovesHigh.lean) | [`high_ok`](../BSV2/LunaMovesHigh.lean#L15) |
| [LunaMovesHighDigit](../BSV2/LunaMovesHighDigit.lean) | [`log_block`](../BSV2/LunaMovesHighDigit.lean#L6) · [`digit_lt`](../BSV2/LunaMovesHighDigit.lean#L14) |
| [LunaMovesHighPart](../BSV2/LunaMovesHighPart.lean) | [`highPow_ok`](../BSV2/LunaMovesHighPart.lean#L12) · [`highPart_ok`](../BSV2/LunaMovesHighPart.lean#L30) |
| [LunaReachMidBounds](../BSV2/LunaReachMidBounds.lean) | [`mid_den_pos`](../BSV2/LunaReachMidBounds.lean#L8) · [`mid_value_le`](../BSV2/LunaReachMidBounds.lean#L20) · [`twice_le_pow`](../BSV2/LunaReachMidBounds.lean#L26) · [`midSize_four`](../BSV2/LunaReachMidBounds.lean#L37) · [`mid_height_le`](../BSV2/LunaReachMidBounds.lean#L41) · [`mid_scale`](../BSV2/LunaReachMidBounds.lean#L45) |
| [LunaReachMidLookup](../BSV2/LunaReachMidLookup.lean) | [`midLookup_ok`](../BSV2/LunaReachMidLookup.lean#L24) |
| [LunaSectionMidBounds](../BSV2/LunaSectionMidBounds.lean) | [`midMul`](../BSV2/LunaSectionMidBounds.lean#L30) · [`midGrow`](../BSV2/LunaSectionMidBounds.lean#L33) · [`midAdd`](../BSV2/LunaSectionMidBounds.lean#L36) · [`mid_bounds`](../BSV2/LunaSectionMidBounds.lean#L44) |
| [LunaSectionMidProgram](../BSV2/LunaSectionMidProgram.lean) | [`mid_raw_ok`](../BSV2/LunaSectionMidProgram.lean#L28) |
| [LunaSelectMidTagExpr](../BSV2/LunaSelectMidTagExpr.lean) | [`inputTagE_ok`](../BSV2/LunaSelectMidTagExpr.lean#L19) · [`outputTagE_ok`](../BSV2/LunaSelectMidTagExpr.lean#L25) |
| [LunaSelectMidTagRun](../BSV2/LunaSelectMidTagRun.lean) | [`midInputTag_ok`](../BSV2/LunaSelectMidTagRun.lean#L14) · [`midOutputTag_ok`](../BSV2/LunaSelectMidTagRun.lean#L26) |
| [LunaSpaceMidHeaderCode](../BSV2/LunaSpaceMidHeaderCode.lean) | — |
| [LunaSpaceMidHeaderRate](../BSV2/LunaSpaceMidHeaderRate.lean) | [`midHeaderTime_little`](../BSV2/LunaSpaceMidHeaderRate.lean#L6) |
| [LunaSpaceMidHeaderRun](../BSV2/LunaSpaceMidHeaderRun.lean) | [`heightE_ok`](../BSV2/LunaSpaceMidHeaderRun.lean#L7) · [`bitsE_ok`](../BSV2/LunaSpaceMidHeaderRun.lean#L19) · [`sizeE_ok`](../BSV2/LunaSpaceMidHeaderRun.lean#L33) · [`mid_header_ok`](../BSV2/LunaSpaceMidHeaderRun.lean#L48) |
| [LunaSpaceMidHeaderStore](../BSV2/LunaSpaceMidHeaderStore.lean) | [`mid_words`](../BSV2/LunaSpaceMidHeaderStore.lean#L7) · [`mid_store_ok`](../BSV2/LunaSpaceMidHeaderStore.lean#L16) |
| [LunaSpaceMidProgram](../BSV2/LunaSpaceMidProgram.lean) | [`midpoint_bound`](../BSV2/LunaSpaceMidProgram.lean#L8) · [`midpoint_room`](../BSV2/LunaSpaceMidProgram.lean#L15) · [`midpoint_num_room`](../BSV2/LunaSpaceMidProgram.lean#L27) · [`mid_sums_ok`](../BSV2/LunaSpaceMidProgram.lean#L43) |
| [LunaSpaceMidTables](../BSV2/LunaSpaceMidTables.lean) | [`mid_tables_ok`](../BSV2/LunaSpaceMidTables.lean#L11) |
| [RAMGridBudget](../BSV2/RAMGridBudget.lean) | [`cum_at`](../BSV2/RAMGridBudget.lean#L13) · [`final_cum`](../BSV2/RAMGridBudget.lean#L17) · [`cum_positive`](../BSV2/RAMGridBudget.lean#L20) · [`unit_min`](../BSV2/RAMGridBudget.lean#L27) · [`size_le`](../BSV2/RAMGridBudget.lean#L28) · [`scale_le`](../BSV2/RAMGridBudget.lean#L29) · [`input_le`](../BSV2/RAMGridBudget.lean#L30) · [`unit_power`](../BSV2/RAMGridBudget.lean#L32) · [`space_four`](../BSV2/RAMGridBudget.lean#L35) · [`unit_sq`](../BSV2/RAMGridBudget.lean#L40) · [`space_basic`](../BSV2/RAMGridBudget.lean#L43) · [`cap_cum`](../BSV2/RAMGridBudget.lean#L56) · [`whole_part`](../BSV2/RAMGridBudget.lean#L59) · [`fraction`](../BSV2/RAMGridBudget.lean#L64) · [`raw_le`](../BSV2/RAMGridBudget.lean#L69) · [`threshold_le`](../BSV2/RAMGridBudget.lean#L80) · [`allowance_fits`](../BSV2/RAMGridBudget.lean#L90) |
| [RAMGridProgram](../BSV2/RAMGridProgram.lean) | [`build_tables`](../BSV2/RAMGridProgram.lean#L22) · [`finish_ok`](../BSV2/RAMGridProgram.lean#L32) · [`use_tables`](../BSV2/RAMGridProgram.lean#L44) · [`prepare_ok`](../BSV2/RAMGridProgram.lean#L70) |
| [RAMLabelLemma](../BSV2/RAMLabelLemma.lean) | [`label_lemma`](../BSV2/RAMLabelLemma.lean#L12) |
| [RAMLabelSpace](../BSV2/RAMLabelSpace.lean) | [`labelSpace_little`](../BSV2/RAMLabelSpace.lean#L12) · [`labelSize_bound`](../BSV2/RAMLabelSpace.lean#L20) · [`label_room`](../BSV2/RAMLabelSpace.lean#L35) |
| [RAMLookupTables](../BSV2/RAMLookupTables.lean) | [`tabulate_ok`](../BSV2/RAMLookupTables.lean#L13) · [`log_le`](../BSV2/RAMLookupTables.lean#L31) · [`logs_ok`](../BSV2/RAMLookupTables.lean#L34) · [`cumul_succ`](../BSV2/RAMLookupTables.lean#L56) · [`cumul_le`](../BSV2/RAMLookupTables.lean#L59) · [`sums_ok`](../BSV2/RAMLookupTables.lean#L74) |
| [RAMPreprocess](../BSV2/RAMPreprocess.lean) | [`reserved_le`](../BSV2/RAMPreprocess.lean#L23) · [`end_eq`](../BSV2/RAMPreprocess.lean#L27) · [`primes_built`](../BSV2/RAMPreprocess.lean#L31) · [`both_ok`](../BSV2/RAMPreprocess.lean#L47) |
| [RAMRaw](../BSV2/RAMRaw.lean) | [`raw_ok`](../BSV2/RAMRaw.lean#L20) · [`round_ok`](../BSV2/RAMRaw.lean#L52) · [`label_ok`](../BSV2/RAMRaw.lean#L59) |
| [RAMSetup](../BSV2/RAMSetup.lean) | [`setup_ok`](../BSV2/RAMSetup.lean#L19) · [`table_program`](../BSV2/RAMSetup.lean#L43) |
| [RAMTagRows](../BSV2/RAMTagRows.lean) | [`Space.tables`](../BSV2/RAMTagRows.lean#L42) · [`small_raw`](../BSV2/RAMTagRows.lean#L51) · [`tagA_ok`](../BSV2/RAMTagRows.lean#L62) · [`tagC_ok`](../BSV2/RAMTagRows.lean#L71) · [`tables_left`](../BSV2/RAMTagRows.lean#L83) · [`write_tags`](../BSV2/RAMTagRows.lean#L88) |

## `BSV2.RAM.Lookup.UnitLabels`

| 源码 | 声明 |
|---|---|
| [LunaEdgesLabelsUnit](../BSV2/LunaEdgesLabelsUnit.lean) | [`address_ok`](../BSV2/LunaEdgesLabelsUnit.lean#L18) · [`bits_bound`](../BSV2/LunaEdgesLabelsUnit.lean#L38) · [`header`](../BSV2/LunaEdgesLabelsUnit.lean#L41) |
| [LunaEdgesLabelsUnitFixed](../BSV2/LunaEdgesLabelsUnitFixed.lean) | [`word_scale`](../BSV2/LunaEdgesLabelsUnitFixed.lean#L8) · [`fixed_program`](../BSV2/LunaEdgesLabelsUnitFixed.lean#L15) · [`input_registers`](../BSV2/LunaEdgesLabelsUnitFixed.lean#L33) |
| [LunaEdgesLabelsUnitLemma](../BSV2/LunaEdgesLabelsUnitLemma.lean) | [`time_little`](../BSV2/LunaEdgesLabelsUnitLemma.lean#L9) · [`workspace_little`](../BSV2/LunaEdgesLabelsUnitLemma.lean#L22) · [`label_properties`](../BSV2/LunaEdgesLabelsUnitLemma.lean#L33) · [`queries`](../BSV2/LunaEdgesLabelsUnitLemma.lean#L58) · [`ready_write`](../BSV2/LunaEdgesLabelsUnitLemma.lean#L77) · [`preprocess`](../BSV2/LunaEdgesLabelsUnitLemma.lean#L90) · [`unit_label_lemma`](../BSV2/LunaEdgesLabelsUnitLemma.lean#L106) |
| [LunaEdgesLabelsUnitProgram](../BSV2/LunaEdgesLabelsUnitProgram.lean) | [`mode_ok`](../BSV2/LunaEdgesLabelsUnitProgram.lean#L18) · [`eq_mode_ok`](../BSV2/LunaEdgesLabelsUnitProgram.lean#L22) · [`query_ok`](../BSV2/LunaEdgesLabelsUnitProgram.lean#L27) · [`header_ok`](../BSV2/LunaEdgesLabelsUnitProgram.lean#L34) · [`input_ok`](../BSV2/LunaEdgesLabelsUnitProgram.lean#L48) · [`output_ok`](../BSV2/LunaEdgesLabelsUnitProgram.lean#L64) · [`run_header`](../BSV2/LunaEdgesLabelsUnitProgram.lean#L79) · [`run_input`](../BSV2/LunaEdgesLabelsUnitProgram.lean#L92) · [`run_output`](../BSV2/LunaEdgesLabelsUnitProgram.lean#L106) |
| [LunaEdgesLabelsUnitQuery](../BSV2/LunaEdgesLabelsUnitQuery.lean) | [`query_run`](../BSV2/LunaEdgesLabelsUnitQuery.lean#L8) · [`input_run`](../BSV2/LunaEdgesLabelsUnitQuery.lean#L30) · [`output_run`](../BSV2/LunaEdgesLabelsUnitQuery.lean#L45) · [`registers`](../BSV2/LunaEdgesLabelsUnitQuery.lean#L60) |
