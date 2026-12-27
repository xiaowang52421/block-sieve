# 主程序与变换阶段

[全部主题](README.md) · [论文结论对照](../PROOF_MAP.md)

282 个模块，681 条署名定理及引理。单击文件名可看完整源码，单击名称可定位到声明。

## `BSV2.RAM.Main`

| 源码 | 声明 |
|---|---|
| [LunaRateReciprocal](../BSV2/LunaRateReciprocal.lean) | [`reciprocal_exists`](../BSV2/LunaRateReciprocal.lean#L6) |
| [LunaRateReciprocalBalance](../BSV2/LunaRateReciprocalBalance.lean) | [`balanced_reciprocal_bounds`](../BSV2/LunaRateReciprocalBalance.lean#L8) · [`balanced_reciprocal_eventually`](../BSV2/LunaRateReciprocalBalance.lean#L40) |
| [LunaRateTransfer](../BSV2/LunaRateTransfer.lean) | [`resolution_amgm`](../BSV2/LunaRateTransfer.lean#L10) · [`nonendpoint_bound`](../BSV2/LunaRateTransfer.lean#L26) |
| [LunaReachInputSProvider](../BSV2/LunaReachInputSProvider.lean) | [`inputS_endpoint`](../BSV2/LunaReachInputSProvider.lean#L11) · [`inputS_provider`](../BSV2/LunaReachInputSProvider.lean#L25) |
| [LunaReachInputSProviderAdaptive](../BSV2/LunaReachInputSProviderAdaptive.lean) | [`inputS_adaptive`](../BSV2/LunaReachInputSProviderAdaptive.lean#L12) |
| [LunaScaleSlowEndpoint](../BSV2/LunaScaleSlowEndpoint.lean) | [`slow_word_ram_height`](../BSV2/LunaScaleSlowEndpoint.lean#L10) |
| [LunaSectionSlowEndpoint](../BSV2/LunaSectionSlowEndpoint.lean) | [`slow_word_ram`](../BSV2/LunaSectionSlowEndpoint.lean#L11) |
| [RAMCRTComponent](../BSV2/RAMCRTComponent.lean) | [`Staged.component`](../BSV2/RAMCRTComponent.lean#L15) |
| [RAMCRTFactor](../BSV2/RAMCRTFactor.lean) | [`part_pos`](../BSV2/RAMCRTFactor.lean#L15) · [`project_val`](../BSV2/RAMCRTFactor.lean#L24) · [`project_selector`](../BSV2/RAMCRTFactor.lean#L27) · [`other`](../BSV2/RAMCRTFactor.lean#L36) · [`recover`](../BSV2/RAMCRTFactor.lean#L46) |
| [RAMCRTLayerBounds](../BSV2/RAMCRTLayerBounds.lean) | [`Layered.staged`](../BSV2/RAMCRTLayerBounds.lean#L21) · [`quarter_of_layers`](../BSV2/RAMCRTLayerBounds.lean#L28) · [`adaptive_of_layers`](../BSV2/RAMCRTLayerBounds.lean#L34) |
| [RAMCRTPartial](../BSV2/RAMCRTPartial.lean) | [`Job.Region.finished`](../BSV2/RAMCRTPartial.lean#L14) · [`small_cost`](../BSV2/RAMCRTPartial.lean#L40) |
| [RAMCRTReduction](../BSV2/RAMCRTReduction.lean) | [`implements`](../BSV2/RAMCRTReduction.lean#L15) · [`quarter_of_stages`](../BSV2/RAMCRTReduction.lean#L19) · [`adaptive_of_stages`](../BSV2/RAMCRTReduction.lean#L27) |
| [RAMCRTSemantics](../BSV2/RAMCRTSemantics.lean) | [`value_eq`](../BSV2/RAMCRTSemantics.lean#L21) · [`sum_eq`](../BSV2/RAMCRTSemantics.lean#L26) · [`sum_insert`](../BSV2/RAMCRTSemantics.lean#L32) |
| [RAMCRTSum](../BSV2/RAMCRTSum.lean) | [`empty_sum`](../BSV2/RAMCRTSum.lean#L17) · [`ExistsSum.insert`](../BSV2/RAMCRTSum.lean#L23) · [`accumulate`](../BSV2/RAMCRTSum.lean#L40) · [`complete`](../BSV2/RAMCRTSum.lean#L46) |
| [RAMCRTWrite](../BSV2/RAMCRTWrite.lean) | [`zero_ok`](../BSV2/RAMCRTWrite.lean#L23) · [`update_ok`](../BSV2/RAMCRTWrite.lean#L31) |
| [RAMEndpoint](../BSV2/RAMEndpoint.lean) | [`quarter_word_ram`](../BSV2/RAMEndpoint.lean#L12) · [`single_word_ram`](../BSV2/RAMEndpoint.lean#L20) · [`subpower_word_ram`](../BSV2/RAMEndpoint.lean#L34) |
| [RAMFromShears](../BSV2/RAMFromShears.lean) | [`uniform_kernels`](../BSV2/RAMFromShears.lean#L19) · [`program_from_shears`](../BSV2/RAMFromShears.lean#L22) · [`unshifted_program`](../BSV2/RAMFromShears.lean#L38) |
| [RAMGeneratedKernels](../BSV2/RAMGeneratedKernels.lean) | [`GeneratedKernels.uniform`](../BSV2/RAMGeneratedKernels.lean#L15) · [`generated_transfer`](../BSV2/RAMGeneratedKernels.lean#L21) · [`generated_resolution`](../BSV2/RAMGeneratedKernels.lean#L27) · [`generated_balanced`](../BSV2/RAMGeneratedKernels.lean#L36) |
| [RAMHeight](../BSV2/RAMHeight.lean) | [`height_den`](../BSV2/RAMHeight.lean#L12) · [`height_resolution`](../BSV2/RAMHeight.lean#L19) · [`height_alpha`](../BSV2/RAMHeight.lean#L24) · [`height_power`](../BSV2/RAMHeight.lean#L30) · [`height_time`](../BSV2/RAMHeight.lean#L36) |
| [RAMMainDeposit](../BSV2/RAMMainDeposit.lean) | [`left`](../BSV2/RAMMainDeposit.lean#L25) · [`depositFirst`](../BSV2/RAMMainDeposit.lean#L28) · [`depositBoth`](../BSV2/RAMMainDeposit.lean#L37) |
| [RAMMainLaunch](../BSV2/RAMMainLaunch.lean) | [`launch`](../BSV2/RAMMainLaunch.lean#L27) |
| [RAMMainShape](../BSV2/RAMMainShape.lean) | [`size`](../BSV2/RAMMainShape.lean#L12) · [`bitSpace`](../BSV2/RAMMainShape.lean#L15) · [`exponent`](../BSV2/RAMMainShape.lean#L23) · [`width`](../BSV2/RAMMainShape.lean#L30) · [`shape`](../BSV2/RAMMainShape.lean#L35) · [`gapAt`](../BSV2/RAMMainShape.lean#L46) |
| [RAMMainState](../BSV2/RAMMainState.lean) | [`two`](../BSV2/RAMMainState.lean#L42) · [`span_bound`](../BSV2/RAMMainState.lean#L45) · [`fits`](../BSV2/RAMMainState.lean#L48) · [`height_bound`](../BSV2/RAMMainState.lean#L51) · [`beforeC`](../BSV2/RAMMainState.lean#L54) · [`beforeA`](../BSV2/RAMMainState.lean#L57) · [`block_wide`](../BSV2/RAMMainState.lean#L60) · [`address`](../BSV2/RAMMainState.lean#L63) · [`labelsA`](../BSV2/RAMMainState.lean#L66) · [`labelsC`](../BSV2/RAMMainState.lean#L70) |
| [RAMPaperBounds](../BSV2/RAMPaperBounds.lean) | [`classical_bound`](../BSV2/RAMPaperBounds.lean#L12) · [`uniform_bound`](../BSV2/RAMPaperBounds.lean#L24) · [`paper_main`](../BSV2/RAMPaperBounds.lean#L36) |
| [RAMPrimePrograms](../BSV2/RAMPrimePrograms.lean) | [`staged_of_provider`](../BSV2/RAMPrimePrograms.lean#L12) · [`staged_classical`](../BSV2/RAMPrimePrograms.lean#L19) · [`staged_adaptive`](../BSV2/RAMPrimePrograms.lean#L25) |
| [RAMResolutionBounds](../BSV2/RAMResolutionBounds.lean) | [`resolution_bounds`](../BSV2/RAMResolutionBounds.lean#L14) · [`balanced_bound`](../BSV2/RAMResolutionBounds.lean#L40) |
| [RAMSelector](../BSV2/RAMSelector.lean) | [`selected_word_ram`](../BSV2/RAMSelector.lean#L11) |
| [RAMTransfer](../BSV2/RAMTransfer.lean) | [`fixed_transfer`](../BSV2/RAMTransfer.lean#L14) · [`shear_transfer`](../BSV2/RAMTransfer.lean#L35) |

## `BSV2.RAM.Main.Job`

| 源码 | 声明 |
|---|---|
| [LunaRateInputSMask](../BSV2/LunaRateInputSMask.lean) | [`masks_input_bound`](../BSV2/LunaRateInputSMask.lean#L9) |
| [LunaScaleRootWork](../BSV2/LunaScaleRootWork.lean) | [`compile_root`](../BSV2/LunaScaleRootWork.lean#L12) |
| [LunaScaleWork](../BSV2/LunaScaleWork.lean) | [`ell_bound`](../BSV2/LunaScaleWork.lean#L13) · [`pow_ell_bound`](../BSV2/LunaScaleWork.lean#L22) · [`compile_weight`](../BSV2/LunaScaleWork.lean#L32) |
| [LunaSectionQuote](../BSV2/LunaSectionQuote.lean) | [`quote_goal_ge_resolution`](../BSV2/LunaSectionQuote.lean#L16) · [`quote_height_le_goal`](../BSV2/LunaSectionQuote.lean#L45) |
| [LunaSectionQuoteJob](../BSV2/LunaSectionQuoteJob.lean) | [`le_quoted`](../BSV2/LunaSectionQuoteJob.lean#L10) |
| [LunaSectionQuoteProfile](../BSV2/LunaSectionQuoteProfile.lean) | [`profiled_quoted`](../BSV2/LunaSectionQuoteProfile.lean#L9) |
| [LunaSelectApply](../BSV2/LunaSelectApply.lean) | [`apply_outliers_keep`](../BSV2/LunaSelectApply.lean#L21) · [`apply_outliers`](../BSV2/LunaSelectApply.lean#L47) |
| [LunaSelectBase](../BSV2/LunaSelectBase.lean) | [`axes_pow`](../BSV2/LunaSelectBase.lean#L25) · [`sum_pick_assigned`](../BSV2/LunaSelectBase.lean#L37) |
| [LunaSelectCombined](../BSV2/LunaSelectCombined.lean) | [`sum_portions_outliers`](../BSV2/LunaSelectCombined.lean#L16) |
| [LunaSelectDetect](../BSV2/LunaSelectDetect.lean) | [`outliers_detect`](../BSV2/LunaSelectDetect.lean#L21) |
| [LunaSelectFlags](../BSV2/LunaSelectFlags.lean) | [`outlierFlags_of_bitmap`](../BSV2/LunaSelectFlags.lean#L19) · [`outlier_charge`](../BSV2/LunaSelectFlags.lean#L27) · [`compile_outliers`](../BSV2/LunaSelectFlags.lean#L48) |
| [LunaSelectKey](../BSV2/LunaSelectKey.lean) | [`outlierKey_le`](../BSV2/LunaSelectKey.lean#L23) · [`outlierKey_mem`](../BSV2/LunaSelectKey.lean#L32) · [`outlierKey_table`](../BSV2/LunaSelectKey.lean#L67) |
| [LunaSelectOutliers](../BSV2/LunaSelectOutliers.lean) | [`outliers_eq_abnormal`](../BSV2/LunaSelectOutliers.lean#L26) · [`outlier_key_eq`](../BSV2/LunaSelectOutliers.lean#L38) |
| [LunaSelectPortion](../BSV2/LunaSelectPortion.lean) | [`sum_portion_above`](../BSV2/LunaSelectPortion.lean#L24) |
| [LunaSelectSigns](../BSV2/LunaSelectSigns.lean) | [`scores_neg`](../BSV2/LunaSelectSigns.lean#L19) · [`portion_union`](../BSV2/LunaSelectSigns.lean#L22) · [`sum_portions_abnormal`](../BSV2/LunaSelectSigns.lean#L41) |
| [RAMBuffersBasic](../BSV2/RAMBuffersBasic.lean) | — |
| [RAMBuffersClip](../BSV2/RAMBuffersClip.lean) | [`Stage.addClip`](../BSV2/RAMBuffersClip.lean#L42) |
| [RAMBuffersCuts](../BSV2/RAMBuffersCuts.lean) | [`accumulate`](../BSV2/RAMBuffersCuts.lean#L38) · [`project`](../BSV2/RAMBuffersCuts.lean#L47) |
| [RAMBuffersLow](../BSV2/RAMBuffersLow.lean) | [`Transition.keep_low`](../BSV2/RAMBuffersLow.lean#L35) · [`putAt_hi`](../BSV2/RAMBuffersLow.lean#L49) |
| [RAMBuffersMeter](../BSV2/RAMBuffersMeter.lean) | [`zero`](../BSV2/RAMBuffersMeter.lean#L47) · [`copy`](../BSV2/RAMBuffersMeter.lean#L51) · [`add`](../BSV2/RAMBuffersMeter.lean#L55) |
| [RAMBuffersStage](../BSV2/RAMBuffersStage.lean) | — |
| [RAMEdgeBind](../BSV2/RAMEdgeBind.lean) | [`Commit.of_above`](../BSV2/RAMEdgeBind.lean#L32) · [`Generated.bind`](../BSV2/RAMEdgeBind.lean#L35) · [`Accrues.bind`](../BSV2/RAMEdgeBind.lean#L49) · [`Accrues.cost`](../BSV2/RAMEdgeBind.lean#L65) |
| [RAMEdgeBitmap](../BSV2/RAMEdgeBitmap.lean) | [`Bitmap.scope`](../BSV2/RAMEdgeBitmap.lean#L39) · [`Bitmap.test`](../BSV2/RAMEdgeBitmap.lean#L46) |
| [RAMEdgeBlock](../BSV2/RAMEdgeBlock.lean) | [`EdgeSpace.block`](../BSV2/RAMEdgeBlock.lean#L40) |
| [RAMEdgeCandidate](../BSV2/RAMEdgeCandidate.lean) | [`EdgeSpace.candidate`](../BSV2/RAMEdgeCandidate.lean#L41) |
| [RAMEdgeCoordinate](../BSV2/RAMEdgeCoordinate.lean) | [`EdgeSpace.coordinate`](../BSV2/RAMEdgeCoordinate.lean#L37) |
| [RAMEdgeEntry](../BSV2/RAMEdgeEntry.lean) | [`Entries.scope`](../BSV2/RAMEdgeEntry.lean#L56) |
| [RAMEdgeGenerate](../BSV2/RAMEdgeGenerate.lean) | [`scope`](../BSV2/RAMEdgeGenerate.lean#L39) · [`of_calc`](../BSV2/RAMEdgeGenerate.lean#L43) · [`run`](../BSV2/RAMEdgeGenerate.lean#L52) |
| [RAMEdgeGuard](../BSV2/RAMEdgeGuard.lean) | [`Accrues.guard`](../BSV2/RAMEdgeGuard.lean#L30) |
| [RAMEdgeLoop](../BSV2/RAMEdgeLoop.lean) | [`Accrues.sum`](../BSV2/RAMEdgeLoop.lean#L33) |
| [RAMEdgeNormal](../BSV2/RAMEdgeNormal.lean) | [`normalPlate_eq`](../BSV2/RAMEdgeNormal.lean#L43) · [`EdgeSpace.normal`](../BSV2/RAMEdgeNormal.lean#L53) |
| [RAMEdgeRank](../BSV2/RAMEdgeRank.lean) | [`rank_fee`](../BSV2/RAMEdgeRank.lean#L30) · [`Accrues.rankSum`](../BSV2/RAMEdgeRank.lean#L41) |
| [RAMEdgeRun](../BSV2/RAMEdgeRun.lean) | [`EdgeSpace.scan`](../BSV2/RAMEdgeRun.lean#L41) |
| [RAMEdgeScan](../BSV2/RAMEdgeScan.lean) | [`selected_count`](../BSV2/RAMEdgeScan.lean#L40) · [`scanFee_exact`](../BSV2/RAMEdgeScan.lean#L47) · [`point_frozen`](../BSV2/RAMEdgeScan.lean#L53) · [`point_wide`](../BSV2/RAMEdgeScan.lean#L58) |
| [RAMEdgeSource](../BSV2/RAMEdgeSource.lean) | [`EdgeSpace.source`](../BSV2/RAMEdgeSource.lean#L40) · [`EdgeSpace.select`](../BSV2/RAMEdgeSource.lean#L55) |
| [RAMEdgeSpace](../BSV2/RAMEdgeSpace.lean) | [`add`](../BSV2/RAMEdgeSpace.lean#L53) |
| [RAMEdgeSpec](../BSV2/RAMEdgeSpec.lean) | [`Enumeration.scope`](../BSV2/RAMEdgeSpec.lean#L57) |
| [RAMEdgeTest](../BSV2/RAMEdgeTest.lean) | [`bit_fits`](../BSV2/RAMEdgeTest.lean#L30) · [`scalar_fits`](../BSV2/RAMEdgeTest.lean#L36) · [`Accrues.detect`](../BSV2/RAMEdgeTest.lean#L41) |
| [RAMEdgeTotal](../BSV2/RAMEdgeTotal.lean) | [`compatible_if`](../BSV2/RAMEdgeTotal.lean#L36) · [`scanned_eq`](../BSV2/RAMEdgeTotal.lean#L41) · [`EdgeSpace.total`](../BSV2/RAMEdgeTotal.lean#L57) |
| [RAMEdgeUpdate](../BSV2/RAMEdgeUpdate.lean) | [`Updating.trans`](../BSV2/RAMEdgeUpdate.lean#L35) · [`Accrues.apply`](../BSV2/RAMEdgeUpdate.lean#L48) · [`Accrues.congr`](../BSV2/RAMEdgeUpdate.lean#L54) · [`Accrues.mono`](../BSV2/RAMEdgeUpdate.lean#L57) |
| [RAMEmitAbsorb](../BSV2/RAMEmitAbsorb.lean) | [`absorb_dispatch`](../BSV2/RAMEmitAbsorb.lean#L33) |
| [RAMEmitActual](../BSV2/RAMEmitActual.lean) | [`Phase.even`](../BSV2/RAMEmitActual.lean#L43) · [`Phase.odd`](../BSV2/RAMEmitActual.lean#L49) |
| [RAMEmitAdvance](../BSV2/RAMEmitAdvance.lean) | [`advance`](../BSV2/RAMEmitAdvance.lean#L36) |
| [RAMEmitAnswer](../BSV2/RAMEmitAnswer.lean) | [`Query.encode`](../BSV2/RAMEmitAnswer.lean#L48) · [`Query.decode`](../BSV2/RAMEmitAnswer.lean#L54) |
| [RAMEmitBound](../BSV2/RAMEmitBound.lean) | [`allowanceAt_le_eventually`](../BSV2/RAMEmitBound.lean#L32) |
| [RAMEmitCompile](../BSV2/RAMEmitCompile.lean) | [`Phase.enumerate`](../BSV2/RAMEmitCompile.lean#L43) |
| [RAMEmitDispatch](../BSV2/RAMEmitDispatch.lean) | [`Round.even`](../BSV2/RAMEmitDispatch.lean#L36) · [`Round.odd`](../BSV2/RAMEmitDispatch.lean#L43) · [`Round.dispatch`](../BSV2/RAMEmitDispatch.lean#L50) |
| [RAMEmitFee](../BSV2/RAMEmitFee.lean) | [`visitsAt_zero`](../BSV2/RAMEmitFee.lean#L43) · [`visitsAt_work`](../BSV2/RAMEmitFee.lean#L47) |
| [RAMEmitIndex](../BSV2/RAMEmitIndex.lean) | [`step_plan_index`](../BSV2/RAMEmitIndex.lean#L36) · [`step_act_index`](../BSV2/RAMEmitIndex.lean#L42) |
| [RAMEmitLayer](../BSV2/RAMEmitLayer.lean) | [`length`](../BSV2/RAMEmitLayer.lean#L56) |
| [RAMEmitMaps](../BSV2/RAMEmitMaps.lean) | [`Phase.mono`](../BSV2/RAMEmitMaps.lean#L37) · [`Phase.shear`](../BSV2/RAMEmitMaps.lean#L47) |
| [RAMEmitMono](../BSV2/RAMEmitMono.lean) | [`mono_visit`](../BSV2/RAMEmitMono.lean#L41) · [`mono_moved`](../BSV2/RAMEmitMono.lean#L47) · [`Query.mono`](../BSV2/RAMEmitMono.lean#L53) |
| [RAMEmitNumeric](../BSV2/RAMEmitNumeric.lean) | [`addNormal`](../BSV2/RAMEmitNumeric.lean#L36) |
| [RAMEmitParity](../BSV2/RAMEmitParity.lean) | [`Phase.on_even`](../BSV2/RAMEmitParity.lean#L41) · [`Phase.on_odd`](../BSV2/RAMEmitParity.lean#L47) |
| [RAMEmitPhase](../BSV2/RAMEmitPhase.lean) | — |
| [RAMEmitReach](../BSV2/RAMEmitReach.lean) | [`frontier_map`](../BSV2/RAMEmitReach.lean#L33) · [`frontier_zero`](../BSV2/RAMEmitReach.lean#L42) · [`frontier_next`](../BSV2/RAMEmitReach.lean#L49) |
| [RAMEmitRound](../BSV2/RAMEmitRound.lean) | [`Enumeration.congr`](../BSV2/RAMEmitRound.lean#L38) |
| [RAMEmitRun](../BSV2/RAMEmitRun.lean) | [`view_commit`](../BSV2/RAMEmitRun.lean#L40) · [`Round.advance`](../BSV2/RAMEmitRun.lean#L45) · [`Round.normal`](../BSV2/RAMEmitRun.lean#L58) |
| [RAMEmitShear](../BSV2/RAMEmitShear.lean) | [`same_choices`](../BSV2/RAMEmitShear.lean#L39) · [`Query.shear`](../BSV2/RAMEmitShear.lean#L49) |
| [RAMEmitWrite](../BSV2/RAMEmitWrite.lean) | [`writeNormal`](../BSV2/RAMEmitWrite.lean#L36) |
| [RAMExitFee](../BSV2/RAMExitFee.lean) | [`projectionFee_le`](../BSV2/RAMExitFee.lean#L33) · [`ProjectionSpace.project`](../BSV2/RAMExitFee.lean#L40) |
| [RAMExitRequest](../BSV2/RAMExitRequest.lean) | [`project_request`](../BSV2/RAMExitRequest.lean#L39) · [`project_tail`](../BSV2/RAMExitRequest.lean#L49) · [`project_single`](../BSV2/RAMExitRequest.lean#L54) · [`project_outliers`](../BSV2/RAMExitRequest.lean#L59) |
| [RAMExitSpace](../BSV2/RAMExitSpace.lean) | — |
| [RAMFrontBound](../BSV2/RAMFrontBound.lean) | [`rowFee_le_eventually`](../BSV2/RAMFrontBound.lean#L32) |
| [RAMFrontBuild](../BSV2/RAMFrontBuild.lean) | [`SparseLayer.buildRows`](../BSV2/RAMFrontBuild.lean#L33) |
| [RAMFrontLoop](../BSV2/RAMFrontLoop.lean) | [`SparseLayer.rows`](../BSV2/RAMFrontLoop.lean#L36) |
| [RAMFrontRows](../BSV2/RAMFrontRows.lean) | [`flagRow_zero`](../BSV2/RAMFrontRows.lean#L35) · [`flagRow_next`](../BSV2/RAMFrontRows.lean#L38) · [`flagRow_le`](../BSV2/RAMFrontRows.lean#L42) · [`FlagRows.next`](../BSV2/RAMFrontRows.lean#L49) · [`flagRow_above`](../BSV2/RAMFrontRows.lean#L61) |
| [RAMFrontStep](../BSV2/RAMFrontStep.lean) | [`flagRow_frozen`](../BSV2/RAMFrontStep.lean#L32) |
| [RAMLongCharge](../BSV2/RAMLongCharge.lean) | [`alpha_bounds`](../BSV2/RAMLongCharge.lean#L16) · [`charge_prep`](../BSV2/RAMLongCharge.lean#L24) |
| [RAMLongLabels](../BSV2/RAMLongLabels.lean) | [`index_limit`](../BSV2/RAMLongLabels.lean#L26) · [`hits_iff`](../BSV2/RAMLongLabels.lean#L33) |
| [RAMLongLoop](../BSV2/RAMLongLoop.lean) | [`Layers.loop`](../BSV2/RAMLongLoop.lean#L32) |
| [RAMLongMask](../BSV2/RAMLongMask.lean) | [`mask`](../BSV2/RAMLongMask.lean#L20) · [`Mask.left`](../BSV2/RAMLongMask.lean#L38) |
| [RAMLongMasked](../BSV2/RAMLongMasked.lean) | [`LayerStored.scratch`](../BSV2/RAMLongMasked.lean#L16) · [`MaskedLayers.toLayers`](../BSV2/RAMLongMasked.lean#L37) |
| [RAMLongMaskRead](../BSV2/RAMLongMaskRead.lean) | [`label_pos`](../BSV2/RAMLongMaskRead.lean#L16) · [`tags_at`](../BSV2/RAMLongMaskRead.lean#L21) · [`key_fast`](../BSV2/RAMLongMaskRead.lean#L29) · [`cutoff_limit`](../BSV2/RAMLongMaskRead.lean#L42) · [`cutoff_fast`](../BSV2/RAMLongMaskRead.lean#L50) |
| [RAMLongMaskTime](../BSV2/RAMLongMaskTime.lean) | [`maskTime_eq`](../BSV2/RAMLongMaskTime.lean#L18) · [`powers_bound`](../BSV2/RAMLongMaskTime.lean#L23) · [`prefix_sum`](../BSV2/RAMLongMaskTime.lean#L30) · [`level_counts`](../BSV2/RAMLongMaskTime.lean#L38) · [`mask_budget`](../BSV2/RAMLongMaskTime.lean#L52) |
| [RAMLongMath](../BSV2/RAMLongMath.lean) | [`forward_spec`](../BSV2/RAMLongMath.lean#L37) · [`transform_pair`](../BSV2/RAMLongMath.lean#L43) |
| [RAMLongPair](../BSV2/RAMLongPair.lean) | [`dual_eq`](../BSV2/RAMLongPair.lean#L22) · [`dual_pair`](../BSV2/RAMLongPair.lean#L28) · [`band_pair`](../BSV2/RAMLongPair.lean#L38) · [`pick_pair`](../BSV2/RAMLongPair.lean#L43) · [`backward_spec`](../BSV2/RAMLongPair.lean#L47) |
| [RAMLongProfile](../BSV2/RAMLongProfile.lean) | [`Profiled.bound`](../BSV2/RAMLongProfile.lean#L24) |
| [RAMLongProgress](../BSV2/RAMLongProgress.lean) | [`Stay.refl`](../BSV2/RAMLongProgress.lean#L19) · [`Stay.trans`](../BSV2/RAMLongProgress.lean#L22) · [`Stay.right`](../BSV2/RAMLongProgress.lean#L25) · [`Changed.stay`](../BSV2/RAMLongProgress.lean#L37) · [`initial_progress`](../BSV2/RAMLongProgress.lean#L47) · [`Progress.next`](../BSV2/RAMLongProgress.lean#L52) · [`Progress.out`](../BSV2/RAMLongProgress.lean#L68) |
| [RAMLongRun](../BSV2/RAMLongRun.lean) | [`forward_layers`](../BSV2/RAMLongRun.lean#L16) · [`backward_layers`](../BSV2/RAMLongRun.lean#L35) · [`LongProgram.stages`](../BSV2/RAMLongRun.lean#L47) |
| [RAMLongSetup](../BSV2/RAMLongSetup.lean) | [`setup_per_layer`](../BSV2/RAMLongSetup.lean#L18) · [`goal_base`](../BSV2/RAMLongSetup.lean#L43) |
| [RAMLongStorage](../BSV2/RAMLongStorage.lean) | [`span_eq`](../BSV2/RAMLongStorage.lean#L22) · [`layer_end`](../BSV2/RAMLongStorage.lean#L26) · [`layer_address`](../BSV2/RAMLongStorage.lean#L31) · [`all_layers`](../BSV2/RAMLongStorage.lean#L39) · [`layer_size`](../BSV2/RAMLongStorage.lean#L52) · [`layer_base`](../BSV2/RAMLongStorage.lean#L55) |
| [RAMLongSupport](../BSV2/RAMLongSupport.lean) | [`layer_add`](../BSV2/RAMLongSupport.lean#L15) · [`Kernels.program`](../BSV2/RAMLongSupport.lean#L29) |
| [RAMLongTouch](../BSV2/RAMLongTouch.lean) | [`refl`](../BSV2/RAMLongTouch.lean#L21) · [`trans`](../BSV2/RAMLongTouch.lean#L23) · [`scratch`](../BSV2/RAMLongTouch.lean#L26) · [`output`](../BSV2/RAMLongTouch.lean#L30) · [`before`](../BSV2/RAMLongTouch.lean#L33) · [`retain`](../BSV2/RAMLongTouch.lean#L38) |
| [RAMMainBucket](../BSV2/RAMMainBucket.lean) | [`many_pack`](../BSV2/RAMMainBucket.lean#L32) · [`group_eq`](../BSV2/RAMMainBucket.lean#L46) · [`striped`](../BSV2/RAMMainBucket.lean#L51) |
| [RAMMainBucketSize](../BSV2/RAMMainBucketSize.lean) | [`packed_eq`](../BSV2/RAMMainBucketSize.lean#L19) · [`packed_bound`](../BSV2/RAMMainBucketSize.lean#L22) · [`packet_pos`](../BSV2/RAMMainBucketSize.lean#L36) · [`panel_bound`](../BSV2/RAMMainBucketSize.lean#L39) · [`packed_room`](../BSV2/RAMMainBucketSize.lean#L45) · [`panel_room`](../BSV2/RAMMainBucketSize.lean#L50) · [`offset_start`](../BSV2/RAMMainBucketSize.lean#L53) · [`offset_end`](../BSV2/RAMMainBucketSize.lean#L56) · [`offset_next`](../BSV2/RAMMainBucketSize.lean#L61) · [`cell_cap`](../BSV2/RAMMainBucketSize.lean#L64) · [`bucketAddr`](../BSV2/RAMMainBucketSize.lean#L66) |
| [RAMMainEnvelope](../BSV2/RAMMainEnvelope.lean) | [`sqrt_budget`](../BSV2/RAMMainEnvelope.lean#L23) · [`cost_log`](../BSV2/RAMMainEnvelope.lean#L26) · [`visits_budget`](../BSV2/RAMMainEnvelope.lean#L35) · [`fast`](../BSV2/RAMMainEnvelope.lean#L49) |
| [RAMMainExit](../BSV2/RAMMainExit.lean) | [`tag_end`](../BSV2/RAMMainExit.lean#L27) · [`Single.tags`](../BSV2/RAMMainExit.lean#L30) · [`extract`](../BSV2/RAMMainExit.lean#L35) |
| [RAMMainField](../BSV2/RAMMainField.lean) | [`rows_pos`](../BSV2/RAMMainField.lean#L27) · [`rank_pos`](../BSV2/RAMMainField.lean#L30) · [`cells_pos`](../BSV2/RAMMainField.lean#L32) · [`relation`](../BSV2/RAMMainField.lean#L34) · [`raw`](../BSV2/RAMMainField.lean#L41) · [`poly_end`](../BSV2/RAMMainField.lean#L46) · [`plan_order`](../BSV2/RAMMainField.lean#L53) · [`inverse_end`](../BSV2/RAMMainField.lean#L56) · [`config`](../BSV2/RAMMainField.lean#L62) |
| [RAMMainFreqTime](../BSV2/RAMMainFreqTime.lean) | [`cells_short`](../BSV2/RAMMainFreqTime.lean#L20) · [`group_time`](../BSV2/RAMMainFreqTime.lean#L27) · [`freq_limit`](../BSV2/RAMMainFreqTime.lean#L44) · [`enough`](../BSV2/RAMMainFreqTime.lean#L48) |
| [RAMMainInverse](../BSV2/RAMMainInverse.lean) | [`Prepared.left`](../BSV2/RAMMainInverse.lean#L17) · [`polyAddr`](../BSV2/RAMMainInverse.lean#L22) · [`invAddr`](../BSV2/RAMMainInverse.lean#L25) · [`inverse`](../BSV2/RAMMainInverse.lean#L27) |
| [RAMMainJoin](../BSV2/RAMMainJoin.lean) | [`adapt`](../BSV2/RAMMainJoin.lean#L19) · [`combine`](../BSV2/RAMMainJoin.lean#L46) |
| [RAMMainLimits](../BSV2/RAMMainLimits.lean) | [`ceiling_wide`](../BSV2/RAMMainLimits.lean#L22) · [`ceiling_fit`](../BSV2/RAMMainLimits.lean#L30) · [`kernel_fit`](../BSV2/RAMMainLimits.lean#L40) |
| [RAMMainLoop](../BSV2/RAMMainLoop.lean) | [`frequencies`](../BSV2/RAMMainLoop.lean#L21) |
| [RAMMainLoopInv](../BSV2/RAMMainLoopInv.lean) | [`Done.init`](../BSV2/RAMMainLoopInv.lean#L25) · [`Done.fill`](../BSV2/RAMMainLoopInv.lean#L28) · [`Done.next`](../BSV2/RAMMainLoopInv.lean#L36) · [`Done.out`](../BSV2/RAMMainLoopInv.lean#L49) |
| [RAMMainMiddle](../BSV2/RAMMainMiddle.lean) | [`middle`](../BSV2/RAMMainMiddle.lean#L26) · [`inverse_limit`](../BSV2/RAMMainMiddle.lean#L34) · [`turn_limits`](../BSV2/RAMMainMiddle.lean#L45) · [`mid_limit`](../BSV2/RAMMainMiddle.lean#L52) · [`mid_eventual`](../BSV2/RAMMainMiddle.lean#L62) |
| [RAMMainMultiply](../BSV2/RAMMainMultiply.lean) | [`Records.left`](../BSV2/RAMMainMultiply.lean#L23) · [`multiply`](../BSV2/RAMMainMultiply.lean#L40) |
| [RAMMainPanel](../BSV2/RAMMainPanel.lean) | [`panelQuery`](../BSV2/RAMMainPanel.lean#L16) · [`panel_eq`](../BSV2/RAMMainPanel.lean#L36) · [`buildPanel`](../BSV2/RAMMainPanel.lean#L40) |
| [RAMMainRegion](../BSV2/RAMMainRegion.lean) | [`refl`](../BSV2/RAMMainRegion.lean#L20) · [`of_keeps`](../BSV2/RAMMainRegion.lean#L22) · [`block_write`](../BSV2/RAMMainRegion.lean#L25) · [`lower`](../BSV2/RAMMainRegion.lean#L28) · [`trans`](../BSV2/RAMMainRegion.lean#L32) · [`next`](../BSV2/RAMMainRegion.lean#L38) · [`switch`](../BSV2/RAMMainRegion.lean#L41) · [`input`](../BSV2/RAMMainRegion.lean#L46) |
| [RAMMainRoute](../BSV2/RAMMainRoute.lean) | [`row_room`](../BSV2/RAMMainRoute.lean#L26) · [`route`](../BSV2/RAMMainRoute.lean#L40) |
| [RAMMainSemantics](../BSV2/RAMMainSemantics.lean) | [`primal.product_eq`](../BSV2/RAMMainSemantics.lean#L31) · [`exact_main`](../BSV2/RAMMainSemantics.lean#L42) |
| [RAMMainStages](../BSV2/RAMMainStages.lean) | [`finish`](../BSV2/RAMMainStages.lean#L44) |
| [RAMMainWeights](../BSV2/RAMMainWeights.lean) | [`coeffs`](../BSV2/RAMMainWeights.lean#L28) · [`Coeffs.left`](../BSV2/RAMMainWeights.lean#L30) · [`panel_at`](../BSV2/RAMMainWeights.lean#L35) · [`panel_zero`](../BSV2/RAMMainWeights.lean#L48) · [`Coeffs.read`](../BSV2/RAMMainWeights.lean#L52) |
| [RAMPassChain](../BSV2/RAMPassChain.lean) | [`front`](../BSV2/RAMPassChain.lean#L34) · [`back`](../BSV2/RAMPassChain.lean#L51) |
| [RAMPassCopy](../BSV2/RAMPassCopy.lean) | [`Tray.protect`](../BSV2/RAMPassCopy.lean#L31) · [`stage_copy`](../BSV2/RAMPassCopy.lean#L37) |
| [RAMPassFee](../BSV2/RAMPassFee.lean) | [`use_within`](../BSV2/RAMPassFee.lean#L31) · [`within_pass`](../BSV2/RAMPassFee.lean#L39) · [`within_scan`](../BSV2/RAMPassFee.lean#L44) |
| [RAMPassMove](../BSV2/RAMPassMove.lean) | [`external`](../BSV2/RAMPassMove.lean#L35) |
| [RAMPassPackets](../BSV2/RAMPassPackets.lean) | [`encode`](../BSV2/RAMPassPackets.lean#L33) · [`pull`](../BSV2/RAMPassPackets.lean#L45) |
| [RAMPassPorts](../BSV2/RAMPassPorts.lean) | [`bank`](../BSV2/RAMPassPorts.lean#L32) · [`sheet`](../BSV2/RAMPassPorts.lean#L35) · [`tray`](../BSV2/RAMPassPorts.lean#L37) · [`stack`](../BSV2/RAMPassPorts.lean#L40) · [`tracks`](../BSV2/RAMPassPorts.lean#L44) · [`Above.lower`](../BSV2/RAMPassPorts.lean#L51) |
| [RAMPassPrepare](../BSV2/RAMPassPrepare.lean) | [`with_pass`](../BSV2/RAMPassPrepare.lean#L28) |
| [RAMPassRecovery](../BSV2/RAMPassRecovery.lean) | [`recover`](../BSV2/RAMPassRecovery.lean#L33) · [`inject`](../BSV2/RAMPassRecovery.lean#L44) |
| [RAMPassRoute](../BSV2/RAMPassRoute.lean) | [`routed_lane`](../BSV2/RAMPassRoute.lean#L33) · [`run`](../BSV2/RAMPassRoute.lean#L49) |
| [RAMPassRun](../BSV2/RAMPassRun.lean) | [`pass_run`](../BSV2/RAMPassRun.lean#L30) |
| [RAMPassScan](../BSV2/RAMPassScan.lean) | [`scan`](../BSV2/RAMPassScan.lean#L44) |
| [RAMPassSpace](../BSV2/RAMPassSpace.lean) | [`sheet_after`](../BSV2/RAMPassSpace.lean#L50) · [`tray_after`](../BSV2/RAMPassSpace.lean#L53) · [`stack_after`](../BSV2/RAMPassSpace.lean#L56) · [`FitsPass.tray`](../BSV2/RAMPassSpace.lean#L59) · [`FitsPass.block_room`](../BSV2/RAMPassSpace.lean#L62) · [`FitsPass.scan_room`](../BSV2/RAMPassSpace.lean#L67) · [`FitsPass.scans`](../BSV2/RAMPassSpace.lean#L72) |
| [RAMPassState](../BSV2/RAMPassState.lean) | [`Prior.advance`](../BSV2/RAMPassState.lean#L33) · [`InPlace.advance`](../BSV2/RAMPassState.lean#L42) |
| [RAMPlateBuffer](../BSV2/RAMPlateBuffer.lean) | [`zero_plate`](../BSV2/RAMPlateBuffer.lean#L33) · [`add_plate`](../BSV2/RAMPlateBuffer.lean#L41) |
| [RAMPlateEffect](../BSV2/RAMPlateEffect.lean) | [`AtScale.contract`](../BSV2/RAMPlateEffect.lean#L39) |
| [RAMPlateExternal](../BSV2/RAMPlateExternal.lean) | [`accumulate`](../BSV2/RAMPlateExternal.lean#L36) |
| [RAMPlateLayout](../BSV2/RAMPlateLayout.lean) | [`extent_eq`](../BSV2/RAMPlateLayout.lean#L41) · [`group_pos`](../BSV2/RAMPlateLayout.lean#L44) · [`pack_bound`](../BSV2/RAMPlateLayout.lean#L49) · [`FitsTray.cost`](../BSV2/RAMPlateLayout.lean#L54) · [`shrink_stretch`](../BSV2/RAMPlateLayout.lean#L66) |
| [RAMPlateLoad](../BSV2/RAMPlateLoad.lean) | [`load_plate`](../BSV2/RAMPlateLoad.lean#L36) |
| [RAMPlateRun](../BSV2/RAMPlateRun.lean) | [`plate_run`](../BSV2/RAMPlateRun.lean#L33) |
| [RAMPlateStore](../BSV2/RAMPlateStore.lean) | [`store_plate`](../BSV2/RAMPlateStore.lean#L36) |
| [RAMPlateTransfer](../BSV2/RAMPlateTransfer.lean) | [`stretch_layout`](../BSV2/RAMPlateTransfer.lean#L33) · [`shrink_layout`](../BSV2/RAMPlateTransfer.lean#L41) · [`hold`](../BSV2/RAMPlateTransfer.lean#L47) · [`plate_size`](../BSV2/RAMPlateTransfer.lean#L51) |
| [RAMRouteBranch](../BSV2/RAMRouteBranch.lean) | [`evenBad`](../BSV2/RAMRouteBranch.lean#L40) · [`forwardBad`](../BSV2/RAMRouteBranch.lean#L50) · [`reverseBad`](../BSV2/RAMRouteBranch.lean#L60) |
| [RAMRouteExecution](../BSV2/RAMRouteExecution.lean) | [`sparseExecution`](../BSV2/RAMRouteExecution.lean#L31) |
| [RAMRouteForward](../BSV2/RAMRouteForward.lean) | [`forwardStep`](../BSV2/RAMRouteForward.lean#L39) · [`forwardLoop`](../BSV2/RAMRouteForward.lean#L50) |
| [RAMRouteOdd](../BSV2/RAMRouteOdd.lean) | [`Meter.oddForward`](../BSV2/RAMRouteOdd.lean#L38) |
| [RAMRoutePair](../BSV2/RAMRoutePair.lean) | [`Transition.keep_bank`](../BSV2/RAMRoutePair.lean#L44) · [`forwardBank_step`](../BSV2/RAMRoutePair.lean#L61) |
| [RAMRouteResults](../BSV2/RAMRouteResults.lean) | [`forward`](../BSV2/RAMRouteResults.lean#L40) · [`startReverse`](../BSV2/RAMRouteResults.lean#L51) · [`reverse`](../BSV2/RAMRouteResults.lean#L63) |
| [RAMRouteUpdate](../BSV2/RAMRouteUpdate.lean) | [`Meter.updateForward`](../BSV2/RAMRouteUpdate.lean#L35) |
| [RAMSampleAddress](../BSV2/RAMSampleAddress.lean) | [`Request.order`](../BSV2/RAMSampleAddress.lean#L27) · [`Express.data`](../BSV2/RAMSampleAddress.lean#L31) · [`order_fast`](../BSV2/RAMSampleAddress.lean#L37) · [`volume_fast`](../BSV2/RAMSampleAddress.lean#L41) · [`of_keeps`](../BSV2/RAMSampleAddress.lean#L50) · [`trans`](../BSV2/RAMSampleAddress.lean#L53) · [`read`](../BSV2/RAMSampleAddress.lean#L59) · [`count`](../BSV2/RAMSampleAddress.lean#L63) |
| [RAMSampleAssigned](../BSV2/RAMSampleAssigned.lean) | [`samples_distinct`](../BSV2/RAMSampleAssigned.lean#L30) · [`samples_exact`](../BSV2/RAMSampleAssigned.lean#L38) |
| [RAMSampleCall](../BSV2/RAMSampleCall.lean) | [`Express.scope`](../BSV2/RAMSampleCall.lean#L48) · [`express_call`](../BSV2/RAMSampleCall.lean#L59) |
| [RAMSampleChosen](../BSV2/RAMSampleChosen.lean) | [`coverage`](../BSV2/RAMSampleChosen.lean#L33) · [`firstSlots_hits`](../BSV2/RAMSampleChosen.lean#L43) |
| [RAMSampleChosenSpec](../BSV2/RAMSampleChosenSpec.lean) | [`chosen_correct`](../BSV2/RAMSampleChosenSpec.lean#L41) |
| [RAMSampleCodes](../BSV2/RAMSampleCodes.lean) | [`coded_answers`](../BSV2/RAMSampleCodes.lean#L40) |
| [RAMSampleCommit](../BSV2/RAMSampleCommit.lean) | [`Commit.read`](../BSV2/RAMSampleCommit.lean#L28) · [`Commit.stay`](../BSV2/RAMSampleCommit.lean#L33) · [`commit`](../BSV2/RAMSampleCommit.lean#L38) |
| [RAMSampleCurve](../BSV2/RAMSampleCurve.lean) | [`curve_fee`](../BSV2/RAMSampleCurve.lean#L31) · [`curve_spec`](../BSV2/RAMSampleCurve.lean#L45) |
| [RAMSampleExecute](../BSV2/RAMSampleExecute.lean) | [`request_run`](../BSV2/RAMSampleExecute.lean#L40) · [`run`](../BSV2/RAMSampleExecute.lean#L51) |
| [RAMSampleLane](../BSV2/RAMSampleLane.lean) | [`samples_forward`](../BSV2/RAMSampleLane.lean#L32) · [`samples_adjoint`](../BSV2/RAMSampleLane.lean#L41) |
| [RAMSampleLoop](../BSV2/RAMSampleLoop.lean) | [`series_run`](../BSV2/RAMSampleLoop.lean#L29) |
| [RAMSampleMerge](../BSV2/RAMSampleMerge.lean) | [`separate_merge`](../BSV2/RAMSampleMerge.lean#L36) · [`answers_merge`](../BSV2/RAMSampleMerge.lean#L40) |
| [RAMSampleMergeBill](../BSV2/RAMSampleMergeBill.lean) | [`merged_bill`](../BSV2/RAMSampleMergeBill.lean#L27) |
| [RAMSampleMergeSpec](../BSV2/RAMSampleMergeSpec.lean) | [`recover_merged`](../BSV2/RAMSampleMergeSpec.lean#L28) |
| [RAMSampleOne](../BSV2/RAMSampleOne.lean) | [`one_scan`](../BSV2/RAMSampleOne.lean#L25) |
| [RAMSamplePair](../BSV2/RAMSamplePair.lean) | [`samples_pair`](../BSV2/RAMSamplePair.lean#L26) |
| [RAMSamplePrice](../BSV2/RAMSamplePrice.lean) | [`floor_span`](../BSV2/RAMSamplePrice.lean#L24) · [`copies`](../BSV2/RAMSamplePrice.lean#L40) · [`cost_ok`](../BSV2/RAMSamplePrice.lean#L46) |
| [RAMSampleRecover](../BSV2/RAMSampleRecover.lean) | [`recover_answers`](../BSV2/RAMSampleRecover.lean#L29) |
| [RAMSampleRun](../BSV2/RAMSampleRun.lean) | [`invoke`](../BSV2/RAMSampleRun.lean#L28) |
| [RAMSampleSeries](../BSV2/RAMSampleSeries.lean) | [`Express.atBand`](../BSV2/RAMSampleSeries.lean#L30) · [`Span.endAt`](../BSV2/RAMSampleSeries.lean#L42) · [`Span.ok`](../BSV2/RAMSampleSeries.lean#L48) · [`next_record`](../BSV2/RAMSampleSeries.lean#L52) |
| [RAMSampleStage](../BSV2/RAMSampleStage.lean) | [`stage`](../BSV2/RAMSampleStage.lean#L24) |
| [RAMSampleSum](../BSV2/RAMSampleSum.lean) | [`series_sum`](../BSV2/RAMSampleSum.lean#L30) · [`all_coords`](../BSV2/RAMSampleSum.lean#L44) |
| [RAMSampleTable](../BSV2/RAMSampleTable.lean) | [`Records.preserve`](../BSV2/RAMSampleTable.lean#L31) · [`compile_request`](../BSV2/RAMSampleTable.lean#L38) · [`section_eval`](../BSV2/RAMSampleTable.lean#L51) |
| [RAMSampleThrough](../BSV2/RAMSampleThrough.lean) | [`Span.other`](../BSV2/RAMSampleThrough.lean#L25) · [`Through.next`](../BSV2/RAMSampleThrough.lean#L52) |
| [RAMSheetApply](../BSV2/RAMSheetApply.lean) | [`cells_mul`](../BSV2/RAMSheetApply.lean#L53) |
| [RAMSheetBill](../BSV2/RAMSheetBill.lean) | [`rows_charge`](../BSV2/RAMSheetBill.lean#L26) · [`compile_sheet`](../BSV2/RAMSheetBill.lean#L33) |
| [RAMSheetBlocks](../BSV2/RAMSheetBlocks.lean) | [`block_mix`](../BSV2/RAMSheetBlocks.lean#L30) · [`receive_at`](../BSV2/RAMSheetBlocks.lean#L47) · [`send_at`](../BSV2/RAMSheetBlocks.lean#L53) |
| [RAMSheetBudget](../BSV2/RAMSheetBudget.lean) | [`full_volume`](../BSV2/RAMSheetBudget.lean#L33) · [`column_bill`](../BSV2/RAMSheetBudget.lean#L42) · [`AtScale.columns_le`](../BSV2/RAMSheetBudget.lean#L53) · [`AtScale.sheet_fees`](../BSV2/RAMSheetBudget.lean#L57) |
| [RAMSheetCoderBill](../BSV2/RAMSheetCoderBill.lean) | [`AtScale.coder_cost`](../BSV2/RAMSheetCoderBill.lean#L33) · [`order_pos`](../BSV2/RAMSheetCoderBill.lean#L43) · [`volume_pos`](../BSV2/RAMSheetCoderBill.lean#L47) |
| [RAMSheetCompile](../BSV2/RAMSheetCompile.lean) | [`survey_work`](../BSV2/RAMSheetCompile.lean#L38) |
| [RAMSheetDual](../BSV2/RAMSheetDual.lean) | [`dual`](../BSV2/RAMSheetDual.lean#L42) · [`front_lane`](../BSV2/RAMSheetDual.lean#L49) |
| [RAMSheetEncode](../BSV2/RAMSheetEncode.lean) | [`packets_run`](../BSV2/RAMSheetEncode.lean#L30) |
| [RAMSheetEntry](../BSV2/RAMSheetEntry.lean) | [`key_number`](../BSV2/RAMSheetEntry.lean#L37) · [`AtScale.span_pos`](../BSV2/RAMSheetEntry.lean#L42) · [`AtScale.active`](../BSV2/RAMSheetEntry.lean#L49) · [`AtScale.payload`](../BSV2/RAMSheetEntry.lean#L54) |
| [RAMSheetExecution](../BSV2/RAMSheetExecution.lean) | [`receive_run`](../BSV2/RAMSheetExecution.lean#L30) · [`sendRows_run`](../BSV2/RAMSheetExecution.lean#L51) |
| [RAMSheetFlat](../BSV2/RAMSheetFlat.lean) | [`lookup_rect`](../BSV2/RAMSheetFlat.lean#L36) · [`AtScale.stored`](../BSV2/RAMSheetFlat.lean#L49) · [`Survey.table`](../BSV2/RAMSheetFlat.lean#L58) |
| [RAMSheetGenerate](../BSV2/RAMSheetGenerate.lean) | [`compile_title`](../BSV2/RAMSheetGenerate.lean#L29) · [`Sizes.fast_end`](../BSV2/RAMSheetGenerate.lean#L48) |
| [RAMSheetHeader](../BSV2/RAMSheetHeader.lean) | [`prep_retain`](../BSV2/RAMSheetHeader.lean#L43) · [`prep_le`](../BSV2/RAMSheetHeader.lean#L56) |
| [RAMSheetKeep](../BSV2/RAMSheetKeep.lean) | [`use_title`](../BSV2/RAMSheetKeep.lean#L29) |
| [RAMSheetMachine](../BSV2/RAMSheetMachine.lean) | [`release_run`](../BSV2/RAMSheetMachine.lean#L29) · [`injectRows_run`](../BSV2/RAMSheetMachine.lean#L48) |
| [RAMSheetPair](../BSV2/RAMSheetPair.lean) | [`pair_sites`](../BSV2/RAMSheetPair.lean#L34) · [`AtScale.send_pair`](../BSV2/RAMSheetPair.lean#L38) |
| [RAMSheetPhysical](../BSV2/RAMSheetPhysical.lean) | [`equiv_mem`](../BSV2/RAMSheetPhysical.lean#L32) · [`enabled_iff`](../BSV2/RAMSheetPhysical.lean#L38) · [`unchart`](../BSV2/RAMSheetPhysical.lean#L43) · [`Stored.retain`](../BSV2/RAMSheetPhysical.lean#L49) · [`ticket_le`](../BSV2/RAMSheetPhysical.lean#L58) · [`weight_eq`](../BSV2/RAMSheetPhysical.lean#L69) |
| [RAMSheetProducts](../BSV2/RAMSheetProducts.lean) | [`fast_encode`](../BSV2/RAMSheetProducts.lean#L41) · [`fast_pull`](../BSV2/RAMSheetProducts.lean#L55) |
| [RAMSheetPull](../BSV2/RAMSheetPull.lean) | [`pullCode_run`](../BSV2/RAMSheetPull.lean#L30) |
| [RAMSheetRavel](../BSV2/RAMSheetRavel.lean) | [`digit_prod`](../BSV2/RAMSheetRavel.lean#L29) · [`lay_ravel`](../BSV2/RAMSheetRavel.lean#L41) · [`ravel_lay`](../BSV2/RAMSheetRavel.lean#L45) · [`expanded_cells`](../BSV2/RAMSheetRavel.lean#L49) · [`expanded_offset`](../BSV2/RAMSheetRavel.lean#L55) · [`stack_flat`](../BSV2/RAMSheetRavel.lean#L62) |
| [RAMSheetRead](../BSV2/RAMSheetRead.lean) | [`scope`](../BSV2/RAMSheetRead.lean#L36) · [`span`](../BSV2/RAMSheetRead.lean#L40) · [`read_ticket`](../BSV2/RAMSheetRead.lean#L46) |
| [RAMSheetReconstruction](../BSV2/RAMSheetReconstruction.lean) | [`on_target`](../BSV2/RAMSheetReconstruction.lean#L30) · [`reconstructed`](../BSV2/RAMSheetReconstruction.lean#L45) |
| [RAMSheetReserve](../BSV2/RAMSheetReserve.lean) | [`sample_size`](../BSV2/RAMSheetReserve.lean#L30) · [`floor_power`](../BSV2/RAMSheetReserve.lean#L44) · [`power_bill`](../BSV2/RAMSheetReserve.lean#L56) |
| [RAMSheetReverse](../BSV2/RAMSheetReverse.lean) | [`block_ext`](../BSV2/RAMSheetReverse.lean#L30) · [`AtScale.back_lane`](../BSV2/RAMSheetReverse.lean#L44) |
| [RAMSheetRows](../BSV2/RAMSheetRows.lean) | [`AtScale.lookup`](../BSV2/RAMSheetRows.lean#L33) · [`Survey.span`](../BSV2/RAMSheetRows.lean#L42) · [`Survey.rows`](../BSV2/RAMSheetRows.lean#L47) |
| [RAMSheetScale](../BSV2/RAMSheetScale.lean) | [`pos`](../BSV2/RAMSheetScale.lean#L41) · [`width_pos`](../BSV2/RAMSheetScale.lean#L44) · [`count`](../BSV2/RAMSheetScale.lean#L49) · [`enough`](../BSV2/RAMSheetScale.lean#L54) |
| [RAMSheetScanPair](../BSV2/RAMSheetScanPair.lean) | [`sum_mod_div`](../BSV2/RAMSheetScanPair.lean#L29) · [`pair_bands`](../BSV2/RAMSheetScanPair.lean#L35) · [`expanded_pair`](../BSV2/RAMSheetScanPair.lean#L42) |
| [RAMSheetSize](../BSV2/RAMSheetSize.lean) | [`grid`](../BSV2/RAMSheetSize.lean#L29) · [`width`](../BSV2/RAMSheetSize.lean#L33) · [`bands_count`](../BSV2/RAMSheetSize.lean#L38) · [`group_size`](../BSV2/RAMSheetSize.lean#L44) · [`extension`](../BSV2/RAMSheetSize.lean#L51) |
| [RAMSheetSource](../BSV2/RAMSheetSource.lean) | [`sheet_source`](../BSV2/RAMSheetSource.lean#L28) |
| [RAMSheetStacks](../BSV2/RAMSheetStacks.lean) | [`blocks_rows`](../BSV2/RAMSheetStacks.lean#L37) · [`rows_blocks`](../BSV2/RAMSheetStacks.lean#L41) · [`row_offset`](../BSV2/RAMSheetStacks.lean#L48) · [`tray_rows`](../BSV2/RAMSheetStacks.lean#L54) |
| [RAMSheetSupport](../BSV2/RAMSheetSupport.lean) | [`centered`](../BSV2/RAMSheetSupport.lean#L28) · [`AtScale.small`](../BSV2/RAMSheetSupport.lean#L32) · [`mix_estimate`](../BSV2/RAMSheetSupport.lean#L43) |
| [RAMSheetSurvey](../BSV2/RAMSheetSurvey.lean) | [`marks`](../BSV2/RAMSheetSurvey.lean#L44) · [`assigned_test`](../BSV2/RAMSheetSurvey.lean#L50) |
| [RAMSheetSymbols](../BSV2/RAMSheetSymbols.lean) | [`packets_lane`](../BSV2/RAMSheetSymbols.lean#L36) · [`pull_pair`](../BSV2/RAMSheetSymbols.lean#L47) |
| [RAMSheetTicket](../BSV2/RAMSheetTicket.lean) | [`Survey.ticket_run`](../BSV2/RAMSheetTicket.lean#L27) |
| [RAMSheetVectors](../BSV2/RAMSheetVectors.lean) | [`vector_at`](../BSV2/RAMSheetVectors.lean#L38) · [`vector_index`](../BSV2/RAMSheetVectors.lean#L43) · [`vector_memory`](../BSV2/RAMSheetVectors.lean#L48) |
| [RAMSheetWeight](../BSV2/RAMSheetWeight.lean) | [`Survey.weight`](../BSV2/RAMSheetWeight.lean#L27) |
| [RAMTourBody](../BSV2/RAMTourBody.lean) | [`body`](../BSV2/RAMTourBody.lean#L36) |
| [RAMTourBoth](../BSV2/RAMTourBoth.lean) | [`combine`](../BSV2/RAMTourBoth.lean#L36) |
| [RAMTourCommit](../BSV2/RAMTourCommit.lean) | [`refl`](../BSV2/RAMTourCommit.lean#L34) · [`trans`](../BSV2/RAMTourCommit.lean#L37) · [`preserve`](../BSV2/RAMTourCommit.lean#L52) |
| [RAMTourDecide](../BSV2/RAMTourDecide.lean) | [`decide_step`](../BSV2/RAMTourDecide.lean#L37) |
| [RAMTourExpress](../BSV2/RAMTourExpress.lean) | [`dispatch_express`](../BSV2/RAMTourExpress.lean#L31) |
| [RAMTourFields](../BSV2/RAMTourFields.lean) | [`register_shape`](../BSV2/RAMTourFields.lean#L32) · [`width_from_grid`](../BSV2/RAMTourFields.lean#L37) · [`grid_wide`](../BSV2/RAMTourFields.lean#L42) · [`dispatch_groups`](../BSV2/RAMTourFields.lean#L46) |
| [RAMTourFire](../BSV2/RAMTourFire.lean) | [`fire`](../BSV2/RAMTourFire.lean#L36) |
| [RAMTourInactive](../BSV2/RAMTourInactive.lean) | [`step_none`](../BSV2/RAMTourInactive.lean#L30) · [`marker_test`](../BSV2/RAMTourInactive.lean#L35) |
| [RAMTourIndex](../BSV2/RAMTourIndex.lean) | [`running_zero`](../BSV2/RAMTourIndex.lean#L33) · [`running_succ`](../BSV2/RAMTourIndex.lean#L37) · [`running_last`](../BSV2/RAMTourIndex.lean#L42) |
| [RAMTourPair](../BSV2/RAMTourPair.lean) | [`Ongoing.next`](../BSV2/RAMTourPair.lean#L38) · [`both_value`](../BSV2/RAMTourPair.lean#L43) |
| [RAMTourProject](../BSV2/RAMTourProject.lean) | [`project`](../BSV2/RAMTourProject.lean#L36) |
| [RAMTourRead](../BSV2/RAMTourRead.lean) | [`read_step`](../BSV2/RAMTourRead.lean#L37) |
| [RAMTourRequest](../BSV2/RAMTourRequest.lean) | [`dispatch_valid`](../BSV2/RAMTourRequest.lean#L36) · [`dispatch_fit`](../BSV2/RAMTourRequest.lean#L39) · [`group_frozen`](../BSV2/RAMTourRequest.lean#L43) · [`weight_frozen`](../BSV2/RAMTourRequest.lean#L51) |
| [RAMTourRun](../BSV2/RAMTourRun.lean) | [`run`](../BSV2/RAMTourRun.lean#L36) |
| [RAMTourSetup](../BSV2/RAMTourSetup.lean) | [`positive_marker`](../BSV2/RAMTourSetup.lean#L57) |
| [RAMTourSigns](../BSV2/RAMTourSigns.lean) | [`TourSpace.place`](../BSV2/RAMTourSigns.lean#L31) · [`TourSpace.sign`](../BSV2/RAMTourSigns.lean#L39) · [`Express.sign`](../BSV2/RAMTourSigns.lean#L46) |
| [RAMTourState](../BSV2/RAMTourState.lean) | [`start_tour`](../BSV2/RAMTourState.lean#L42) · [`Ongoing.update`](../BSV2/RAMTourState.lean#L46) |
| [RAMTourStep](../BSV2/RAMTourStep.lean) | [`step`](../BSV2/RAMTourStep.lean#L36) |
| [RAMTourSum](../BSV2/RAMTourSum.lean) | [`valid_subset`](../BSV2/RAMTourSum.lean#L46) · [`sum_scales`](../BSV2/RAMTourSum.lean#L52) · [`tour_fee`](../BSV2/RAMTourSum.lean#L57) · [`tour_value`](../BSV2/RAMTourSum.lean#L63) |
| [RAMTrackRun](../BSV2/RAMTrackRun.lean) | [`Trail.run`](../BSV2/RAMTrackRun.lean#L37) |
| [RAMTrackScan](../BSV2/RAMTrackScan.lean) | [`Trail.select`](../BSV2/RAMTrackScan.lean#L44) · [`Trail.scan`](../BSV2/RAMTrackScan.lean#L57) |
| [RAMTrackSource](../BSV2/RAMTrackSource.lean) | [`Trail.mark`](../BSV2/RAMTrackSource.lean#L60) |
| [RAMTrackValue](../BSV2/RAMTrackValue.lean) | [`selected_mem`](../BSV2/RAMTrackValue.lean#L34) · [`reached_targets`](../BSV2/RAMTrackValue.lean#L38) · [`reached_eq`](../BSV2/RAMTrackValue.lean#L47) |
| [RAMWarmAbsorb](../BSV2/RAMWarmAbsorb.lean) | [`setup_below`](../BSV2/RAMWarmAbsorb.lean#L20) · [`setup_upper`](../BSV2/RAMWarmAbsorb.lean#L29) · [`charge_setup`](../BSV2/RAMWarmAbsorb.lean#L33) |
| [RAMWarmAction](../BSV2/RAMWarmAction.lean) | [`source_forward`](../BSV2/RAMWarmAction.lean#L21) · [`source_reverse`](../BSV2/RAMWarmAction.lean#L35) · [`result_exact`](../BSV2/RAMWarmAction.lean#L40) |
| [RAMWarmArgs](../BSV2/RAMWarmArgs.lean) | [`clock_frozen`](../BSV2/RAMWarmArgs.lean#L27) · [`available`](../BSV2/RAMWarmArgs.lean#L32) |
| [RAMWarmBridge](../BSV2/RAMWarmBridge.lean) | [`number`](../BSV2/RAMWarmBridge.lean#L29) · [`full_size`](../BSV2/RAMWarmBridge.lean#L31) · [`point_count`](../BSV2/RAMWarmBridge.lean#L35) · [`global_eq`](../BSV2/RAMWarmBridge.lean#L40) |
| [RAMWarmCapacity](../BSV2/RAMWarmCapacity.lean) | [`Capacity.location`](../BSV2/RAMWarmCapacity.lean#L30) · [`capacity`](../BSV2/RAMWarmCapacity.lean#L35) |
| [RAMWarmChosen](../BSV2/RAMWarmChosen.lean) | [`settings`](../BSV2/RAMWarmChosen.lean#L24) · [`kit`](../BSV2/RAMWarmChosen.lean#L28) · [`clock_short`](../BSV2/RAMWarmChosen.lean#L37) |
| [RAMWarmCount](../BSV2/RAMWarmCount.lean) | [`axes_le`](../BSV2/RAMWarmCount.lean#L21) · [`count_run`](../BSV2/RAMWarmCount.lean#L25) · [`count_read`](../BSV2/RAMWarmCount.lean#L34) · [`scale_reg`](../BSV2/RAMWarmCount.lean#L39) · [`smooth_reg`](../BSV2/RAMWarmCount.lean#L43) |
| [RAMWarmDense](../BSV2/RAMWarmDense.lean) | [`dense`](../BSV2/RAMWarmDense.lean#L25) |
| [RAMWarmExecute](../BSV2/RAMWarmExecute.lean) | [`compute`](../BSV2/RAMWarmExecute.lean#L27) · [`execute_whole`](../BSV2/RAMWarmExecute.lean#L39) |
| [RAMWarmFeed](../BSV2/RAMWarmFeed.lean) | [`feed`](../BSV2/RAMWarmFeed.lean#L23) |
| [RAMWarmFees](../BSV2/RAMWarmFees.lean) | [`positive`](../BSV2/RAMWarmFees.lean#L20) · [`scalar`](../BSV2/RAMWarmFees.lean#L23) · [`table_run`](../BSV2/RAMWarmFees.lean#L30) |
| [RAMWarmHeader](../BSV2/RAMWarmHeader.lean) | [`Header.left`](../BSV2/RAMWarmHeader.lean#L28) · [`issue`](../BSV2/RAMWarmHeader.lean#L32) |
| [RAMWarmIndex](../BSV2/RAMWarmIndex.lean) | [`prepare_index`](../BSV2/RAMWarmIndex.lean#L16) |
| [RAMWarmInstall](../BSV2/RAMWarmInstall.lean) | [`install`](../BSV2/RAMWarmInstall.lean#L23) · [`board_run`](../BSV2/RAMWarmInstall.lean#L37) |
| [RAMWarmInvoke](../BSV2/RAMWarmInvoke.lean) | [`prepare_segment`](../BSV2/RAMWarmInvoke.lean#L24) |
| [RAMWarmLayers](../BSV2/RAMWarmLayers.lean) | [`layers`](../BSV2/RAMWarmLayers.lean#L22) · [`dense_layers`](../BSV2/RAMWarmLayers.lean#L33) |
| [RAMWarmLevel](../BSV2/RAMWarmLevel.lean) | [`setup_zero`](../BSV2/RAMWarmLevel.lean#L28) · [`height_short`](../BSV2/RAMWarmLevel.lean#L41) · [`height_calc`](../BSV2/RAMWarmLevel.lean#L44) |
| [RAMWarmLoad](../BSV2/RAMWarmLoad.lean) | [`below`](../BSV2/RAMWarmLoad.lean#L24) · [`load`](../BSV2/RAMWarmLoad.lean#L29) |
| [RAMWarmPermutation](../BSV2/RAMWarmPermutation.lean) | [`prepare_permutation`](../BSV2/RAMWarmPermutation.lean#L18) |
| [RAMWarmPositions](../BSV2/RAMWarmPositions.lean) | [`tables`](../BSV2/RAMWarmPositions.lean#L28) · [`cell`](../BSV2/RAMWarmPositions.lean#L31) · [`origin`](../BSV2/RAMWarmPositions.lean#L34) · [`above`](../BSV2/RAMWarmPositions.lean#L37) · [`split`](../BSV2/RAMWarmPositions.lean#L39) · [`usable`](../BSV2/RAMWarmPositions.lean#L43) · [`input_size`](../BSV2/RAMWarmPositions.lean#L48) · [`board_fast`](../BSV2/RAMWarmPositions.lean#L51) · [`array_fast`](../BSV2/RAMWarmPositions.lean#L56) |
| [RAMWarmRank](../BSV2/RAMWarmRank.lean) | [`rank_shift`](../BSV2/RAMWarmRank.lean#L17) · [`same_generator`](../BSV2/RAMWarmRank.lean#L21) · [`same_coordinate`](../BSV2/RAMWarmRank.lean#L25) · [`same_product`](../BSV2/RAMWarmRank.lean#L30) |
| [RAMWarmRate](../BSV2/RAMWarmRate.lean) | [`price_eq`](../BSV2/RAMWarmRate.lean#L31) · [`threshold`](../BSV2/RAMWarmRate.lean#L39) |
| [RAMWarmResident](../BSV2/RAMWarmResident.lean) | [`directions_left`](../BSV2/RAMWarmResident.lean#L27) · [`Installed.advance`](../BSV2/RAMWarmResident.lean#L37) · [`Installed.commit`](../BSV2/RAMWarmResident.lean#L45) |
| [RAMWarmReturn](../BSV2/RAMWarmReturn.lean) | [`store_back`](../BSV2/RAMWarmReturn.lean#L21) |
| [RAMWarmStripe](../BSV2/RAMWarmStripe.lean) | [`layer_bytes`](../BSV2/RAMWarmStripe.lean#L22) · [`layer_packed`](../BSV2/RAMWarmStripe.lean#L25) · [`layer_ptr`](../BSV2/RAMWarmStripe.lean#L39) |

## `BSV2.RAM.Main.Job.Dense`

| 源码 | 声明 |
|---|---|
| [RAMDenseBalance](../BSV2/RAMDenseBalance.lean) | [`budget`](../BSV2/RAMDenseBalance.lean#L13) · [`program`](../BSV2/RAMDenseBalance.lean#L31) |
| [RAMDenseBands](../BSV2/RAMDenseBands.lean) | [`one_weight`](../BSV2/RAMDenseBands.lean#L13) · [`axes_factor`](../BSV2/RAMDenseBands.lean#L17) · [`bands`](../BSV2/RAMDenseBands.lean#L23) · [`start`](../BSV2/RAMDenseBands.lean#L40) |
| [RAMDenseBound](../BSV2/RAMDenseBound.lean) | [`half`](../BSV2/RAMDenseBound.lean#L17) · [`adaptive_power`](../BSV2/RAMDenseBound.lean#L27) · [`third`](../BSV2/RAMDenseBound.lean#L39) |
| [RAMDenseCorrect](../BSV2/RAMDenseCorrect.lean) | [`stage`](../BSV2/RAMDenseCorrect.lean#L14) · [`component`](../BSV2/RAMDenseCorrect.lean#L19) · [`fixed_order`](../BSV2/RAMDenseCorrect.lean#L25) · [`fixed`](../BSV2/RAMDenseCorrect.lean#L39) |
| [RAMDenseFinite](../BSV2/RAMDenseFinite.lean) | [`finite`](../BSV2/RAMDenseFinite.lean#L13) · [`resolution_bound`](../BSV2/RAMDenseFinite.lean#L34) |
| [RAMDenseTotal](../BSV2/RAMDenseTotal.lean) | [`total`](../BSV2/RAMDenseTotal.lean#L16) |

## `BSV2.RAM.Main.Near`

| 源码 | 声明 |
|---|---|
| [RAMNearAdaptive](../BSV2/RAMNearAdaptive.lean) | [`suitable`](../BSV2/RAMNearAdaptive.lean#L15) · [`components`](../BSV2/RAMNearAdaptive.lean#L29) |
| [RAMNearComponent](../BSV2/RAMNearComponent.lean) | [`one`](../BSV2/RAMNearComponent.lean#L15) |
| [RAMNearCount](../BSV2/RAMNearCount.lean) | [`dense_bound`](../BSV2/RAMNearCount.lean#L17) · [`schedule`](../BSV2/RAMNearCount.lean#L40) |
| [RAMNearOverhead](../BSV2/RAMNearOverhead.lean) | [`free`](../BSV2/RAMNearOverhead.lean#L13) · [`Fits.visits`](../BSV2/RAMNearOverhead.lean#L16) · [`Fits.launch`](../BSV2/RAMNearOverhead.lean#L22) |
| [RAMNearPower](../BSV2/RAMNearPower.lean) | [`absorb`](../BSV2/RAMNearPower.lean#L15) · [`base_le`](../BSV2/RAMNearPower.lean#L32) · [`of_budget`](../BSV2/RAMNearPower.lean#L39) · [`payment`](../BSV2/RAMNearPower.lean#L46) |
| [RAMNearScale](../BSV2/RAMNearScale.lean) | [`Fits.mono`](../BSV2/RAMNearScale.lean#L16) · [`Fits.add`](../BSV2/RAMNearScale.lean#L21) · [`Fits.scale`](../BSV2/RAMNearScale.lean#L30) · [`Fits.strict`](../BSV2/RAMNearScale.lean#L38) |
| [RAMNearSum](../BSV2/RAMNearSum.lean) | [`Added.step`](../BSV2/RAMNearSum.lean#L18) · [`collect`](../BSV2/RAMNearSum.lean#L35) · [`main`](../BSV2/RAMNearSum.lean#L43) |
| [RAMNearUniform](../BSV2/RAMNearUniform.lean) | [`uniform`](../BSV2/RAMNearUniform.lean#L14) · [`quarter_plus`](../BSV2/RAMNearUniform.lean#L26) |
| [RAMNearVisits](../BSV2/RAMNearVisits.lean) | [`pull`](../BSV2/RAMNearVisits.lean#L14) · [`start`](../BSV2/RAMNearVisits.lean#L23) · [`visits`](../BSV2/RAMNearVisits.lean#L30) |
