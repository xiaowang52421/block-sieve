# 主变换的宽批处理

[全部主题](README.md) · [论文结论对照](../PROOF_MAP.md)

124 个模块，299 条署名定理及引理。单击文件名可看完整源码，单击名称可定位到声明。

## `BSV2.RAM.Main.Job.WideJob`

| 源码 | 声明 |
|---|---|
| [LunaEdgesAt](../BSV2/LunaEdgesAt.lean) | — |
| [LunaEdgesAtLaws](../BSV2/LunaEdgesAtLaws.lean) | [`forward_step_aux`](../BSV2/LunaEdgesAtLaws.lean#L17) · [`reverse_step_aux`](../BSV2/LunaEdgesAtLaws.lean#L26) · [`normalAt_frontier`](../BSV2/LunaEdgesAtLaws.lean#L34) · [`remaining_step`](../BSV2/LunaEdgesAtLaws.lean#L42) · [`backAt_step`](../BSV2/LunaEdgesAtLaws.lean#L53) · [`matrixPlate_one`](../BSV2/LunaEdgesAtLaws.lean#L64) · [`remaining_end`](../BSV2/LunaEdgesAtLaws.lean#L70) · [`backAt_end`](../BSV2/LunaEdgesAtLaws.lean#L75) |
| [LunaEdgesBad](../BSV2/LunaEdgesBad.lean) | — |
| [LunaEdgesBadLaws](../BSV2/LunaEdgesBadLaws.lean) | [`normalPlate_supported`](../BSV2/LunaEdgesBadLaws.lean#L16) · [`forward_bad_normal`](../BSV2/LunaEdgesBadLaws.lean#L26) · [`reverse_bad_normal`](../BSV2/LunaEdgesBadLaws.lean#L37) · [`matrixPlate_zero`](../BSV2/LunaEdgesBadLaws.lean#L46) · [`maskPlate_zero`](../BSV2/LunaEdgesBadLaws.lean#L53) · [`maskPlate_false_empty`](../BSV2/LunaEdgesBadLaws.lean#L58) · [`bad_mono`](../BSV2/LunaEdgesBadLaws.lean#L64) |
| [LunaEdgesEven](../BSV2/LunaEdgesEven.lean) | [`badAt_even`](../BSV2/LunaEdgesEven.lean#L14) · [`badAt_even_mod`](../BSV2/LunaEdgesEven.lean#L24) |
| [LunaEdgesPlate](../BSV2/LunaEdgesPlate.lean) | [`luna_choices_ite`](../BSV2/LunaEdgesPlate.lean#L15) · [`edgePlateSum_eq`](../BSV2/LunaEdgesPlate.lean#L27) · [`edgePlateSum_forward`](../BSV2/LunaEdgesPlate.lean#L48) · [`edgePlateSum_reverse`](../BSV2/LunaEdgesPlate.lean#L56) |
| [LunaEdgesPlateDefs](../BSV2/LunaEdgesPlateDefs.lean) | — |
| [LunaEdgesPlateExit](../BSV2/LunaEdgesPlateExit.lean) | [`maskPlate_eval`](../BSV2/LunaEdgesPlateExit.lean#L21) · [`first_exit_forward_plate`](../BSV2/LunaEdgesPlateExit.lean#L29) · [`first_exit_reverse_plate`](../BSV2/LunaEdgesPlateExit.lean#L49) · [`first_exit_forward_plate_mono`](../BSV2/LunaEdgesPlateExit.lean#L68) · [`first_exit_reverse_plate_mono`](../BSV2/LunaEdgesPlateExit.lean#L79) |
| [LunaMovesBufferAdd](../BSV2/LunaMovesBufferAdd.lean) | [`Transition.add`](../BSV2/LunaMovesBufferAdd.lean#L14) |
| [LunaMovesBufferCopy](../BSV2/LunaMovesBufferCopy.lean) | [`Transition.copy`](../BSV2/LunaMovesBufferCopy.lean#L13) |
| [LunaMovesBufferZero](../BSV2/LunaMovesBufferZero.lean) | [`Transition.zero`](../BSV2/LunaMovesBufferZero.lean#L13) |
| [LunaMovesEdgeCalc](../BSV2/LunaMovesEdgeCalc.lean) | [`lunaEdgeCalc`](../BSV2/LunaMovesEdgeCalc.lean#L17) |
| [LunaMovesEdgeValue](../BSV2/LunaMovesEdgeValue.lean) | [`lunaEdgeValue`](../BSV2/LunaMovesEdgeValue.lean#L12) |
| [LunaMovesFeedBuffer](../BSV2/LunaMovesFeedBuffer.lean) | [`luna_enter_buffer`](../BSV2/LunaMovesFeedBuffer.lean#L21) · [`luna_mask_frontier_input`](../BSV2/LunaMovesFeedBuffer.lean#L42) |
| [LunaMovesFeedLoad](../BSV2/LunaMovesFeedLoad.lean) | [`luna_table_input_safe`](../BSV2/LunaMovesFeedLoad.lean#L17) · [`luna_install_load`](../BSV2/LunaMovesFeedLoad.lean#L23) |
| [LunaMovesFeedRows](../BSV2/LunaMovesFeedRows.lean) | [`luna_enter_rows`](../BSV2/LunaMovesFeedRows.lean#L18) |
| [LunaMovesLayer](../BSV2/LunaMovesLayer.lean) | [`luna_piece_le_lap`](../BSV2/LunaMovesLayer.lean#L18) · [`execute`](../BSV2/LunaMovesLayer.lean#L25) |
| [LunaMovesSectionAct](../BSV2/LunaMovesSectionAct.lean) | [`lunaSectionShear_act`](../BSV2/LunaMovesSectionAct.lean#L9) |
| [LunaMovesSectionChoices](../BSV2/LunaMovesSectionChoices.lean) | [`lunaSectionMove_choices`](../BSV2/LunaMovesSectionChoices.lean#L13) |
| [LunaMovesSectionEntry](../BSV2/LunaMovesSectionEntry.lean) | [`lunaShearChoiceEntry_of_eq`](../BSV2/LunaMovesSectionEntry.lean#L11) |
| [LunaMovesSectionInstances](../BSV2/LunaMovesSectionInstances.lean) | — |
| [LunaMovesSectionNext](../BSV2/LunaMovesSectionNext.lean) | [`lunaSectionShear_next`](../BSV2/LunaMovesSectionNext.lean#L9) |
| [LunaMovesSectionPlan](../BSV2/LunaMovesSectionPlan.lean) | [`lunaSectionShear_eq`](../BSV2/LunaMovesSectionPlan.lean#L11) · [`lunaSectionShear_plan`](../BSV2/LunaMovesSectionPlan.lean#L18) |
| [LunaMovesSectionPoint](../BSV2/LunaMovesSectionPoint.lean) | [`lunaSectionMove_point`](../BSV2/LunaMovesSectionPoint.lean#L14) |
| [LunaMovesSectionRefEntry](../BSV2/LunaMovesSectionRefEntry.lean) | [`lunaSectionMove_ref_entry`](../BSV2/LunaMovesSectionRefEntry.lean#L9) |
| [LunaRateAbsorb](../BSV2/LunaRateAbsorb.lean) | [`clock_totalRate_le_load`](../BSV2/LunaRateAbsorb.lean#L13) · [`clock_target_le_goal`](../BSV2/LunaRateAbsorb.lean#L36) |
| [LunaRateBounds](../BSV2/LunaRateBounds.lean) | [`rate_bounds`](../BSV2/LunaRateBounds.lean#L13) |
| [LunaRateBranch](../BSV2/LunaRateBranch.lean) | [`divisor_clock_sq_le_height`](../BSV2/LunaRateBranch.lean#L10) · [`divisor_clock_le`](../BSV2/LunaRateBranch.lean#L35) |
| [LunaRateCapacity](../BSV2/LunaRateCapacity.lean) | [`rateCapacity_of_bounds`](../BSV2/LunaRateCapacity.lean#L15) · [`base_le_temp`](../BSV2/LunaRateCapacity.lean#L27) · [`packs_le_temp`](../BSV2/LunaRateCapacity.lean#L31) · [`tempAt_capacity`](../BSV2/LunaRateCapacity.lean#L38) |
| [LunaRateDense](../BSV2/LunaRateDense.lean) | [`sweep_extent`](../BSV2/LunaRateDense.lean#L13) · [`sweep_extent_rate`](../BSV2/LunaRateDense.lean#L22) · [`fullCost_rate`](../BSV2/LunaRateDense.lean#L32) |
| [LunaRateDenseCold](../BSV2/LunaRateDenseCold.lean) | [`cold_pos_of_exponent`](../BSV2/LunaRateDenseCold.lean#L12) · [`fullCost_rate_cold`](../BSV2/LunaRateDenseCold.lean#L29) |
| [LunaRateDepth](../BSV2/LunaRateDepth.lean) | [`clockAt_power`](../BSV2/LunaRateDepth.lean#L10) |
| [LunaRateLayer](../BSV2/LunaRateLayer.lean) | [`layerUnit_cold`](../BSV2/LunaRateLayer.lean#L19) · [`layerUnit_one`](../BSV2/LunaRateLayer.lean#L65) · [`layerUnit_extent`](../BSV2/LunaRateLayer.lean#L74) · [`scale_div_cancel`](../BSV2/LunaRateLayer.lean#L83) · [`layerUnit_goal`](../BSV2/LunaRateLayer.lean#L86) |
| [LunaRateLayerCost](../BSV2/LunaRateLayerCost.lean) | [`cold_le_layerUnit`](../BSV2/LunaRateLayerCost.lean#L14) · [`tourFee_layerUnit`](../BSV2/LunaRateLayerCost.lean#L25) · [`bothFee_layerUnit`](../BSV2/LunaRateLayerCost.lean#L54) · [`fullCost_layerUnit`](../BSV2/LunaRateLayerCost.lean#L66) |
| [LunaRatePass](../BSV2/LunaRatePass.lean) | [`passFee_rate`](../BSV2/LunaRatePass.lean#L12) |
| [LunaRatePiece](../BSV2/LunaRatePiece.lean) | [`pieceFee_layerUnit`](../BSV2/LunaRatePiece.lean#L29) |
| [LunaRatePieceGoal](../BSV2/LunaRatePieceGoal.lean) | [`pieceFee_goal`](../BSV2/LunaRatePieceGoal.lean#L10) |
| [LunaRatePieceProof](../BSV2/LunaRatePieceProof.lean) | [`piece_margin`](../BSV2/LunaRatePieceProof.lean#L13) · [`points_le_extent`](../BSV2/LunaRatePieceProof.lean#L19) · [`pieceBound_eventually`](../BSV2/LunaRatePieceProof.lean#L26) |
| [LunaRatePieceSum](../BSV2/LunaRatePieceSum.lean) | [`pieceFees_sum`](../BSV2/LunaRatePieceSum.lean#L11) |
| [LunaRateReach](../BSV2/LunaRateReach.lean) | [`transfer_depth`](../BSV2/LunaRateReach.lean#L31) · [`reachScan_layerUnit_eventually`](../BSV2/LunaRateReach.lean#L35) |
| [LunaRateReachPlans](../BSV2/LunaRateReachPlans.lean) | [`ratePlans_length`](../BSV2/LunaRateReachPlans.lean#L17) · [`ratePlans_large`](../BSV2/LunaRateReachPlans.lean#L20) · [`packs_succ_le_rows`](../BSV2/LunaRateReachPlans.lean#L32) |
| [LunaRateReady](../BSV2/LunaRateReady.lean) | — |
| [LunaRateReadyDense](../BSV2/LunaRateReadyDense.lean) | [`ReadyBill.dense_le`](../BSV2/LunaRateReadyDense.lean#L10) |
| [LunaRateReadyThreshold](../BSV2/LunaRateReadyThreshold.lean) | [`readyBill_threshold`](../BSV2/LunaRateReadyThreshold.lean#L10) |
| [LunaRateScan](../BSV2/LunaRateScan.lean) | [`scanBill_le_scalePacked`](../BSV2/LunaRateScan.lean#L14) |
| [LunaRateScanActual](../BSV2/LunaRateScanActual.lean) | [`ratePlans_length_program`](../BSV2/LunaRateScanActual.lean#L11) · [`ratePlans_map_program`](../BSV2/LunaRateScanActual.lean#L15) |
| [LunaRateScanFee](../BSV2/LunaRateScanFee.lean) | [`prefix_charge_le`](../BSV2/LunaRateScanFee.lean#L14) · [`scanFee_layerUnit_eventually`](../BSV2/LunaRateScanFee.lean#L23) |
| [LunaRateScanSum](../BSV2/LunaRateScanSum.lean) | [`rateScanFee_layerUnit_eventually`](../BSV2/LunaRateScanSum.lean#L18) |
| [LunaRateSum](../BSV2/LunaRateSum.lean) | [`passes_rate`](../BSV2/LunaRateSum.lean#L13) · [`passes_total_rate`](../BSV2/LunaRateSum.lean#L41) |
| [LunaReachBranchDef](../BSV2/LunaReachBranchDef.lean) | — |
| [LunaReachBranchRun](../BSV2/LunaReachBranchRun.lean) | [`SparseExecution.run`](../BSV2/LunaReachBranchRun.lean#L13) |
| [LunaReachKernels](../BSV2/LunaReachKernels.lean) | [`layer_le_quoted`](../BSV2/LunaReachKernels.lean#L15) · [`SparseExecution.kernels`](../BSV2/LunaReachKernels.lean#L21) |
| [LunaReachMarkBind](../BSV2/LunaReachMarkBind.lean) | [`flags_above`](../BSV2/LunaReachMarkBind.lean#L13) · [`MarksSet.bind`](../BSV2/LunaReachMarkBind.lean#L17) · [`MarksSet.cost`](../BSV2/LunaReachMarkBind.lean#L33) |
| [LunaReachMarkCandidate](../BSV2/LunaReachMarkCandidate.lean) | [`MarksSet.candidate`](../BSV2/LunaReachMarkCandidate.lean#L16) |
| [LunaReachMarkClear](../BSV2/LunaReachMarkClear.lean) | [`clearFlags`](../BSV2/LunaReachMarkClear.lean#L12) |
| [LunaReachMarkDetect](../BSV2/LunaReachMarkDetect.lean) | [`MarksSet.detect`](../BSV2/LunaReachMarkDetect.lean#L14) |
| [LunaReachMarkGuard](../BSV2/LunaReachMarkGuard.lean) | [`MarksSet.guard`](../BSV2/LunaReachMarkGuard.lean#L12) |
| [LunaReachMarks](../BSV2/LunaReachMarks.lean) | [`MarksSet.apply`](../BSV2/LunaReachMarks.lean#L27) · [`MarksSet.congr`](../BSV2/LunaReachMarks.lean#L33) · [`MarksSet.mono`](../BSV2/LunaReachMarks.lean#L36) |
| [LunaReachMarkStore](../BSV2/LunaReachMarkStore.lean) | [`flags_mark`](../BSV2/LunaReachMarkStore.lean#L12) · [`MarksSet.singleton`](../BSV2/LunaReachMarkStore.lean#L22) |
| [LunaReachMarkUnion](../BSV2/LunaReachMarkUnion.lean) | [`MarkingSet.trans`](../BSV2/LunaReachMarkUnion.lean#L14) · [`MarksSet.biUnion`](../BSV2/LunaReachMarkUnion.lean#L19) |
| [LunaReachMaskFront](../BSV2/LunaReachMaskFront.lean) | [`Stage.maskFront`](../BSV2/LunaReachMaskFront.lean#L17) |
| [LunaReachMeter](../BSV2/LunaReachMeter.lean) | [`Meter.writeNormal`](../BSV2/LunaReachMeter.lean#L17) · [`Meter.addNormal`](../BSV2/LunaReachMeter.lean#L25) · [`Meter.maskFront`](../BSV2/LunaReachMeter.lean#L35) · [`Meter.maskBad`](../BSV2/LunaReachMeter.lean#L43) |
| [LunaReachNormalAdd](../BSV2/LunaReachNormalAdd.lean) | [`Stage.addNormal`](../BSV2/LunaReachNormalAdd.lean#L14) |
| [LunaReachNormalWrite](../BSV2/LunaReachNormalWrite.lean) | [`Stage.writeNormal`](../BSV2/LunaReachNormalWrite.lean#L18) |
| [LunaReachResident](../BSV2/LunaReachResident.lean) | [`ResidentRows.advance`](../BSV2/LunaReachResident.lean#L17) |
| [LunaReachResidentBitmap](../BSV2/LunaReachResidentBitmap.lean) | [`ResidentRows.bitmap`](../BSV2/LunaReachResidentBitmap.lean#L12) |
| [LunaReachTransition](../BSV2/LunaReachTransition.lean) | [`Stores.write`](../BSV2/LunaReachTransition.lean#L13) · [`Transition.put`](../BSV2/LunaReachTransition.lean#L30) |
| [LunaReachWide](../BSV2/LunaReachWide.lean) | [`pointDecode`](../BSV2/LunaReachWide.lean#L10) |
| [LunaScaleBranch](../BSV2/LunaScaleBranch.lean) | [`choose_layers`](../BSV2/LunaScaleBranch.lean#L10) |
| [LunaScaleChoiceWork](../BSV2/LunaScaleChoiceWork.lean) | [`compile_choice`](../BSV2/LunaScaleChoiceWork.lean#L10) |
| [LunaScaleCount](../BSV2/LunaScaleCount.lean) | [`height_pow_bound`](../BSV2/LunaScaleCount.lean#L13) · [`moveCount_bound`](../BSV2/LunaScaleCount.lean#L23) · [`moveCount_wide`](../BSV2/LunaScaleCount.lean#L44) · [`compile_count`](../BSV2/LunaScaleCount.lean#L50) |
| [LunaScaleCountUse](../BSV2/LunaScaleCountUse.lean) | [`use_count`](../BSV2/LunaScaleCountUse.lean#L11) |
| [LunaScaleDenseBranch](../BSV2/LunaScaleDenseBranch.lean) | [`base_region`](../BSV2/LunaScaleDenseBranch.lean#L17) · [`base_mask`](../BSV2/LunaScaleDenseBranch.lean#L25) · [`base_commit`](../BSV2/LunaScaleDenseBranch.lean#L33) · [`choose_dense`](../BSV2/LunaScaleDenseBranch.lean#L38) |
| [LunaScaleEnds](../BSV2/LunaScaleEnds.lean) | [`Meter.startForward`](../BSV2/LunaScaleEnds.lean#L15) · [`Meter.endForward`](../BSV2/LunaScaleEnds.lean#L31) |
| [LunaScaleForwardLaw](../BSV2/LunaScaleForwardLaw.lean) | [`forwardPair_invariant`](../BSV2/LunaScaleForwardLaw.lean#L13) · [`forward_matrixPlate_one`](../BSV2/LunaScaleForwardLaw.lean#L33) · [`forward_remaining_end`](../BSV2/LunaScaleForwardLaw.lean#L39) · [`forwardPair_finish`](../BSV2/LunaScaleForwardLaw.lean#L44) · [`forwardPair_finish_input`](../BSV2/LunaScaleForwardLaw.lean#L50) |
| [LunaScaleForwardPair](../BSV2/LunaScaleForwardPair.lean) | [`forwardPair_zero`](../BSV2/LunaScaleForwardPair.lean#L19) · [`forwardPair_succ`](../BSV2/LunaScaleForwardPair.lean#L22) · [`forwardPair_stop`](../BSV2/LunaScaleForwardPair.lean#L30) |
| [LunaScaleProjection](../BSV2/LunaScaleProjection.lean) | [`remaining_input`](../BSV2/LunaScaleProjection.lean#L13) · [`remaining_input_mask`](../BSV2/LunaScaleProjection.lean#L19) · [`backAt_input`](../BSV2/LunaScaleProjection.lean#L26) · [`backAt_input_mask`](../BSV2/LunaScaleProjection.lean#L33) |
| [LunaScaleRank](../BSV2/LunaScaleRank.lean) | [`rankAt_sq_bound`](../BSV2/LunaScaleRank.lean#L9) |
| [LunaScaleStep](../BSV2/LunaScaleStep.lean) | [`splitStep`](../BSV2/LunaScaleStep.lean#L16) · [`forward_remaining_step`](../BSV2/LunaScaleStep.lean#L24) · [`forward_normal_frontier`](../BSV2/LunaScaleStep.lean#L34) |
| [LunaSectionAbstract](../BSV2/LunaSectionAbstract.lean) | [`section_chain_empty`](../BSV2/LunaSectionAbstract.lean#L10) · [`section_chain_single`](../BSV2/LunaSectionAbstract.lean#L19) · [`section_chain_full`](../BSV2/LunaSectionAbstract.lean#L25) · [`section_expand_empty`](../BSV2/LunaSectionAbstract.lean#L31) |
| [LunaSectionIndex](../BSV2/LunaSectionIndex.lean) | [`sectionPiece_index_even`](../BSV2/LunaSectionIndex.lean#L14) · [`sectionPiece_index_odd`](../BSV2/LunaSectionIndex.lean#L24) · [`sectionReverseShear_reference_weight`](../BSV2/LunaSectionIndex.lean#L38) · [`sectionReverseShear_reference_act`](../BSV2/LunaSectionIndex.lean#L46) · [`sectionReverseMono_at`](../BSV2/LunaSectionIndex.lean#L54) |
| [LunaSectionList](../BSV2/LunaSectionList.lean) | [`section_split_list`](../BSV2/LunaSectionList.lean#L7) |
| [LunaSectionMapChoices](../BSV2/LunaSectionMapChoices.lean) | [`sectionPlan_choiceIndex`](../BSV2/LunaSectionMapChoices.lean#L8) |
| [LunaSectionMaps](../BSV2/LunaSectionMaps.lean) | [`sectionMapEntry_calc`](../BSV2/LunaSectionMaps.lean#L13) |
| [LunaSectionMatrix](../BSV2/LunaSectionMatrix.lean) | [`intervalFamily_join`](../BSV2/LunaSectionMatrix.lean#L24) · [`intervalExpanded_join`](../BSV2/LunaSectionMatrix.lean#L30) · [`intervalAction_join`](../BSV2/LunaSectionMatrix.lean#L39) · [`intervalAction_transpose`](../BSV2/LunaSectionMatrix.lean#L50) · [`intervalFamily_empty`](../BSV2/LunaSectionMatrix.lean#L54) · [`intervalExpanded_empty`](../BSV2/LunaSectionMatrix.lean#L58) · [`intervalAction_empty`](../BSV2/LunaSectionMatrix.lean#L62) · [`intervalFamily_single`](../BSV2/LunaSectionMatrix.lean#L67) · [`intervalExpanded_single`](../BSV2/LunaSectionMatrix.lean#L72) · [`intervalAction_single`](../BSV2/LunaSectionMatrix.lean#L78) · [`intervalFamily_full`](../BSV2/LunaSectionMatrix.lean#L85) · [`intervalAction_full`](../BSV2/LunaSectionMatrix.lean#L89) · [`intervalFamily_request`](../BSV2/LunaSectionMatrix.lean#L94) · [`intervalAction_request`](../BSV2/LunaSectionMatrix.lean#L97) |
| [LunaSectionMono](../BSV2/LunaSectionMono.lean) | [`sectionStep_mono_plan`](../BSV2/LunaSectionMono.lean#L10) · [`sectionStep_mono_act`](../BSV2/LunaSectionMono.lean#L17) |
| [LunaSectionPlanPoint](../BSV2/LunaSectionPlanPoint.lean) | [`sectionPlanPoint`](../BSV2/LunaSectionPlanPoint.lean#L11) |
| [LunaSectionReverse](../BSV2/LunaSectionReverse.lean) | [`section_expand_transpose`](../BSV2/LunaSectionReverse.lean#L15) · [`section_pair_binary`](../BSV2/LunaSectionReverse.lean#L26) · [`section_pair_flip`](../BSV2/LunaSectionReverse.lean#L40) · [`sectionReverseShear_act`](../BSV2/LunaSectionReverse.lean#L50) · [`sectionReverseShear_weight`](../BSV2/LunaSectionReverse.lean#L57) |
| [LunaSectionReverseMono](../BSV2/LunaSectionReverseMono.lean) | [`sectionReverseMono_act`](../BSV2/LunaSectionReverseMono.lean#L24) |
| [LunaSectionSchedule](../BSV2/LunaSectionSchedule.lean) | [`section_sync_even_opt`](../BSV2/LunaSectionSchedule.lean#L11) · [`section_sync_odd_opt`](../BSV2/LunaSectionSchedule.lean#L29) · [`section_sync_even`](../BSV2/LunaSectionSchedule.lean#L47) · [`section_sync_odd`](../BSV2/LunaSectionSchedule.lean#L55) |
| [LunaSectionShearEntry](../BSV2/LunaSectionShearEntry.lean) | [`section_pairEntry_lower`](../BSV2/LunaSectionShearEntry.lean#L9) · [`section_pairEntry_link`](../BSV2/LunaSectionShearEntry.lean#L17) · [`section_shear_link_entry`](../BSV2/LunaSectionShearEntry.lean#L29) · [`section_shear_choice_entry`](../BSV2/LunaSectionShearEntry.lean#L38) |
| [LunaSectionSteps](../BSV2/LunaSectionSteps.lean) | [`sectionProgram_length`](../BSV2/LunaSectionSteps.lean#L15) · [`sectionSteps_join`](../BSV2/LunaSectionSteps.lean#L25) · [`sectionSteps_composite`](../BSV2/LunaSectionSteps.lean#L30) · [`sectionPiece_even`](../BSV2/LunaSectionSteps.lean#L34) · [`sectionPiece_odd`](../BSV2/LunaSectionSteps.lean#L39) · [`sectionStep_act`](../BSV2/LunaSectionSteps.lean#L44) · [`sectionStep_reference`](../BSV2/LunaSectionSteps.lean#L51) · [`sectionReference_balanced`](../BSV2/LunaSectionSteps.lean#L60) · [`sectionReference_weights`](../BSV2/LunaSectionSteps.lean#L64) |
| [LunaSectionTail](../BSV2/LunaSectionTail.lean) | [`tailMap_end`](../BSV2/LunaSectionTail.lean#L14) · [`tailMap_step`](../BSV2/LunaSectionTail.lean#L17) · [`tailMap_step_transpose`](../BSV2/LunaSectionTail.lean#L26) · [`tailMap_start`](../BSV2/LunaSectionTail.lean#L31) · [`tailMap_start_transpose`](../BSV2/LunaSectionTail.lean#L34) · [`action_tailMap`](../BSV2/LunaSectionTail.lean#L37) |
| [LunaSectionTransitionBranch](../BSV2/LunaSectionTransitionBranch.lean) | [`Transition.branch`](../BSV2/LunaSectionTransitionBranch.lean#L13) |
| [LunaSectionTransitionParity](../BSV2/LunaSectionTransitionParity.lean) | [`Transition.parity`](../BSV2/LunaSectionTransitionParity.lean#L11) |
| [LunaSectionTransitionWalk](../BSV2/LunaSectionTransitionWalk.lean) | [`Transition.walk`](../BSV2/LunaSectionTransitionWalk.lean#L12) · [`Transition.walkDown`](../BSV2/LunaSectionTransitionWalk.lean#L34) |
| [LunaSectionVisiblePoint](../BSV2/LunaSectionVisiblePoint.lean) | [`sectionParallelPoint`](../BSV2/LunaSectionVisiblePoint.lean#L11) |
| [LunaSelectBackCore](../BSV2/LunaSelectBackCore.lean) | [`Meter.reverseCore`](../BSV2/LunaSelectBackCore.lean#L19) |
| [LunaSelectBackLoop](../BSV2/LunaSelectBackLoop.lean) | [`Meter.reverseStep`](../BSV2/LunaSelectBackLoop.lean#L14) · [`Meter.reverseLoop`](../BSV2/LunaSelectBackLoop.lean#L32) |
| [LunaSelectBad](../BSV2/LunaSelectBad.lean) | [`badForward_clips`](../BSV2/LunaSelectBad.lean#L12) · [`badReverse_clips`](../BSV2/LunaSelectBad.lean#L23) |
| [LunaSelectBadRequest](../BSV2/LunaSelectBadRequest.lean) | [`project_bad_actions`](../BSV2/LunaSelectBadRequest.lean#L12) · [`project_badForward_clips`](../BSV2/LunaSelectBadRequest.lean#L26) · [`project_badReverse_clips`](../BSV2/LunaSelectBadRequest.lean#L42) |
| [LunaSelectClip](../BSV2/LunaSelectClip.lean) | [`maskPlate_idem`](../BSV2/LunaSelectClip.lean#L10) · [`clip_forward`](../BSV2/LunaSelectClip.lean#L21) · [`clip_reverse`](../BSV2/LunaSelectClip.lean#L26) |
| [LunaSelectMaskBad](../BSV2/LunaSelectMaskBad.lean) | [`Stage.maskBad`](../BSV2/LunaSelectMaskBad.lean#L16) |
| [LunaSelectMaskBadRequest](../BSV2/LunaSelectMaskBadRequest.lean) | [`sectionStep_plan_congr`](../BSV2/LunaSelectMaskBadRequest.lean#L13) · [`odd_section_plan`](../BSV2/LunaSelectMaskBadRequest.lean#L19) · [`project_badAt_forward`](../BSV2/LunaSelectMaskBadRequest.lean#L27) · [`project_badAt_reverse`](../BSV2/LunaSelectMaskBadRequest.lean#L43) |
| [LunaSelectPlate](../BSV2/LunaSelectPlate.lean) | [`portion_forward_plate`](../BSV2/LunaSelectPlate.lean#L13) · [`portion_reverse_plate`](../BSV2/LunaSelectPlate.lean#L22) |
| [LunaSelectRead](../BSV2/LunaSelectRead.lean) | [`flags_commit`](../BSV2/LunaSelectRead.lean#L15) · [`flags_code_test`](../BSV2/LunaSelectRead.lean#L26) |
| [LunaSelectReverse](../BSV2/LunaSelectReverse.lean) | [`Meter.oddReverse`](../BSV2/LunaSelectReverse.lean#L17) |
| [LunaSelectSection](../BSV2/LunaSelectSection.lean) | [`outliers_eq_section`](../BSV2/LunaSelectSection.lean#L13) · [`outliers_same_ref`](../BSV2/LunaSelectSection.lean#L20) |
| [LunaSpaceBase](../BSV2/LunaSpaceBase.lean) | [`luna_product`](../BSV2/LunaSpaceBase.lean#L12) · [`luna_linear`](../BSV2/LunaSpaceBase.lean#L17) · [`luna_fields`](../BSV2/LunaSpaceBase.lean#L23) · [`luna_samples`](../BSV2/LunaSpaceBase.lean#L31) · [`luna_aux`](../BSV2/LunaSpaceBase.lean#L36) · [`luna_groups`](../BSV2/LunaSpaceBase.lean#L47) · [`luna_length`](../BSV2/LunaSpaceBase.lean#L63) · [`luna_aux_bound`](../BSV2/LunaSpaceBase.lean#L72) · [`luna_three`](../BSV2/LunaSpaceBase.lean#L79) · [`luna_finish`](../BSV2/LunaSpaceBase.lean#L81) · [`luna_past_bound`](../BSV2/LunaSpaceBase.lean#L86) · [`luna_fits_pass`](../BSV2/LunaSpaceBase.lean#L125) |
| [LunaSpaceExit](../BSV2/LunaSpaceExit.lean) | [`matrixPlate_full`](../BSV2/LunaSpaceExit.lean#L16) · [`startSet_access_iff`](../BSV2/LunaSpaceExit.lean#L23) · [`maskPlate_output_rows`](../BSV2/LunaSpaceExit.lean#L35) · [`maskPlate_output_reverse`](../BSV2/LunaSpaceExit.lean#L60) |
| [LunaSpaceFinish](../BSV2/LunaSpaceFinish.lean) | [`Installed.after`](../BSV2/LunaSpaceFinish.lean#L16) · [`finish_buffer`](../BSV2/LunaSpaceFinish.lean#L24) |
| [LunaSpaceLayerTimeBasic](../BSV2/LunaSpaceLayerTimeBasic.lean) | — |
| [LunaSpaceLayerTimeGoal](../BSV2/LunaSpaceLayerTimeGoal.lean) | [`layerBill_goal`](../BSV2/LunaSpaceLayerTimeGoal.lean#L11) |
| [LunaSpaceLayerTimeUnit](../BSV2/LunaSpaceLayerTimeUnit.lean) | [`lapFee_layerUnit`](../BSV2/LunaSpaceLayerTimeUnit.lean#L11) · [`layerBill_layerUnit`](../BSV2/LunaSpaceLayerTimeUnit.lean#L37) |
| [LunaSpaceLayout](../BSV2/LunaSpaceLayout.lean) | [`slotAt_zero`](../BSV2/LunaSpaceLayout.lean#L11) · [`slotAt_succ`](../BSV2/LunaSpaceLayout.lean#L14) · [`slotAt_le`](../BSV2/LunaSpaceLayout.lean#L18) · [`baseAt_le_slotAt`](../BSV2/LunaSpaceLayout.lean#L22) · [`slotAt_separate`](../BSV2/LunaSpaceLayout.lean#L25) · [`slotAt_before_flags`](../BSV2/LunaSpaceLayout.lean#L31) · [`flagsAt_le_tempAt`](../BSV2/LunaSpaceLayout.lean#L35) · [`flagRow_before_temp`](../BSV2/LunaSpaceLayout.lean#L38) · [`safe_slotAt`](../BSV2/LunaSpaceLayout.lean#L43) · [`slotAt_frozen`](../BSV2/LunaSpaceLayout.lean#L53) · [`flagsAt_frozen`](../BSV2/LunaSpaceLayout.lean#L57) · [`tempAt_frozen`](../BSV2/LunaSpaceLayout.lean#L61) |
| [LunaSpaceMask](../BSV2/LunaSpaceMask.lean) | [`maskPlate_lane`](../BSV2/LunaSpaceMask.lean#L27) · [`mask_plate`](../BSV2/LunaSpaceMask.lean#L38) |
| [LunaSpacePrepare](../BSV2/LunaSpacePrepare.lean) | [`table_end`](../BSV2/LunaSpacePrepare.lean#L14) · [`mask_end`](../BSV2/LunaSpacePrepare.lean#L20) · [`prepare_flags`](../BSV2/LunaSpacePrepare.lean#L26) |
| [LunaSpaceProject](../BSV2/LunaSpaceProject.lean) | [`matrixPlate_full_forward_mask`](../BSV2/LunaSpaceProject.lean#L10) · [`matrixPlate_full_reverse_mask`](../BSV2/LunaSpaceProject.lean#L16) |
| [LunaSpaceReturn](../BSV2/LunaSpaceReturn.lean) | [`clamp_all`](../BSV2/LunaSpaceReturn.lean#L15) · [`store_back_reverse`](../BSV2/LunaSpaceReturn.lean#L20) |
| [LunaSpaceScatter](../BSV2/LunaSpaceScatter.lean) | [`plateIx_val`](../BSV2/LunaSpaceScatter.lean#L20) · [`plateIx_inj`](../BSV2/LunaSpaceScatter.lean#L26) · [`plate_read`](../BSV2/LunaSpaceScatter.lean#L35) · [`plate_groups`](../BSV2/LunaSpaceScatter.lean#L44) · [`plate_write`](../BSV2/LunaSpaceScatter.lean#L54) · [`prefix_next`](../BSV2/LunaSpaceScatter.lean#L75) · [`prefix_done`](../BSV2/LunaSpaceScatter.lean#L93) · [`scatter_plate`](../BSV2/LunaSpaceScatter.lean#L100) |
| [LunaSpaceSlots](../BSV2/LunaSpaceSlots.lean) | — |
| [LunaSpaceStart](../BSV2/LunaSpaceStart.lean) | [`startSet_thin`](../BSV2/LunaSpaceStart.lean#L16) · [`chart_access`](../BSV2/LunaSpaceStart.lean#L29) · [`startSet_code`](../BSV2/LunaSpaceStart.lean#L32) · [`startSet_iff`](../BSV2/LunaSpaceStart.lean#L37) · [`maskPlate_input`](../BSV2/LunaSpaceStart.lean#L50) |
| [LunaSpaceTransition](../BSV2/LunaSpaceTransition.lean) | [`apply`](../BSV2/LunaSpaceTransition.lean#L14) · [`scope`](../BSV2/LunaSpaceTransition.lean#L19) · [`seq`](../BSV2/LunaSpaceTransition.lean#L24) · [`chain`](../BSV2/LunaSpaceTransition.lean#L33) |
| [LunaSpaceTransitionRules](../BSV2/LunaSpaceTransitionRules.lean) | [`mono`](../BSV2/LunaSpaceTransitionRules.lean#L13) · [`congr`](../BSV2/LunaSpaceTransitionRules.lean#L18) · [`weaken`](../BSV2/LunaSpaceTransitionRules.lean#L24) · [`skip`](../BSV2/LunaSpaceTransitionRules.lean#L32) |
