# 字程序、预处理和存储

[全部主题](README.md) · [论文结论对照](../PROOF_MAP.md)

197 个模块，728 条署名定理及引理。单击文件名可看完整源码，单击名称可定位到声明。

## `BSV2.RAM`

| 源码 | 声明 |
|---|---|
| [BundleDecode](../BSV2/BundleDecode.lean) | [`Expr.call_ok`](../BSV2/BundleDecode.lean#L11) · [`digit_ok`](../BSV2/BundleDecode.lean#L32) · [`partial_le`](../BSV2/BundleDecode.lean#L52) · [`advance_ok`](../BSV2/BundleDecode.lean#L60) |
| [DirectClassify](../BSV2/DirectClassify.lean) | [`Expr.fixedPower_ok`](../BSV2/DirectClassify.lean#L12) · [`pass_step`](../BSV2/DirectClassify.lean#L29) · [`pass_full`](../BSV2/DirectClassify.lean#L34) · [`powerScan_ok`](../BSV2/DirectClassify.lean#L50) |
| [DiscoveryMaximal](../BSV2/DiscoveryMaximal.lean) | [`chosen_maximal`](../BSV2/DiscoveryMaximal.lean#L8) · [`allPrimes_le_of_dvd`](../BSV2/DiscoveryMaximal.lean#L23) · [`chosen_large`](../BSV2/DiscoveryMaximal.lean#L32) · [`tight_limit`](../BSV2/DiscoveryMaximal.lean#L40) · [`tight_time_local`](../BSV2/DiscoveryMaximal.lean#L47) |
| [LunaEdgesAPRFast](../BSV2/LunaEdgesAPRFast.lean) | [`tight_scan_all_ok`](../BSV2/LunaEdgesAPRFast.lean#L16) · [`tight_fast_discover_ok`](../BSV2/LunaEdgesAPRFast.lean#L45) |
| [LunaEdgesAPRFastBounds](../BSV2/LunaEdgesAPRFastBounds.lean) | [`setup_overhead_le`](../BSV2/LunaEdgesAPRFastBounds.lean#L9) · [`tight_search_bound`](../BSV2/LunaEdgesAPRFastBounds.lean#L16) · [`tight_setup_bound`](../BSV2/LunaEdgesAPRFastBounds.lean#L31) · [`tight_setup_time`](../BSV2/LunaEdgesAPRFastBounds.lean#L54) · [`tight_parameter_eventually`](../BSV2/LunaEdgesAPRFastBounds.lean#L65) · [`tight_parameter_sharp`](../BSV2/LunaEdgesAPRFastBounds.lean#L68) · [`tight_discovery_eventually`](../BSV2/LunaEdgesAPRFastBounds.lean#L75) |
| [LunaEdgesFiniteMain](../BSV2/LunaEdgesFiniteMain.lean) | [`tablesWithin_finiteTables`](../BSV2/LunaEdgesFiniteMain.lean#L22) · [`finite_classical`](../BSV2/LunaEdgesFiniteMain.lean#L40) · [`finite_uniform`](../BSV2/LunaEdgesFiniteMain.lean#L52) |
| [LunaMovesFiniteAgreement](../BSV2/LunaMovesFiniteAgreement.lean) | [`wordResult_agree`](../BSV2/LunaMovesFiniteAgreement.lean#L12) · [`tablesWithin_completions`](../BSV2/LunaMovesFiniteAgreement.lean#L21) |
| [LunaMovesFiniteLayout](../BSV2/LunaMovesFiniteLayout.lean) | [`wordBits_mono`](../BSV2/LunaMovesFiniteLayout.lean#L10) · [`correctWithin_word_mono`](../BSV2/LunaMovesFiniteLayout.lean#L13) · [`tablesWithin_word_mono`](../BSV2/LunaMovesFiniteLayout.lean#L21) · [`cell_lt_word`](../BSV2/LunaMovesFiniteLayout.lean#L26) · [`modulus_lt_word`](../BSV2/LunaMovesFiniteLayout.lean#L37) · [`finite_inputs_exist`](../BSV2/LunaMovesFiniteLayout.lean#L46) |
| [LunaMovesFiniteResult](../BSV2/LunaMovesFiniteResult.lean) | [`input_lt_word`](../BSV2/LunaMovesFiniteResult.lean#L13) · [`liftRegs_bound`](../BSV2/LunaMovesFiniteResult.lean#L18) · [`tablesWithin_word_run`](../BSV2/LunaMovesFiniteResult.lean#L32) · [`correctWithin_word_run`](../BSV2/LunaMovesFiniteResult.lean#L59) · [`correctWithin_finite`](../BSV2/LunaMovesFiniteResult.lean#L69) · [`tablesWithin_finite`](../BSV2/LunaMovesFiniteResult.lean#L76) |
| [LunaMovesStaticCmd](../BSV2/LunaMovesStaticCmd.lean) | [`eval_regAgree`](../BSV2/LunaMovesStaticCmd.lean#L15) |
| [LunaMovesStaticDepth](../BSV2/LunaMovesStaticDepth.lean) | [`stackSafe_iff`](../BSV2/LunaMovesStaticDepth.lean#L27) · [`stackSafe_depth`](../BSV2/LunaMovesStaticDepth.lean#L31) · [`stackSafe_iff`](../BSV2/LunaMovesStaticDepth.lean#L54) · [`stackSafe_depth`](../BSV2/LunaMovesStaticDepth.lean#L58) |
| [LunaMovesStaticPaths](../BSV2/LunaMovesStaticPaths.lean) | [`framePath_bound`](../BSV2/LunaMovesStaticPaths.lean#L23) · [`framePath_bound`](../BSV2/LunaMovesStaticPaths.lean#L44) |
| [LunaMovesStaticRegs](../BSV2/LunaMovesStaticRegs.lean) | [`mono`](../BSV2/LunaMovesStaticRegs.lean#L10) · [`push`](../BSV2/LunaMovesStaticRegs.lean#L13) · [`eval_regAgree`](../BSV2/LunaMovesStaticRegs.lean#L34) |
| [LunaMovesTables](../BSV2/LunaMovesTables.lean) | [`pref_tableDelta`](../BSV2/LunaMovesTables.lean#L13) · [`tableDelta_onTable`](../BSV2/LunaMovesTables.lean#L27) · [`tableConvolution_eq`](../BSV2/LunaMovesTables.lean#L37) · [`tableConvolution_agree`](../BSV2/LunaMovesTables.lean#L44) · [`correctWithin_iff_tablesWithin`](../BSV2/LunaMovesTables.lean#L60) |
| [LunaReachQuotientOrder](../BSV2/LunaReachQuotientOrder.lean) | [`slots_lower`](../BSV2/LunaReachQuotientOrder.lean#L9) · [`sortedSlot_mem`](../BSV2/LunaReachQuotientOrder.lean#L20) · [`sortedSlot_involutive`](../BSV2/LunaReachQuotientOrder.lean#L29) · [`sortedSlot_image`](../BSV2/LunaReachQuotientOrder.lean#L46) · [`entry_sorted_large`](../BSV2/LunaReachQuotientOrder.lean#L56) · [`div_small_strict`](../BSV2/LunaReachQuotientOrder.lean#L63) · [`entry_sorted_lt`](../BSV2/LunaReachQuotientOrder.lean#L72) · [`entry_sorted_strictMonoOn`](../BSV2/LunaReachQuotientOrder.lean#L98) |
| [LunaScaleFastRoot](../BSV2/LunaScaleFastRoot.lean) | [`rootTrial_word`](../BSV2/LunaScaleFastRoot.lean#L16) · [`rootBitStep_ok`](../BSV2/LunaScaleFastRoot.lean#L19) |
| [LunaScaleFastRootMath](../BSV2/LunaScaleFastRootMath.lean) | [`rootPrefix_bounds`](../BSV2/LunaScaleFastRootMath.lean#L13) · [`rootPrefix_final`](../BSV2/LunaScaleFastRootMath.lean#L39) · [`rootClog_bound`](../BSV2/LunaScaleFastRootMath.lean#L51) |
| [LunaScaleFastRootOK](../BSV2/LunaScaleFastRootOK.lean) | [`fastRoot_ok`](../BSV2/LunaScaleFastRootOK.lean#L6) |
| [LunaSelectAPRScan](../BSV2/LunaSelectAPRScan.lean) | [`tight_guard_n`](../BSV2/LunaSelectAPRScan.lean#L18) · [`tight_product_fits`](../BSV2/LunaSelectAPRScan.lean#L29) · [`searchCost_gap`](../BSV2/LunaSelectAPRScan.lean#L40) · [`tight_cost_gap`](../BSV2/LunaSelectAPRScan.lean#L49) · [`tight_scan_fast_ok`](../BSV2/LunaSelectAPRScan.lean#L66) · [`tight_scan_ok`](../BSV2/LunaSelectAPRScan.lean#L94) |
| [LunaSelectAPRScanLimit](../BSV2/LunaSelectAPRScanLimit.lean) | [`sharpLimit_fits`](../BSV2/LunaSelectAPRScanLimit.lean#L14) · [`tightLimit_ok`](../BSV2/LunaSelectAPRScanLimit.lean#L31) |
| [LunaSelectAPRScanRate](../BSV2/LunaSelectAPRScanRate.lean) | [`tight_guard_eventually`](../BSV2/LunaSelectAPRScanRate.lean#L9) · [`tightParameter_eq`](../BSV2/LunaSelectAPRScanRate.lean#L15) · [`tightParameter_smooth`](../BSV2/LunaSelectAPRScanRate.lean#L20) · [`tightParameter_log`](../BSV2/LunaSelectAPRScanRate.lean#L35) · [`tightParameter_rank_log`](../BSV2/LunaSelectAPRScanRate.lean#L48) · [`tight_discover_ok`](../BSV2/LunaSelectAPRScanRate.lean#L60) · [`tight_discover_fast_ok`](../BSV2/LunaSelectAPRScanRate.lean#L75) |
| [RAM](../BSV2/RAM.lean) | [`seek_le`](../BSV2/RAM.lean#L52) · [`Good.mono`](../BSV2/RAM.lean#L69) · [`Good.bind`](../BSV2/RAM.lean#L72) · [`good_pay`](../BSV2/RAM.lean#L78) · [`good_loop`](../BSV2/RAM.lean#L81) · [`good_seek`](../BSV2/RAM.lean#L92) |
| [RAMAccess](../BSV2/RAMAccess.lean) | [`size`](../BSV2/RAMAccess.lean#L17) · [`nodes`](../BSV2/RAMAccess.lean#L18) · [`address`](../BSV2/RAMAccess.lean#L22) · [`square`](../BSV2/RAMAccess.lean#L25) · [`count`](../BSV2/RAMAccess.lean#L26) · [`one`](../BSV2/RAMAccess.lean#L27) · [`slots_ok`](../BSV2/RAMAccess.lean#L47) · [`key_ok`](../BSV2/RAMAccess.lean#L53) · [`entry_ok`](../BSV2/RAMAccess.lean#L68) · [`cell_ok`](../BSV2/RAMAccess.lean#L80) · [`load_table`](../BSV2/RAMAccess.lean#L87) · [`lookup_ok`](../BSV2/RAMAccess.lean#L92) |
| [RAMArgs](../BSV2/RAMArgs.lean) | [`push_reindex`](../BSV2/RAMArgs.lean#L19) · [`reindex_eval`](../BSV2/RAMArgs.lean#L24) · [`frame_get`](../BSV2/RAMArgs.lean#L46) · [`Args.length`](../BSV2/RAMArgs.lean#L62) · [`Cmd.call_ok`](../BSV2/RAMArgs.lean#L67) |
| [RAMArithmetic](../BSV2/RAMArithmetic.lean) | [`ModFits.base`](../BSV2/RAMArithmetic.lean#L11) · [`slot_ok`](../BSV2/RAMArithmetic.lean#L16) · [`read_ok`](../BSV2/RAMArithmetic.lean#L19) · [`add_ok`](../BSV2/RAMArithmetic.lean#L22) · [`mul_ok`](../BSV2/RAMArithmetic.lean#L25) · [`sub_ok`](../BSV2/RAMArithmetic.lean#L28) · [`div_ok`](../BSV2/RAMArithmetic.lean#L32) · [`mod_ok`](../BSV2/RAMArithmetic.lean#L36) · [`val_fits`](../BSV2/RAMArithmetic.lean#L46) · [`plus_ok`](../BSV2/RAMArithmetic.lean#L48) · [`times_ok`](../BSV2/RAMArithmetic.lean#L56) · [`val_minus`](../BSV2/RAMArithmetic.lean#L63) · [`minus_ok`](../BSV2/RAMArithmetic.lean#L68) · [`sum_ok`](../BSV2/RAMArithmetic.lean#L79) |
| [RAMArrays](../BSV2/RAMArrays.lean) | [`ArrayAt.left`](../BSV2/RAMArrays.lean#L11) · [`ArrayAt.right`](../BSV2/RAMArrays.lean#L16) · [`Keeps.adjacent`](../BSV2/RAMArrays.lean#L21) · [`Keeps.trans`](../BSV2/RAMArrays.lean#L26) · [`Keeps.subset`](../BSV2/RAMArrays.lean#L29) · [`stream_data`](../BSV2/RAMArrays.lean#L32) · [`index_ok`](../BSV2/RAMArrays.lean#L40) · [`pair_ok`](../BSV2/RAMArrays.lean#L48) · [`zeros_ok`](../BSV2/RAMArrays.lean#L54) |
| [RAMBalance](../BSV2/RAMBalance.lean) | [`round_up_ok`](../BSV2/RAMBalance.lean#L12) · [`group_ok`](../BSV2/RAMBalance.lean#L21) · [`balanced_ok`](../BSV2/RAMBalance.lean#L31) · [`width_ok`](../BSV2/RAMBalance.lean#L47) |
| [RAMBatchAccess](../BSV2/RAMBatchAccess.lean) | [`Separate.symm`](../BSV2/RAMBatchAccess.lean#L16) · [`Separate.keep`](../BSV2/RAMBatchAccess.lean#L18) · [`AddrTable.retain`](../BSV2/RAMBatchAccess.lean#L23) · [`PackedQuery.guard`](../BSV2/RAMBatchAccess.lean#L28) |
| [RAMBatchBitmap](../BSV2/RAMBatchBitmap.lean) | [`Flags.retain`](../BSV2/RAMBatchBitmap.lean#L13) · [`Flags.test`](../BSV2/RAMBatchBitmap.lean#L18) |
| [RAMBatchConjugate](../BSV2/RAMBatchConjugate.lean) | [`rewired`](../BSV2/RAMBatchConjugate.lean#L24) · [`conjugate`](../BSV2/RAMBatchConjugate.lean#L29) |
| [RAMBatchCopy](../BSV2/RAMBatchCopy.lean) | [`flatten_iff`](../BSV2/RAMBatchCopy.lean#L20) · [`Work.copy_groups`](../BSV2/RAMBatchCopy.lean#L29) |
| [RAMBatchMemory](../BSV2/RAMBatchMemory.lean) | [`groups`](../BSV2/RAMBatchMemory.lean#L21) · [`retain`](../BSV2/RAMBatchMemory.lean#L28) · [`rank`](../BSV2/RAMBatchMemory.lean#L33) · [`read`](../BSV2/RAMBatchMemory.lean#L41) · [`AddrTable.read`](../BSV2/RAMBatchMemory.lean#L51) |
| [RAMBatchMove](../BSV2/RAMBatchMove.lean) | [`Work.enter`](../BSV2/RAMBatchMove.lean#L13) · [`Work.leave`](../BSV2/RAMBatchMove.lean#L37) |
| [RAMBatchRoute](../BSV2/RAMBatchRoute.lean) | [`Work.route`](../BSV2/RAMBatchRoute.lean#L19) |
| [RAMBatchTransfer](../BSV2/RAMBatchTransfer.lean) | [`inbound`](../BSV2/RAMBatchTransfer.lean#L23) · [`outbound`](../BSV2/RAMBatchTransfer.lean#L32) · [`back`](../BSV2/RAMBatchTransfer.lean#L40) |
| [RAMBatchWrite](../BSV2/RAMBatchWrite.lean) | [`Work.rows`](../BSV2/RAMBatchWrite.lean#L19) |
| [RAMBurst](../BSV2/RAMBurst.lean) | [`Chain.pulse_ok`](../BSV2/RAMBurst.lean#L18) · [`Chain.batch_ok`](../BSV2/RAMBurst.lean#L34) |
| [RAMBurstTime](../BSV2/RAMBurstTime.lean) | [`trials_le`](../BSV2/RAMBurstTime.lean#L9) · [`Chain.run`](../BSV2/RAMBurstTime.lean#L20) |
| [RAMChain](../BSV2/RAMChain.lean) | [`Cmd.rename_eval`](../BSV2/RAMChain.lean#L18) · [`Cmd.rebind`](../BSV2/RAMChain.lean#L31) · [`Chain.single`](../BSV2/RAMChain.lean#L41) · [`Chain.trans`](../BSV2/RAMChain.lean#L44) · [`Chain.empty`](../BSV2/RAMChain.lean#L52) · [`Chain.enabled`](../BSV2/RAMChain.lean#L54) |
| [RAMComplete](../BSV2/RAMComplete.lean) | [`guard_room`](../BSV2/RAMComplete.lean#L18) · [`Steady.complete`](../BSV2/RAMComplete.lean#L36) |
| [RAMDirect](../BSV2/RAMDirect.lean) | [`div_mem_or_zero`](../BSV2/RAMDirect.lean#L9) · [`previous_ok`](../BSV2/RAMDirect.lean#L34) · [`next_ok`](../BSV2/RAMDirect.lean#L43) · [`mass_ok`](../BSV2/RAMDirect.lean#L49) · [`term_ok`](../BSV2/RAMDirect.lean#L56) · [`direct_ok`](../BSV2/RAMDirect.lean#L69) |
| [RAMDiscover](../BSV2/RAMDiscover.lean) | [`scan_core_ok`](../BSV2/RAMDiscover.lean#L16) · [`discover_ok`](../BSV2/RAMDiscover.lean#L22) · [`parameter_sound`](../BSV2/RAMDiscover.lean#L26) · [`parameter_eventually`](../BSV2/RAMDiscover.lean#L41) · [`uniform_discovery`](../BSV2/RAMDiscover.lean#L44) |
| [RAMDiscoverBase](../BSV2/RAMDiscoverBase.lean) | [`threshold_ok`](../BSV2/RAMDiscoverBase.lean#L12) · [`threshold_fits`](../BSV2/RAMDiscoverBase.lean#L27) |
| [RAMDotAccumulate](../BSV2/RAMDotAccumulate.lean) | [`Work.placePacked`](../BSV2/RAMDotAccumulate.lean#L11) · [`Work.accumulate`](../BSV2/RAMDotAccumulate.lean#L21) |
| [RAMDotCost](../BSV2/RAMDotCost.lean) | [`sum_pair`](../BSV2/RAMDotCost.lean#L12) · [`sum_site`](../BSV2/RAMDotCost.lean#L17) |
| [RAMDotGuard](../BSV2/RAMDotGuard.lean) | [`Work.guarded`](../BSV2/RAMDotGuard.lean#L11) |
| [RAMDotIndexed](../BSV2/RAMDotIndexed.lean) | [`Work.indexed`](../BSV2/RAMDotIndexed.lean#L20) |
| [RAMDotLane](../BSV2/RAMDotLane.lean) | [`Mixer.at_lane`](../BSV2/RAMDotLane.lean#L12) |
| [RAMDotPacked](../BSV2/RAMDotPacked.lean) | [`broadcast`](../BSV2/RAMDotPacked.lean#L11) · [`binary`](../BSV2/RAMDotPacked.lean#L15) |
| [RAMDotRows](../BSV2/RAMDotRows.lean) | [`Work.pricedRows`](../BSV2/RAMDotRows.lean#L14) |
| [RAMDotRule](../BSV2/RAMDotRule.lean) | [`visits_sum`](../BSV2/RAMDotRule.lean#L26) |
| [RAMDotRun](../BSV2/RAMDotRun.lean) | [`Mixer.run`](../BSV2/RAMDotRun.lean#L15) |
| [RAMDotTerm](../BSV2/RAMDotTerm.lean) | [`term`](../BSV2/RAMDotTerm.lean#L19) · [`inside`](../BSV2/RAMDotTerm.lean#L40) |
| [RAMDotTranspose](../BSV2/RAMDotTranspose.lean) | [`Mixer.Source.transpose`](../BSV2/RAMDotTranspose.lean#L16) |
| [RAMDyadic](../BSV2/RAMDyadic.lean) | [`dynamic_add`](../BSV2/RAMDyadic.lean#L17) · [`dynamic_mul`](../BSV2/RAMDyadic.lean#L26) · [`Fit.power`](../BSV2/RAMDyadic.lean#L45) · [`Fit.period`](../BSV2/RAMDyadic.lean#L51) · [`Fit.two`](../BSV2/RAMDyadic.lean#L54) · [`phaseWord_ok`](../BSV2/RAMDyadic.lean#L58) · [`modWord_ok`](../BSV2/RAMDyadic.lean#L68) |
| [RAMEmit](../BSV2/RAMEmit.lean) | [`emit_range`](../BSV2/RAMEmit.lean#L17) · [`emit_ok`](../BSV2/RAMEmit.lean#L51) · [`tables_fit`](../BSV2/RAMEmit.lean#L61) |
| [RAMFactoryWhole](../BSV2/RAMFactoryWhole.lean) | [`Work.whole`](../BSV2/RAMFactoryWhole.lean#L10) · [`before_buffer`](../BSV2/RAMFactoryWhole.lean#L17) |
| [RAMFallback](../BSV2/RAMFallback.lean) | [`direct_query_ok`](../BSV2/RAMFallback.lean#L20) · [`direct_time`](../BSV2/RAMFallback.lean#L42) · [`fallback_ok`](../BSV2/RAMFallback.lean#L49) · [`fallback_correct`](../BSV2/RAMFallback.lean#L60) |
| [RAMGate](../BSV2/RAMGate.lean) | [`first_le`](../BSV2/RAMGate.lean#L40) · [`second_le`](../BSV2/RAMGate.lean#L45) · [`code_ok`](../BSV2/RAMGate.lean#L50) |
| [RAMImage](../BSV2/RAMImage.lean) | [`bits_lt`](../BSV2/RAMImage.lean#L14) · [`bits_at`](../BSV2/RAMImage.lean#L22) · [`encode_rep`](../BSV2/RAMImage.lean#L33) · [`records_at`](../BSV2/RAMImage.lean#L55) · [`image_code`](../BSV2/RAMImage.lean#L73) · [`image_links`](../BSV2/RAMImage.lean#L78) · [`image_input`](../BSV2/RAMImage.lean#L84) · [`from_image`](../BSV2/RAMImage.lean#L94) |
| [RAMInvariant](../BSV2/RAMInvariant.lean) | [`loop_invariant`](../BSV2/RAMInvariant.lean#L10) · [`yes_ok`](../BSV2/RAMInvariant.lean#L27) · [`no_ok`](../BSV2/RAMInvariant.lean#L35) · [`repeat_inv`](../BSV2/RAMInvariant.lean#L43) · [`repeat_const`](../BSV2/RAMInvariant.lean#L54) |
| [RAMKernelBound](../BSV2/RAMKernelBound.lean) | [`Cube.time_le`](../BSV2/RAMKernelBound.lean#L9) · [`Tile.time_le`](../BSV2/RAMKernelBound.lean#L16) · [`lane_exp_lt`](../BSV2/RAMKernelBound.lean#L23) · [`transpose_time`](../BSV2/RAMKernelBound.lean#L28) · [`tile_words`](../BSV2/RAMKernelBound.lean#L32) |
| [RAMLayout](../BSV2/RAMLayout.lean) | [`slots_le`](../BSV2/RAMLayout.lean#L14) · [`key_mem`](../BSV2/RAMLayout.lean#L19) · [`entry_key`](../BSV2/RAMLayout.lean#L29) · [`entry_big`](../BSV2/RAMLayout.lean#L36) · [`entry_mem`](../BSV2/RAMLayout.lean#L46) · [`key_entry`](../BSV2/RAMLayout.lean#L52) · [`sum_entries`](../BSV2/RAMLayout.lean#L61) · [`slots_card`](../BSV2/RAMLayout.lean#L76) · [`cell_ne`](../BSV2/RAMLayout.lean#L86) · [`inputs_write`](../BSV2/RAMLayout.lean#L89) · [`init_ok`](../BSV2/RAMLayout.lean#L104) |
| [RAMLog](../BSV2/RAMLog.lean) | [`log_eq_clog`](../BSV2/RAMLog.lean#L9) · [`log_n_le`](../BSV2/RAMLog.lean#L14) · [`floor_ok`](../BSV2/RAMLog.lean#L23) |
| [RAMMainFront](../BSV2/RAMMainFront.lean) | [`Budgeted.scale`](../BSV2/RAMMainFront.lean#L8) · [`Budgeted.linear`](../BSV2/RAMMainFront.lean#L17) · [`budget`](../BSV2/RAMMainFront.lean#L24) · [`front`](../BSV2/RAMMainFront.lean#L40) |
| [RAMMark](../BSV2/RAMMark.lean) | [`Keeps.write_at`](../BSV2/RAMMark.lean#L8) · [`entire`](../BSV2/RAMMark.lean#L23) · [`partial_succ`](../BSV2/RAMMark.lean#L32) · [`bitmap_set`](../BSV2/RAMMark.lean#L36) · [`mark_ok`](../BSV2/RAMMark.lean#L49) |
| [RAMNat](../BSV2/RAMNat.lean) | [`square_test_ok`](../BSV2/RAMNat.lean#L16) · [`root_ok`](../BSV2/RAMNat.lean#L36) · [`clog_le`](../BSV2/RAMNat.lean#L47) · [`exp_clog`](../BSV2/RAMNat.lean#L50) · [`ceil_test_ok`](../BSV2/RAMNat.lean#L59) · [`ceil_ok`](../BSV2/RAMNat.lean#L74) |
| [RAMOverlap](../BSV2/RAMOverlap.lean) | [`overlap_ok`](../BSV2/RAMOverlap.lean#L14) · [`chunkOut_digit`](../BSV2/RAMOverlap.lean#L40) · [`chunkOut_clean`](../BSV2/RAMOverlap.lean#L45) |
| [RAMPadCombine](../BSV2/RAMPadCombine.lean) | [`Work.map_rows`](../BSV2/RAMPadCombine.lean#L13) · [`Work.zero_rows`](../BSV2/RAMPadCombine.lean#L36) |
| [RAMPadLine](../BSV2/RAMPadLine.lean) | [`line`](../BSV2/RAMPadLine.lean#L17) |
| [RAMPadRows](../BSV2/RAMPadRows.lean) | [`Work.pad_rows`](../BSV2/RAMPadRows.lean#L16) |
| [RAMPlaneCode](../BSV2/RAMPlaneCode.lean) | [`right_ok`](../BSV2/RAMPlaneCode.lean#L11) · [`left_ok`](../BSV2/RAMPlaneCode.lean#L15) · [`exp_ok`](../BSV2/RAMPlaneCode.lean#L19) · [`and_ok`](../BSV2/RAMPlaneCode.lean#L26) · [`or_ok`](../BSV2/RAMPlaneCode.lean#L30) · [`Space.total`](../BSV2/RAMPlaneCode.lean#L41) · [`Space.span`](../BSV2/RAMPlaneCode.lean#L46) · [`Space.lanes`](../BSV2/RAMPlaneCode.lean#L49) · [`span_ok`](../BSV2/RAMPlaneCode.lean#L73) · [`shift_ok`](../BSV2/RAMPlaneCode.lean#L76) · [`place_ok`](../BSV2/RAMPlaneCode.lean#L80) · [`clause_ok`](../BSV2/RAMPlaneCode.lean#L88) · [`combine_ok`](../BSV2/RAMPlaneCode.lean#L94) · [`binary_ok`](../BSV2/RAMPlaneCode.lean#L105) |
| [RAMPreamble](../BSV2/RAMPreamble.lean) | [`scratch_room`](../BSV2/RAMPreamble.lean#L31) · [`input_frame`](../BSV2/RAMPreamble.lean#L40) · [`initialize_ok`](../BSV2/RAMPreamble.lean#L50) · [`classical_init`](../BSV2/RAMPreamble.lean#L82) · [`adaptive_init`](../BSV2/RAMPreamble.lean#L84) |
| [RAMProduct](../BSV2/RAMProduct.lean) | [`product_zero`](../BSV2/RAMProduct.lean#L14) · [`cap_mul`](../BSV2/RAMProduct.lean#L21) · [`product_step`](../BSV2/RAMProduct.lean#L25) · [`product_body`](../BSV2/RAMProduct.lean#L41) · [`prime_product_ok`](../BSV2/RAMProduct.lean#L77) |
| [RAMRates](../BSV2/RAMRates.lean) | [`rate_nonneg`](../BSV2/RAMRates.lean#L17) · [`Budgeted.mono`](../BSV2/RAMRates.lean#L21) · [`Budgeted.raise`](../BSV2/RAMRates.lean#L28) · [`Budgeted.add`](../BSV2/RAMRates.lean#L35) · [`Budgeted.window`](../BSV2/RAMRates.lean#L44) · [`Budgeted.quarter`](../BSV2/RAMRates.lean#L58) · [`Budgeted.relaxed`](../BSV2/RAMRates.lean#L69) · [`Budgeted.subpower`](../BSV2/RAMRates.lean#L91) |
| [RAMRules](../BSV2/RAMRules.lean) | [`lit_ok`](../BSV2/RAMRules.lean#L14) · [`reg_ok`](../BSV2/RAMRules.lean#L16) · [`load_ok`](../BSV2/RAMRules.lean#L19) · [`op_ok`](../BSV2/RAMRules.lean#L23) · [`lt_ok`](../BSV2/RAMRules.lean#L28) · [`eq_ok`](../BSV2/RAMRules.lean#L32) · [`yes_ok`](../BSV2/RAMRules.lean#L36) · [`no_ok`](../BSV2/RAMRules.lean#L44) · [`save_ok`](../BSV2/RAMRules.lean#L52) · [`fold_ok`](../BSV2/RAMRules.lean#L58) · [`seek_ok`](../BSV2/RAMRules.lean#L66) · [`result_le`](../BSV2/RAMRules.lean#L76) · [`store_ok`](../BSV2/RAMRules.lean#L116) · [`seq_ok`](../BSV2/RAMRules.lean#L122) · [`save_ok`](../BSV2/RAMRules.lean#L128) · [`repeat_ok`](../BSV2/RAMRules.lean#L134) |
| [RAMScale](../BSV2/RAMScale.lean) | [`word_fits`](../BSV2/RAMScale.lean#L11) · [`word_bits_bounds`](../BSV2/RAMScale.lean#L16) · [`height_clog`](../BSV2/RAMScale.lean#L24) · [`height_le`](../BSV2/RAMScale.lean#L31) · [`ell_le_height`](../BSV2/RAMScale.lean#L34) · [`scale_small`](../BSV2/RAMScale.lean#L36) · [`height_ok`](../BSV2/RAMScale.lean#L47) · [`ell_ok`](../BSV2/RAMScale.lean#L58) · [`cube_ok`](../BSV2/RAMScale.lean#L68) |
| [RAMScaledBasic](../BSV2/RAMScaledBasic.lean) | [`lift`](../BSV2/RAMScaledBasic.lean#L17) · [`post`](../BSV2/RAMScaledBasic.lean#L20) · [`cost`](../BSV2/RAMScaledBasic.lean#L24) · [`mono`](../BSV2/RAMScaledBasic.lean#L34) · [`bind`](../BSV2/RAMScaledBasic.lean#L39) · [`guard`](../BSV2/RAMScaledBasic.lean#L47) |
| [RAMScaledBranch](../BSV2/RAMScaledBranch.lean) | [`Work.splitOn`](../BSV2/RAMScaledBranch.lean#L12) · [`Scaled.branch`](../BSV2/RAMScaledBranch.lean#L38) |
| [RAMScaledSeq](../BSV2/RAMScaledSeq.lean) | [`seq`](../BSV2/RAMScaledSeq.lean#L14) · [`chain`](../BSV2/RAMScaledSeq.lean#L38) |
| [RAMScaledWalk](../BSV2/RAMScaledWalk.lean) | [`scaled_loop_bound`](../BSV2/RAMScaledWalk.lean#L21) · [`walk`](../BSV2/RAMScaledWalk.lean#L37) |
| [RAMSelect](../BSV2/RAMSelect.lean) | [`chosen_le`](../BSV2/RAMSelect.lean#L14) · [`chosen_spec`](../BSV2/RAMSelect.lean#L19) · [`select_step`](../BSV2/RAMSelect.lean#L46) · [`select_ok`](../BSV2/RAMSelect.lean#L72) · [`select_smooth`](../BSV2/RAMSelect.lean#L85) · [`search_time`](../BSV2/RAMSelect.lean#L92) |
| [RAMStage](../BSV2/RAMStage.lean) | [`Trace.Good.expand`](../BSV2/RAMStage.lean#L9) · [`fixed_den`](../BSV2/RAMStage.lean#L17) · [`quarter_den`](../BSV2/RAMStage.lean#L23) · [`poly_absorb`](../BSV2/RAMStage.lean#L25) · [`adaptive_den`](../BSV2/RAMStage.lean#L35) |
| [RAMStream](../BSV2/RAMStream.lean) | [`stream_ok`](../BSV2/RAMStream.lean#L14) · [`gather_ok`](../BSV2/RAMStream.lean#L38) |
| [RAMTape](../BSV2/RAMTape.lean) | [`Keeps.refl`](../BSV2/RAMTape.lean#L13) · [`Keeps.write_next`](../BSV2/RAMTape.lean#L15) · [`field_ok`](../BSV2/RAMTape.lean#L66) · [`operand_ok`](../BSV2/RAMTape.lean#L84) · [`step_ok`](../BSV2/RAMTape.lean#L95) |
| [RAMTrial](../BSV2/RAMTrial.lean) | [`flag_zero`](../BSV2/RAMTrial.lean#L13) · [`flag_one`](../BSV2/RAMTrial.lean#L17) · [`flag_le`](../BSV2/RAMTrial.lean#L21) · [`op_add`](../BSV2/RAMTrial.lean#L23) · [`op_mul`](../BSV2/RAMTrial.lean#L26) · [`op_sub`](../BSV2/RAMTrial.lean#L29) · [`op_mod`](../BSV2/RAMTrial.lean#L33) · [`op_min`](../BSV2/RAMTrial.lean#L38) · [`passed_zero`](../BSV2/RAMTrial.lean#L52) · [`passed_step`](../BSV2/RAMTrial.lean#L54) · [`passed_prime`](../BSV2/RAMTrial.lean#L59) · [`trial_step`](../BSV2/RAMTrial.lean#L67) · [`trial_ok`](../BSV2/RAMTrial.lean#L81) |
| [RAMTrim](../BSV2/RAMTrim.lean) | [`trim_program`](../BSV2/RAMTrim.lean#L15) · [`trim_read`](../BSV2/RAMTrim.lean#L41) · [`trim_merge`](../BSV2/RAMTrim.lean#L47) |
| [RAMWork](../BSV2/RAMWork.lean) | [`uniform`](../BSV2/RAMWork.lean#L18) · [`post`](../BSV2/RAMWork.lean#L28) · [`cost`](../BSV2/RAMWork.lean#L34) · [`mono`](../BSV2/RAMWork.lean#L41) · [`store`](../BSV2/RAMWork.lean#L44) · [`save`](../BSV2/RAMWork.lean#L53) |
| [RAMWorkBranch](../BSV2/RAMWorkBranch.lean) | [`skip`](../BSV2/RAMWorkBranch.lean#L13) · [`branch`](../BSV2/RAMWorkBranch.lean#L18) |
| [RAMWorkCall](../BSV2/RAMWorkCall.lean) | [`Args.expand`](../BSV2/RAMWorkCall.lean#L11) · [`Ports.nil`](../BSV2/RAMWorkCall.lean#L23) · [`Ports.cons`](../BSV2/RAMWorkCall.lean#L26) · [`Work.call`](../BSV2/RAMWorkCall.lean#L33) |
| [RAMWorkCollect](../BSV2/RAMWorkCollect.lean) | [`Work.collect`](../BSV2/RAMWorkCollect.lean#L11) |
| [RAMWorkDirections](../BSV2/RAMWorkDirections.lean) | [`Work.directions`](../BSV2/RAMWorkDirections.lean#L15) |
| [RAMWorkFill](../BSV2/RAMWorkFill.lean) | [`Work.fill`](../BSV2/RAMWorkFill.lean#L11) · [`Work.array`](../BSV2/RAMWorkFill.lean#L35) |
| [RAMWorkGuard](../BSV2/RAMWorkGuard.lean) | [`Work.guard`](../BSV2/RAMWorkGuard.lean#L9) |
| [RAMWorkInverse](../BSV2/RAMWorkInverse.lean) | [`Work.inverse`](../BSV2/RAMWorkInverse.lean#L12) |
| [RAMWorkLoop](../BSV2/RAMWorkLoop.lean) | [`sum_bound`](../BSV2/RAMWorkLoop.lean#L26) · [`walk`](../BSV2/RAMWorkLoop.lean#L35) · [`loop`](../BSV2/RAMWorkLoop.lean#L57) · [`scan`](../BSV2/RAMWorkLoop.lean#L62) |
| [RAMWorkMark](../BSV2/RAMWorkMark.lean) | [`Work.mark`](../BSV2/RAMWorkMark.lean#L9) |
| [RAMWorkScatter](../BSV2/RAMWorkScatter.lean) | [`Work.scatter`](../BSV2/RAMWorkScatter.lean#L10) |
| [RAMWorkSeq](../BSV2/RAMWorkSeq.lean) | [`seq`](../BSV2/RAMWorkSeq.lean#L17) · [`chain`](../BSV2/RAMWorkSeq.lean#L36) · [`bind`](../BSV2/RAMWorkSeq.lean#L42) |
| [RecoverInputs](../BSV2/RecoverInputs.lean) | [`Packets.Scale.tables`](../BSV2/RecoverInputs.lean#L9) · [`readSource_ok`](../BSV2/RecoverInputs.lean#L30) · [`unpack_ok`](../BSV2/RecoverInputs.lean#L52) |
| [RecoverVector](../BSV2/RecoverVector.lean) | [`Prefix.Input.left`](../BSV2/RecoverVector.lean#L10) · [`Prefix.Input.right`](../BSV2/RecoverVector.lean#L15) · [`Prefix.Input.congr`](../BSV2/RecoverVector.lean#L20) · [`Holds.left`](../BSV2/RecoverVector.lean#L24) · [`Inputs.left`](../BSV2/RecoverVector.lean#L32) · [`fill_ok`](../BSV2/RecoverVector.lean#L45) · [`keep_current`](../BSV2/RecoverVector.lean#L70) |
| [RecoverWings](../BSV2/RecoverWings.lean) | [`Prefix.Table.right`](../BSV2/RecoverWings.lean#L10) · [`Whole.keep`](../BSV2/RecoverWings.lean#L21) · [`Space.wing_ok`](../BSV2/RecoverWings.lean#L34) · [`Space.wings_ok`](../BSV2/RecoverWings.lean#L53) |

## `BSV2.RAM.Cube`

| 源码 | 声明 |
|---|---|
| [RAMCube](../BSV2/RAMCube.lean) | [`coords_bijective`](../BSV2/RAMCube.lean#L13) · [`allowed_zero`](../BSV2/RAMCube.lean#L31) · [`allowed_all`](../BSV2/RAMCube.lean#L38) · [`allowed_here`](../BSV2/RAMCube.lean#L44) · [`matches_bit`](../BSV2/RAMCube.lean#L47) · [`changes`](../BSV2/RAMCube.lean#L55) · [`start`](../BSV2/RAMCube.lean#L68) · [`finish`](../BSV2/RAMCube.lean#L70) · [`same`](../BSV2/RAMCube.lean#L78) · [`change`](../BSV2/RAMCube.lean#L93) |
| [RAMCubeCode](../BSV2/RAMCubeCode.lean) | [`Room.n`](../BSV2/RAMCubeCode.lean#L15) · [`Room.height`](../BSV2/RAMCubeCode.lean#L16) · [`mate_high`](../BSV2/RAMCubeCode.lean#L39) · [`upper_fixed`](../BSV2/RAMCubeCode.lean#L42) · [`untouched`](../BSV2/RAMCubeCode.lean#L45) · [`partner_lt`](../BSV2/RAMCubeCode.lean#L50) · [`active_ok`](../BSV2/RAMCubeCode.lean#L56) · [`partner_ok`](../BSV2/RAMCubeCode.lean#L63) · [`move_ok`](../BSV2/RAMCubeCode.lean#L72) |
| [RAMCubeRun](../BSV2/RAMCubeRun.lean) | [`skip_ok`](../BSV2/RAMCubeRun.lean#L9) · [`active_one`](../BSV2/RAMCubeRun.lean#L12) · [`preserve`](../BSV2/RAMCubeRun.lean#L15) · [`update_ok`](../BSV2/RAMCubeRun.lean#L25) · [`pass_ok`](../BSV2/RAMCubeRun.lean#L58) · [`transform_ok`](../BSV2/RAMCubeRun.lean#L73) · [`classical_shear`](../BSV2/RAMCubeRun.lean#L87) |

## `BSV2.RAM.DFT`

| 源码 | 声明 |
|---|---|
| [RAMButterfly](../BSV2/RAMButterfly.lean) | [`Cell.registers`](../BSV2/RAMButterfly.lean#L32) · [`leftIndex_ok`](../BSV2/RAMButterfly.lean#L40) · [`exponent_ok`](../BSV2/RAMButterfly.lean#L54) · [`butterflyWord_ok`](../BSV2/RAMButterfly.lean#L68) |
| [RAMDFT](../BSV2/RAMDFT.lean) | [`fft_ok`](../BSV2/RAMDFT.lean#L13) · [`fft_rows`](../BSV2/RAMDFT.lean#L53) |
| [RAMDFTForward](../BSV2/RAMDFTForward.lean) | [`padding_ok`](../BSV2/RAMDFTForward.lean#L13) · [`forward_ok`](../BSV2/RAMDFTForward.lean#L32) |
| [RAMDFTInverse](../BSV2/RAMDFTInverse.lean) | [`Inverse.bounds`](../BSV2/RAMDFTInverse.lean#L15) · [`reverse_ok`](../BSV2/RAMDFTInverse.lean#L37) · [`inverseWord_ok`](../BSV2/RAMDFTInverse.lean#L54) |
| [RAMDFTPass](../BSV2/RAMDFTPass.lean) | [`pass_ok`](../BSV2/RAMDFTPass.lean#L10) · [`operands_ok`](../BSV2/RAMDFTPass.lean#L29) |
| [RAMDFTResult](../BSV2/RAMDFTResult.lean) | [`finish_ok`](../BSV2/RAMDFTResult.lean#L11) · [`finalArgs_ok`](../BSV2/RAMDFTResult.lean#L27) · [`inverse_ok`](../BSV2/RAMDFTResult.lean#L44) |

## `BSV2.RAM.Flat`

| 源码 | 声明 |
|---|---|
| [FlatBasic](../BSV2/FlatBasic.lean) | [`Env.push`](../BSV2/FlatBasic.lean#L17) |
| [LunaEdgesFlatCompile](../BSV2/LunaEdgesFlatCompile.lean) | [`relocate_sim_from`](../BSV2/LunaEdgesFlatCompile.lean#L11) · [`relocate_sim_with`](../BSV2/LunaEdgesFlatCompile.lean#L129) |
| [LunaEdgesFlatLoop](../BSV2/LunaEdgesFlatLoop.lean) | [`loop_sim`](../BSV2/LunaEdgesFlatLoop.lean#L9) |
| [LunaEdgesFlatRun](../BSV2/LunaEdgesFlatRun.lean) | [`relocate_sim`](../BSV2/LunaEdgesFlatRun.lean#L8) · [`relocate_ok`](../BSV2/LunaEdgesFlatRun.lean#L15) |
| [LunaMovesFlatQuery](../BSV2/LunaMovesFlatQuery.lean) | [`query_env`](../BSV2/LunaMovesFlatQuery.lean#L16) · [`query_ok`](../BSV2/LunaMovesFlatQuery.lean#L26) |
| [LunaMovesFlatTranslate](../BSV2/LunaMovesFlatTranslate.lean) | [`translate_eval`](../BSV2/LunaMovesFlatTranslate.lean#L9) · [`translate_ok`](../BSV2/LunaMovesFlatTranslate.lean#L142) |
| [LunaMovesFlatWideQuery](../BSV2/LunaMovesFlatWideQuery.lean) | [`query_wide_env`](../BSV2/LunaMovesFlatWideQuery.lean#L7) · [`query_wide_ok`](../BSV2/LunaMovesFlatWideQuery.lean#L17) |
| [LunaReachFlatStore](../BSV2/LunaReachFlatStore.lean) | [`store_sim_with`](../BSV2/LunaReachFlatStore.lean#L8) · [`store_sim`](../BSV2/LunaReachFlatStore.lean#L46) |

## `BSV2.RAM.Hankel`

| 源码 | 声明 |
|---|---|
| [RAMHankelCall](../BSV2/RAMHankelCall.lean) | [`ceiling_wide`](../BSV2/RAMHankelCall.lean#L15) · [`call`](../BSV2/RAMHankelCall.lean#L21) |
| [RAMHankelCombine](../BSV2/RAMHankelCombine.lean) | [`read_above`](../BSV2/RAMHankelCombine.lean#L15) · [`combine`](../BSV2/RAMHankelCombine.lean#L21) |
| [RAMHankelFormula](../BSV2/RAMHankelFormula.lean) | [`entry`](../BSV2/RAMHankelFormula.lean#L12) · [`formula`](../BSV2/RAMHankelFormula.lean#L28) |
| [RAMHankelPlan](../BSV2/RAMHankelPlan.lean) | — |
| [RAMHankelPrepare](../BSV2/RAMHankelPrepare.lean) | [`first`](../BSV2/RAMHankelPrepare.lean#L14) · [`second`](../BSV2/RAMHankelPrepare.lean#L43) |
| [RAMHankelProducts](../BSV2/RAMHankelProducts.lean) | [`Ready.base`](../BSV2/RAMHankelProducts.lean#L15) · [`products`](../BSV2/RAMHankelProducts.lean#L19) |
| [RAMHankelReady](../BSV2/RAMHankelReady.lean) | — |
| [RAMHankelRun](../BSV2/RAMHankelRun.lean) | [`run`](../BSV2/RAMHankelRun.lean#L15) |
| [RAMHankelScope](../BSV2/RAMHankelScope.lean) | [`Lookup.scope`](../BSV2/RAMHankelScope.lean#L12) · [`Ready.scope`](../BSV2/RAMHankelScope.lean#L18) · [`Ready.width`](../BSV2/RAMHankelScope.lean#L25) · [`Ready.size`](../BSV2/RAMHankelScope.lean#L28) · [`read_below`](../BSV2/RAMHankelScope.lean#L31) |
| [RAMHankelStage](../BSV2/RAMHankelStage.lean) | [`Ready.chunk`](../BSV2/RAMHankelStage.lean#L25) · [`prepare`](../BSV2/RAMHankelStage.lean#L29) |
| [RAMHankelSum](../BSV2/RAMHankelSum.lean) | [`reduce`](../BSV2/RAMHankelSum.lean#L13) |
| [RAMHankelWindow](../BSV2/RAMHankelWindow.lean) | [`clip`](../BSV2/RAMHankelWindow.lean#L9) · [`window`](../BSV2/RAMHankelWindow.lean#L18) |
| [RAMHankelWrite](../BSV2/RAMHankelWrite.lean) | [`write`](../BSV2/RAMHankelWrite.lean#L12) · [`read`](../BSV2/RAMHankelWrite.lean#L24) |
| [RAMVanderBank](../BSV2/RAMVanderBank.lean) | [`fast_read`](../BSV2/RAMVanderBank.lean#L23) |
| [RAMVanderBound](../BSV2/RAMVanderBound.lean) | [`estimate`](../BSV2/RAMVanderBound.lean#L12) |
| [RAMVanderCommon](../BSV2/RAMVanderCommon.lean) | [`both_fees`](../BSV2/RAMVanderCommon.lean#L9) |
| [RAMVanderEntries](../BSV2/RAMVanderEntries.lean) | [`forward_eq`](../BSV2/RAMVanderEntries.lean#L9) · [`backward_eq`](../BSV2/RAMVanderEntries.lean#L24) |
| [RAMVanderPlan](../BSV2/RAMVanderPlan.lean) | [`sum_digit`](../BSV2/RAMVanderPlan.lean#L48) |
| [RAMVanderReady](../BSV2/RAMVanderReady.lean) | [`prepare_forward`](../BSV2/RAMVanderReady.lean#L13) · [`prepare_backward`](../BSV2/RAMVanderReady.lean#L35) |

## `BSV2.RAM.Lowering`

| 源码 | 声明 |
|---|---|
| [LunaSelectLowerTrace](../BSV2/LunaSelectLowerTrace.lean) | [`pay`](../BSV2/LunaSelectLowerTrace.lean#L15) · [`bind`](../BSV2/LunaSelectLowerTrace.lean#L19) · [`loop`](../BSV2/LunaSelectLowerTrace.lean#L27) |

## `BSV2.RAM.Planes`

| 源码 | 声明 |
|---|---|
| [LunaSectionLambdaBits](../BSV2/LunaSectionLambdaBits.lean) | [`bitCoeff_rep`](../BSV2/LunaSectionLambdaBits.lean#L10) |
| [RAMBroadcast](../BSV2/RAMBroadcast.lean) | [`uniform_rep`](../BSV2/RAMBroadcast.lean#L12) · [`broadcast_ok`](../BSV2/RAMBroadcast.lean#L24) · [`plane_at`](../BSV2/RAMBroadcast.lean#L38) · [`lanes_height`](../BSV2/RAMBroadcast.lean#L42) · [`plane_space`](../BSV2/RAMBroadcast.lean#L49) |
| [RAMOneLane](../BSV2/RAMOneLane.lean) | [`hot_lt`](../BSV2/RAMOneLane.lean#L10) · [`hot_bit`](../BSV2/RAMOneLane.lean#L15) · [`Rep.replace`](../BSV2/RAMOneLane.lean#L32) |
| [RAMPlanes](../BSV2/RAMPlanes.lean) | [`place_lt`](../BSV2/RAMPlanes.lean#L13) · [`place_bit`](../BSV2/RAMPlanes.lean#L20) · [`plane_bit`](../BSV2/RAMPlanes.lean#L36) · [`Rep.determines`](../BSV2/RAMPlanes.lean#L45) · [`mem_letters`](../BSV2/RAMPlanes.lean#L61) · [`mem_pairs`](../BSV2/RAMPlanes.lean#L64) · [`combine_lt`](../BSV2/RAMPlanes.lean#L69) · [`combine_bit`](../BSV2/RAMPlanes.lean#L75) · [`combine_rep`](../BSV2/RAMPlanes.lean#L96) |
| [RAMQuickPacked](../BSV2/RAMQuickPacked.lean) | [`Rep.unique`](../BSV2/RAMQuickPacked.lean#L10) · [`Rep.canonical`](../BSV2/RAMQuickPacked.lean#L27) · [`read`](../BSV2/RAMQuickPacked.lean#L41) · [`blank`](../BSV2/RAMQuickPacked.lean#L45) · [`congr`](../BSV2/RAMQuickPacked.lean#L50) · [`scope`](../BSV2/RAMQuickPacked.lean#L54) · [`emit`](../BSV2/RAMQuickPacked.lean#L58) · [`casesOn`](../BSV2/RAMQuickPacked.lean#L62) |

## `BSV2.RAM.Preparation`

| 源码 | 声明 |
|---|---|
| [RAMAddresses](../BSV2/RAMAddresses.lean) | [`bottom_eq`](../BSV2/RAMAddresses.lean#L17) · [`limit_eq`](../BSV2/RAMAddresses.lean#L21) · [`finish_room`](../BSV2/RAMAddresses.lean#L25) · [`span_ok`](../BSV2/RAMAddresses.lean#L46) · [`open_ok`](../BSV2/RAMAddresses.lean#L55) |
| [RAMBootstrap](../BSV2/RAMBootstrap.lean) | [`budget_ok`](../BSV2/RAMBootstrap.lean#L19) · [`executes`](../BSV2/RAMBootstrap.lean#L37) · [`classical_prefix`](../BSV2/RAMBootstrap.lean#L50) · [`adaptive_prefix`](../BSV2/RAMBootstrap.lean#L52) |
| [RAMCalls](../BSV2/RAMCalls.lean) | [`invoke_ok`](../BSV2/RAMCalls.lean#L17) · [`lower_ok`](../BSV2/RAMCalls.lean#L45) · [`upper_ok`](../BSV2/RAMCalls.lean#L55) |
| [RAMPrefixRates](../BSV2/RAMPrefixRates.lean) | [`actual`](../BSV2/RAMPrefixRates.lean#L20) · [`time_budgeted`](../BSV2/RAMPrefixRates.lean#L28) · [`classical_data`](../BSV2/RAMPrefixRates.lean#L39) · [`adaptive_data`](../BSV2/RAMPrefixRates.lean#L46) |
| [RAMPrepared](../BSV2/RAMPrepared.lean) | [`complete_left`](../BSV2/RAMPrepared.lean#L13) · [`built_left`](../BSV2/RAMPrepared.lean#L26) · [`ready_left`](../BSV2/RAMPrepared.lean#L35) · [`segment_pair`](../BSV2/RAMPrepared.lean#L43) · [`arrays_ok`](../BSV2/RAMPrepared.lean#L56) |

## `BSV2.RAM.Rational`

| 源码 | 声明 |
|---|---|
| [LunaMovesRationalBound](../BSV2/LunaMovesRationalBound.lean) | [`balanced_bound`](../BSV2/LunaMovesRationalBound.lean#L10) · [`finite_balanced_bound`](../BSV2/LunaMovesRationalBound.lean#L41) |
| [LunaMovesRationalProgram](../BSV2/LunaMovesRationalProgram.lean) | [`program_ok`](../BSV2/LunaMovesRationalProgram.lean#L16) · [`tables_ok`](../BSV2/LunaMovesRationalProgram.lean#L67) |
| [LunaMovesRationalSelect](../BSV2/LunaMovesRationalSelect.lean) | [`group_ok`](../BSV2/LunaMovesRationalSelect.lean#L16) · [`select_ok`](../BSV2/LunaMovesRationalSelect.lean#L29) |

## `BSV2.RAM.RowMem`

| 源码 | 声明 |
|---|---|
| [RAMRadixFour](../BSV2/RAMRadixFour.lean) | [`parts_number`](../BSV2/RAMRadixFour.lean#L16) · [`number_parts`](../BSV2/RAMRadixFour.lean#L19) · [`parts4`](../BSV2/RAMRadixFour.lean#L28) · [`combine4`](../BSV2/RAMRadixFour.lean#L39) |
| [RAMRowCost](../BSV2/RAMRowCost.lean) | [`count_bound`](../BSV2/RAMRowCost.lean#L13) · [`fields`](../BSV2/RAMRowCost.lean#L31) · [`row_limit`](../BSV2/RAMRowCost.lean#L42) · [`row_fits`](../BSV2/RAMRowCost.lean#L47) |
| [RAMRowFeed](../BSV2/RAMRowFeed.lean) | [`Shape.readLabel`](../BSV2/RAMRowFeed.lean#L14) · [`readInput`](../BSV2/RAMRowFeed.lean#L26) · [`feed`](../BSV2/RAMRowFeed.lean#L36) |
| [RAMRowFetch](../BSV2/RAMRowFetch.lean) | [`Stored.left`](../BSV2/RAMRowFetch.lean#L15) · [`Stored.right`](../BSV2/RAMRowFetch.lean#L21) · [`fetch`](../BSV2/RAMRowFetch.lean#L31) |
| [RAMRowIndex](../BSV2/RAMRowIndex.lean) | [`digit_inj`](../BSV2/RAMRowIndex.lean#L23) · [`injective`](../BSV2/RAMRowIndex.lean#L36) · [`send_eq`](../BSV2/RAMRowIndex.lean#L49) · [`row_store`](../BSV2/RAMRowIndex.lean#L54) |
| [RAMRowPorts](../BSV2/RAMRowPorts.lean) | [`addr`](../BSV2/RAMRowPorts.lean#L21) · [`lane_ok`](../BSV2/RAMRowPorts.lean#L28) · [`call_at`](../BSV2/RAMRowPorts.lean#L40) · [`call_ok`](../BSV2/RAMRowPorts.lean#L66) |
| [RAMRowShape](../BSV2/RAMRowShape.lean) | [`scope`](../BSV2/RAMRowShape.lean#L23) · [`lines`](../BSV2/RAMRowShape.lean#L28) · [`groups`](../BSV2/RAMRowShape.lean#L32) · [`size`](../BSV2/RAMRowShape.lean#L36) · [`number`](../BSV2/RAMRowShape.lean#L39) |
| [RAMWorkMatrix](../BSV2/RAMWorkMatrix.lean) | [`digit_split`](../BSV2/RAMWorkMatrix.lean#L8) · [`digit_join`](../BSV2/RAMWorkMatrix.lean#L16) · [`splitDigit`](../BSV2/RAMWorkMatrix.lean#L24) · [`Work.matrix`](../BSV2/RAMWorkMatrix.lean#L35) |

## `BSV2.RAM.Scatter`

| 源码 | 声明 |
|---|---|
| [RAMScatter](../BSV2/RAMScatter.lean) | [`zero`](../BSV2/RAMScatter.lean#L15) · [`done`](../BSV2/RAMScatter.lean#L19) · [`successor`](../BSV2/RAMScatter.lean#L22) · [`same`](../BSV2/RAMScatter.lean#L39) · [`other`](../BSV2/RAMScatter.lean#L49) · [`update`](../BSV2/RAMScatter.lean#L62) |
| [RAMScatterRun](../BSV2/RAMScatterRun.lean) | [`clear`](../BSV2/RAMScatterRun.lean#L22) · [`run`](../BSV2/RAMScatterRun.lean#L31) |

## `BSV2.RAM.Short`

| 源码 | 声明 |
|---|---|
| [RAMExactRows](../BSV2/RAMExactRows.lean) | [`reduce_raw`](../BSV2/RAMExactRows.lean#L11) · [`natural`](../BSV2/RAMExactRows.lean#L16) · [`exact_rows`](../BSV2/RAMExactRows.lean#L32) |
| [RAMShort](../BSV2/RAMShort.lean) | [`step_ok`](../BSV2/RAMShort.lean#L18) · [`program_ok`](../BSV2/RAMShort.lean#L67) |
| [RAMShortArgs](../BSV2/RAMShortArgs.lean) | [`dimensions_ok`](../BSV2/RAMShortArgs.lean#L21) · [`layout_ok`](../BSV2/RAMShortArgs.lean#L37) |
| [RAMShortBase](../BSV2/RAMShortBase.lean) | [`base_ok`](../BSV2/RAMShortBase.lean#L19) |
| [RAMShortCalls](../BSV2/RAMShortCalls.lean) | [`forwardArgs_ok`](../BSV2/RAMShortCalls.lean#L14) · [`inverseArgs_ok`](../BSV2/RAMShortCalls.lean#L23) · [`childArgs_ok`](../BSV2/RAMShortCalls.lean#L35) |
| [RAMShortJob](../BSV2/RAMShortJob.lean) | [`order`](../BSV2/RAMShortJob.lean#L51) · [`block`](../BSV2/RAMShortJob.lean#L52) · [`groups`](../BSV2/RAMShortJob.lean#L53) · [`split`](../BSV2/RAMShortJob.lean#L54) · [`doubled`](../BSV2/RAMShortJob.lean#L57) · [`buffer`](../BSV2/RAMShortJob.lean#L60) · [`positive`](../BSV2/RAMShortJob.lean#L81) · [`entries`](../BSV2/RAMShortJob.lean#L83) · [`divides`](../BSV2/RAMShortJob.lean#L95) · [`outer`](../BSV2/RAMShortJob.lean#L99) |
| [RAMShortRows](../BSV2/RAMShortRows.lean) | [`slice_read`](../BSV2/RAMShortRows.lean#L9) · [`append_row`](../BSV2/RAMShortRows.lean#L15) · [`children_ok`](../BSV2/RAMShortRows.lean#L30) |
| [RAMShortSpace](../BSV2/RAMShortSpace.lean) | [`Job.pitches`](../BSV2/RAMShortSpace.lean#L9) · [`Job.slab_le`](../BSV2/RAMShortSpace.lean#L15) · [`Job.row_le`](../BSV2/RAMShortSpace.lean#L21) · [`small`](../BSV2/RAMShortSpace.lean#L28) · [`suffix`](../BSV2/RAMShortSpace.lean#L32) · [`reaches`](../BSV2/RAMShortSpace.lean#L42) · [`child`](../BSV2/RAMShortSpace.lean#L45) |
| [RAMShortTime](../BSV2/RAMShortTime.lean) | [`stepTime_eq`](../BSV2/RAMShortTime.lean#L13) · [`stepTime_le`](../BSV2/RAMShortTime.lean#L25) |

## `BSV2.RAM.Switch`

| 源码 | 声明 |
|---|---|
| [RAMSwitch](../BSV2/RAMSwitch.lean) | [`Striped.left`](../BSV2/RAMSwitch.lean#L28) · [`Striped.right`](../BSV2/RAMSwitch.lean#L34) |
| [RAMSwitchFrame](../BSV2/RAMSwitchFrame.lean) | [`scope`](../BSV2/RAMSwitchFrame.lean#L18) · [`span`](../BSV2/RAMSwitchFrame.lean#L22) · [`boxes`](../BSV2/RAMSwitchFrame.lean#L25) · [`length`](../BSV2/RAMSwitchFrame.lean#L28) · [`bandCount`](../BSV2/RAMSwitchFrame.lean#L31) · [`areaSize`](../BSV2/RAMSwitchFrame.lean#L34) · [`position`](../BSV2/RAMSwitchFrame.lean#L37) · [`source`](../BSV2/RAMSwitchFrame.lean#L45) |
| [RAMSwitchLoad](../BSV2/RAMSwitchLoad.lean) | [`readRow`](../BSV2/RAMSwitchLoad.lean#L15) · [`readBand`](../BSV2/RAMSwitchLoad.lean#L36) |
| [RAMSwitchMeaning](../BSV2/RAMSwitchMeaning.lean) | [`row_real`](../BSV2/RAMSwitchMeaning.lean#L9) · [`row_fill`](../BSV2/RAMSwitchMeaning.lean#L13) · [`band_real`](../BSV2/RAMSwitchMeaning.lean#L16) · [`band_fill`](../BSV2/RAMSwitchMeaning.lean#L20) · [`forward_value`](../BSV2/RAMSwitchMeaning.lean#L23) · [`backward_value`](../BSV2/RAMSwitchMeaning.lean#L39) · [`forward_rep`](../BSV2/RAMSwitchMeaning.lean#L57) · [`backward_rep`](../BSV2/RAMSwitchMeaning.lean#L66) |
| [RAMSwitchRun](../BSV2/RAMSwitchRun.lean) | [`Writes.keeps`](../BSV2/RAMSwitchRun.lean#L14) · [`forward`](../BSV2/RAMSwitchRun.lean#L27) · [`backward`](../BSV2/RAMSwitchRun.lean#L40) |
| [RAMSwitchSize](../BSV2/RAMSwitchSize.lean) | [`area_eq`](../BSV2/RAMSwitchSize.lean#L12) · [`rows_le`](../BSV2/RAMSwitchSize.lean#L17) · [`bands_le`](../BSV2/RAMSwitchSize.lean#L26) · [`volume`](../BSV2/RAMSwitchSize.lean#L34) · [`tile_bound`](../BSV2/RAMSwitchSize.lean#L46) |
| [RAMSwitchTake](../BSV2/RAMSwitchTake.lean) | [`takeBand`](../BSV2/RAMSwitchTake.lean#L14) · [`takeRow`](../BSV2/RAMSwitchTake.lean#L29) |
| [RAMSwitchTime](../BSV2/RAMSwitchTime.lean) | [`turn_bound`](../BSV2/RAMSwitchTime.lean#L11) · [`both`](../BSV2/RAMSwitchTime.lean#L23) |
| [RAMSwitchTurn](../BSV2/RAMSwitchTurn.lean) | [`rowsToTiles`](../BSV2/RAMSwitchTurn.lean#L17) · [`bandsToTiles`](../BSV2/RAMSwitchTurn.lean#L27) |
| [RAMSwitchWrite](../BSV2/RAMSwitchWrite.lean) | [`writeBands`](../BSV2/RAMSwitchWrite.lean#L15) · [`writeRows`](../BSV2/RAMSwitchWrite.lean#L37) |

## `BSV2.RAM.Tape`

| 源码 | 声明 |
|---|---|
| [RAMDAG](../BSV2/RAMDAG.lean) | [`seed_ok`](../BSV2/RAMDAG.lean#L17) · [`run_dag_ok`](../BSV2/RAMDAG.lean#L38) |
| [RAMLower](../BSV2/RAMLower.lean) | [`offset_lt`](../BSV2/RAMLower.lean#L17) · [`memory_gate`](../BSV2/RAMLower.lean#L34) · [`memory_wire`](../BSV2/RAMLower.lean#L38) · [`lower_valid`](../BSV2/RAMLower.lean#L48) · [`seed_prefix`](../BSV2/RAMLower.lean#L62) |
| [RAMNet](../BSV2/RAMNet.lean) | [`first_before`](../BSV2/RAMNet.lean#L19) · [`read_initial`](../BSV2/RAMNet.lean#L22) · [`first_good`](../BSV2/RAMNet.lean#L25) · [`flatten_size`](../BSV2/RAMNet.lean#L39) · [`flatten_correct`](../BSV2/RAMNet.lean#L47) · [`run_net_ok`](../BSV2/RAMNet.lean#L54) |
| [RAMOutputs](../BSV2/RAMOutputs.lean) | [`outputs_ok`](../BSV2/RAMOutputs.lean#L24) · [`execute_ok`](../BSV2/RAMOutputs.lean#L47) |
| [RAMReplay](../BSV2/RAMReplay.lean) | [`Recorded.stable`](../BSV2/RAMReplay.lean#L10) · [`Prefix.append`](../BSV2/RAMReplay.lean#L15) · [`replay`](../BSV2/RAMReplay.lean#L24) · [`replay_read`](../BSV2/RAMReplay.lean#L46) |
| [RAMShear](../BSV2/RAMShear.lean) | [`batch_ok`](../BSV2/RAMShear.lean#L21) · [`duration_estimate`](../BSV2/RAMShear.lean#L27) · [`shear_replay`](../BSV2/RAMShear.lean#L38) |

## `BSV2.RAM.Tile`

| 源码 | 声明 |
|---|---|
| [RAMFlip](../BSV2/RAMFlip.lean) | [`xor_low`](../BSV2/RAMFlip.lean#L8) · [`pair_val`](../BSV2/RAMFlip.lean#L36) · [`low`](../BSV2/RAMFlip.lean#L39) · [`twice`](../BSV2/RAMFlip.lean#L42) · [`high`](../BSV2/RAMFlip.lean#L48) · [`index_bit`](../BSV2/RAMFlip.lean#L54) |
| [RAMMaskCode](../BSV2/RAMMaskCode.lean) | [`bit_test`](../BSV2/RAMMaskCode.lean#L18) · [`test_ok`](../BSV2/RAMMaskCode.lean#L23) · [`step_ok`](../BSV2/RAMMaskCode.lean#L28) · [`make_ok`](../BSV2/RAMMaskCode.lean#L51) |
| [RAMMasks](../BSV2/RAMMasks.lean) | [`mask_lt`](../BSV2/RAMMasks.lean#L13) · [`mask_bit`](../BSV2/RAMMasks.lean#L23) · [`weave_lt`](../BSV2/RAMMasks.lean#L43) · [`shift_bit`](../BSV2/RAMMasks.lean#L47) · [`weave_rep`](../BSV2/RAMMasks.lean#L63) |
| [RAMTileArray](../BSV2/RAMTileArray.lean) | [`start_order`](../BSV2/RAMTileArray.lean#L19) · [`Mask.left`](../BSV2/RAMTileArray.lean#L23) · [`Mask.right`](../BSV2/RAMTileArray.lean#L29) · [`Mask.init`](../BSV2/RAMTileArray.lean#L38) · [`Partial.finish`](../BSV2/RAMTileArray.lean#L43) · [`Partial.current`](../BSV2/RAMTileArray.lean#L48) · [`Partial.next`](../BSV2/RAMTileArray.lean#L52) |
| [RAMTileFill](../BSV2/RAMTileFill.lean) | [`materialize`](../BSV2/RAMTileFill.lean#L23) · [`turn`](../BSV2/RAMTileFill.lean#L40) |
| [RAMTileLoop](../BSV2/RAMTileLoop.lean) | [`cell`](../BSV2/RAMTileLoop.lean#L13) · [`batch`](../BSV2/RAMTileLoop.lean#L16) |
| [RAMTilePass](../BSV2/RAMTilePass.lean) | [`stored_of_fill`](../BSV2/RAMTilePass.lean#L18) · [`stored_left`](../BSV2/RAMTilePass.lean#L21) · [`stored_right`](../BSV2/RAMTilePass.lean#L27) · [`fill_ok`](../BSV2/RAMTilePass.lean#L36) · [`copy_ok`](../BSV2/RAMTilePass.lean#L48) · [`pass_ok`](../BSV2/RAMTilePass.lean#L67) · [`transpose_ok`](../BSV2/RAMTilePass.lean#L83) |
| [RAMWeave](../BSV2/RAMWeave.lean) | [`Room.cube`](../BSV2/RAMWeave.lean#L14) · [`Room.shl`](../BSV2/RAMWeave.lean#L19) · [`reads_ok`](../BSV2/RAMWeave.lean#L47) · [`combine_ok`](../BSV2/RAMWeave.lean#L63) · [`butterfly_ok`](../BSV2/RAMWeave.lean#L80) |
| [RAMWorkTile](../BSV2/RAMWorkTile.lean) | [`peak_room`](../BSV2/RAMWorkTile.lean#L15) · [`perform`](../BSV2/RAMWorkTile.lean#L21) |

## `BSV2.RAM.Work`

| 源码 | 声明 |
|---|---|
| [LunaSectionWalkDown](../BSV2/LunaSectionWalkDown.lean) | [`walkDown`](../BSV2/LunaSectionWalkDown.lean#L17) · [`loopDown`](../BSV2/LunaSectionWalkDown.lean#L52) · [`scanDown`](../BSV2/LunaSectionWalkDown.lean#L57) |
