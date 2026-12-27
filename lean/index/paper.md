# 论文结论与顺序输入输出

[全部主题](README.md) · [论文结论对照](../PROOF_MAP.md)

36 个模块，109 条署名定理及引理。单击文件名可看完整源码，单击名称可定位到声明。

## `BSV2.Paper`

| 源码 | 声明 |
|---|---|
| [PaperAdaptive](../BSV2/PaperAdaptive.lean) | [`selector`](../BSV2/PaperAdaptive.lean#L12) · [`uniform_algorithm`](../BSV2/PaperAdaptive.lean#L24) |
| [PaperArithmetic](../BSV2/PaperArithmetic.lean) | [`discovery`](../BSV2/PaperArithmetic.lean#L11) · [`discovery_machine`](../BSV2/PaperArithmetic.lean#L24) |
| [PaperAssemble](../BSV2/PaperAssemble.lean) | [`assemble`](../BSV2/PaperAssemble.lean#L11) |
| [PaperBounds](../BSV2/PaperBounds.lean) | [`time_eq`](../BSV2/PaperBounds.lean#L14) · [`quarter`](../BSV2/PaperBounds.lean#L17) · [`single`](../BSV2/PaperBounds.lean#L28) · [`main`](../BSV2/PaperBounds.lean#L45) |
| [PaperChoice](../BSV2/PaperChoice.lean) | [`choice`](../BSV2/PaperChoice.lean#L13) · [`adaptive_choice`](../BSV2/PaperChoice.lean#L32) |
| [PaperClassical](../BSV2/PaperClassical.lean) | [`classical_algorithm`](../BSV2/PaperClassical.lean#L9) |
| [PaperCompile](../BSV2/PaperCompile.lean) | [`compiled_time`](../BSV2/PaperCompile.lean#L9) · [`compiled_rate`](../BSV2/PaperCompile.lean#L25) |
| [PaperConstruction](../BSV2/PaperConstruction.lean) | [`extension_units`](../BSV2/PaperConstruction.lean#L14) · [`coefficient_units`](../BSV2/PaperConstruction.lean#L38) |
| [PaperDecay](../BSV2/PaperDecay.lean) | [`decay`](../BSV2/PaperDecay.lean#L20) |
| [PaperDiscoveryUnit](../BSV2/PaperDiscoveryUnit.lean) | [`search_subpower`](../BSV2/PaperDiscoveryUnit.lean#L16) · [`search_units`](../BSV2/PaperDiscoveryUnit.lean#L21) |
| [PaperEffective](../BSV2/PaperEffective.lean) | [`effective_iff`](../BSV2/PaperEffective.lean#L16) · [`effective_shear`](../BSV2/PaperEffective.lean#L26) · [`effective_transfer`](../BSV2/PaperEffective.lean#L29) |
| [PaperExecution](../BSV2/PaperExecution.lean) | [`quarter_rom`](../BSV2/PaperExecution.lean#L11) · [`single_rom`](../BSV2/PaperExecution.lean#L24) |
| [PaperModel](../BSV2/PaperModel.lean) | [`parameters`](../BSV2/PaperModel.lean#L13) · [`shapes`](../BSV2/PaperModel.lean#L22) · [`answers`](../BSV2/PaperModel.lean#L28) · [`attained`](../BSV2/PaperModel.lean#L40) |
| [PaperResolution](../BSV2/PaperResolution.lean) | [`variable_of_profile`](../BSV2/PaperResolution.lean#L19) · [`resolution`](../BSV2/PaperResolution.lean#L28) · [`rational`](../BSV2/PaperResolution.lean#L34) |
| [PaperROM](../BSV2/PaperROM.lean) | [`micro_room`](../BSV2/PaperROM.lean#L12) · [`stored_image`](../BSV2/PaperROM.lean#L23) · [`StoredImage.room`](../BSV2/PaperROM.lean#L33) · [`runtimeSet_eq`](../BSV2/PaperROM.lean#L43) · [`runtime_eq`](../BSV2/PaperROM.lean#L47) |
| [PaperShear](../BSV2/PaperShear.lean) | [`shear`](../BSV2/PaperShear.lean#L13) · [`listings`](../BSV2/PaperShear.lean#L28) · [`strict_exponents`](../BSV2/PaperShear.lean#L34) |
| [PaperStored](../BSV2/PaperStored.lean) | [`rom_iff`](../BSV2/PaperStored.lean#L20) · [`fixed_arrays`](../BSV2/PaperStored.lean#L25) |
| [PaperSupply](../BSV2/PaperSupply.lean) | [`setup_subpower`](../BSV2/PaperSupply.lean#L13) · [`parts`](../BSV2/PaperSupply.lean#L30) · [`common_supply`](../BSV2/PaperSupply.lean#L40) |
| [PaperTables](../BSV2/PaperTables.lean) | [`inputs_equivalent`](../BSV2/PaperTables.lean#L11) · [`tables_iff`](../BSV2/PaperTables.lean#L25) · [`output_words`](../BSV2/PaperTables.lean#L29) |
| [PaperTransfer](../BSV2/PaperTransfer.lean) | [`transfer`](../BSV2/PaperTransfer.lean#L21) · [`balance`](../BSV2/PaperTransfer.lean#L28) |
| [PaperWorkspace](../BSV2/PaperWorkspace.lean) | [`workspace`](../BSV2/PaperWorkspace.lean#L11) |

## `BSV2.RAM.Ascending`

| 源码 | 声明 |
|---|---|
| [AscendingBounds](../BSV2/AscendingBounds.lean) | [`quarter`](../BSV2/AscendingBounds.lean#L11) · [`single`](../BSV2/AscendingBounds.lean#L23) · [`main`](../BSV2/AscendingBounds.lean#L39) |
| [AscendingCompile](../BSV2/AscendingCompile.lean) | [`Within.compiled`](../BSV2/AscendingCompile.lean#L11) · [`Within.rate`](../BSV2/AscendingCompile.lean#L28) |
| [AscendingLower](../BSV2/AscendingLower.lean) | [`ComputesAll.lower`](../BSV2/AscendingLower.lean#L10) · [`compiled_rate`](../BSV2/AscendingLower.lean#L18) |
| [AscendingROM](../BSV2/AscendingROM.lean) | [`durations_eq`](../BSV2/AscendingROM.lean#L31) · [`runtime_eq`](../BSV2/AscendingROM.lean#L35) · [`rom_iff`](../BSV2/AscendingROM.lean#L40) · [`stored`](../BSV2/AscendingROM.lean#L45) |
| [AscendingRun](../BSV2/AscendingRun.lean) | [`Within.run`](../BSV2/AscendingRun.lean#L15) |
| [AscendingSource](../BSV2/AscendingSource.lean) | [`body`](../BSV2/AscendingSource.lean#L12) · [`overhead`](../BSV2/AscendingSource.lean#L25) |
| [AscendingTime](../BSV2/AscendingTime.lean) | [`AnswersAt.upper`](../BSV2/AscendingTime.lean#L32) · [`AnswersAt.tight`](../BSV2/AscendingTime.lean#L38) |
| [AscendingWrap](../BSV2/AscendingWrap.lean) | [`wrap_ok`](../BSV2/AscendingWrap.lean#L14) · [`assemble`](../BSV2/AscendingWrap.lean#L29) |
| [LunaReachAscending](../BSV2/LunaReachAscending.lean) | [`root_room`](../BSV2/LunaReachAscending.lean#L13) · [`sorted_word`](../BSV2/LunaReachAscending.lean#L17) · [`old_word`](../BSV2/LunaReachAscending.lean#L25) · [`unpack_ok`](../BSV2/LunaReachAscending.lean#L37) · [`pack_ok`](../BSV2/LunaReachAscending.lean#L56) |
| [LunaReachAscendingBase](../BSV2/LunaReachAscendingBase.lean) | [`addr_lt`](../BSV2/LunaReachAscendingBase.lean#L12) · [`addr_channel`](../BSV2/LunaReachAscendingBase.lean#L32) · [`addr_inj`](../BSV2/LunaReachAscendingBase.lean#L42) |
| [LunaReachAscendingCode](../BSV2/LunaReachAscendingCode.lean) | [`linear_room`](../BSV2/LunaReachAscendingCode.lean#L9) · [`count_ok`](../BSV2/LunaReachAscendingCode.lean#L29) · [`slot_ok`](../BSV2/LunaReachAscendingCode.lean#L50) · [`old_ok`](../BSV2/LunaReachAscendingCode.lean#L76) · [`ext_ok`](../BSV2/LunaReachAscendingCode.lean#L91) |
| [LunaReachAscendingCopy](../BSV2/LunaReachAscendingCopy.lean) | [`sweep_keep`](../BSV2/LunaReachAscendingCopy.lean#L10) · [`sweep_at`](../BSV2/LunaReachAscendingCopy.lean#L19) · [`copyLoop_ok`](../BSV2/LunaReachAscendingCopy.lean#L35) |
| [LunaReachAscendingTransfer](../BSV2/LunaReachAscendingTransfer.lean) | [`inside_lt`](../BSV2/LunaReachAscendingTransfer.lean#L11) · [`outside_ge`](../BSV2/LunaReachAscendingTransfer.lean#L19) · [`inside_inj`](../BSV2/LunaReachAscendingTransfer.lean#L23) · [`outside_inj`](../BSV2/LunaReachAscendingTransfer.lean#L34) · [`receive_ge`](../BSV2/LunaReachAscendingTransfer.lean#L40) · [`receive_other`](../BSV2/LunaReachAscendingTransfer.lean#L46) · [`receive_value`](../BSV2/LunaReachAscendingTransfer.lean#L57) · [`receive_holds`](../BSV2/LunaReachAscendingTransfer.lean#L61) · [`send_sorted`](../BSV2/LunaReachAscendingTransfer.lean#L74) · [`slots_room`](../BSV2/LunaReachAscendingTransfer.lean#L90) · [`receive_run`](../BSV2/LunaReachAscendingTransfer.lean#L98) · [`send_run`](../BSV2/LunaReachAscendingTransfer.lean#L112) |
| [LunaSpaceAscendingInit](../BSV2/LunaSpaceAscendingInit.lean) | [`initialMem_first`](../BSV2/LunaSpaceAscendingInit.lean#L18) · [`initialMem_second`](../BSV2/LunaSpaceAscendingInit.lean#L27) · [`initialMem_output`](../BSV2/LunaSpaceAscendingInit.lean#L37) · [`initialMem_lt`](../BSV2/LunaSpaceAscendingInit.lean#L48) · [`initial_zero_exists`](../BSV2/LunaSpaceAscendingInit.lean#L60) · [`initial_exists`](../BSV2/LunaSpaceAscendingInit.lean#L86) |
| [LunaSpaceAscendingLower](../BSV2/LunaSpaceAscendingLower.lean) | [`slotFor_mem`](../BSV2/LunaSpaceAscendingLower.lean#L14) · [`slotFor_entry`](../BSV2/LunaSpaceAscendingLower.lean#L17) · [`impulse_value`](../BSV2/LunaSpaceAscendingLower.lean#L22) · [`changed_card`](../BSV2/LunaSpaceAscendingLower.lean#L27) · [`stopped_impulse_lower`](../BSV2/LunaSpaceAscendingLower.lean#L58) · [`output_lower`](../BSV2/LunaSpaceAscendingLower.lean#L73) · [`time_lower`](../BSV2/LunaSpaceAscendingLower.lean#L89) |
