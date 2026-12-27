# 环运算、基、系数和局部表的生成

[全部主题](README.md) · [论文结论对照](../PROOF_MAP.md)

299 个模块，944 条署名定理及引理。单击文件名可看完整源码，单击名称可定位到声明。

## `BSV2.RAM.Gen`

| 源码 | 声明 |
|---|---|
| [FlatGridInput](../BSV2/FlatGridInput.lean) | [`generated_local_tables`](../BSV2/FlatGridInput.lean#L15) |
| [GenAddress](../BSV2/GenAddress.lean) | [`limit_height`](../BSV2/GenAddress.lean#L11) · [`limit_small`](../BSV2/GenAddress.lean#L14) · [`limit_absorb`](../BSV2/GenAddress.lean#L17) · [`address_setup`](../BSV2/GenAddress.lean#L39) · [`small_height`](../BSV2/GenAddress.lean#L52) · [`height`](../BSV2/GenAddress.lean#L55) · [`span`](../BSV2/GenAddress.lean#L58) |
| [GenArgument](../BSV2/GenArgument.lean) | [`Read.argument`](../BSV2/GenArgument.lean#L22) · [`Calc.argument`](../BSV2/GenArgument.lean#L40) · [`Calc.head`](../BSV2/GenArgument.lean#L45) |
| [GenArithmetic](../BSV2/GenArithmetic.lean) | [`op`](../BSV2/GenArithmetic.lean#L10) · [`add`](../BSV2/GenArithmetic.lean#L22) · [`mul`](../BSV2/GenArithmetic.lean#L25) · [`sub`](../BSV2/GenArithmetic.lean#L28) · [`min`](../BSV2/GenArithmetic.lean#L31) · [`quot`](../BSV2/GenArithmetic.lean#L34) · [`rem`](../BSV2/GenArithmetic.lean#L38) · [`lt`](../BSV2/GenArithmetic.lean#L42) · [`eq`](../BSV2/GenArithmetic.lean#L45) · [`pow`](../BSV2/GenArithmetic.lean#L48) · [`shl`](../BSV2/GenArithmetic.lean#L53) · [`load`](../BSV2/GenArithmetic.lean#L58) |
| [GenAssemble](../BSV2/GenAssemble.lean) | [`Ext.fixed`](../BSV2/GenAssemble.lean#L9) · [`x_one`](../BSV2/GenAssemble.lean#L25) · [`assemble_bounds`](../BSV2/GenAssemble.lean#L30) · [`Seq.assemble`](../BSV2/GenAssemble.lean#L45) |
| [GenAxisKit](../BSV2/GenAxisKit.lean) | [`clock`](../BSV2/GenAxisKit.lean#L13) · [`kit`](../BSV2/GenAxisKit.lean#L17) |
| [GenAxisLengths](../BSV2/GenAxisLengths.lean) | [`auxK_bounds`](../BSV2/GenAxisLengths.lean#L12) · [`Calc.auxK`](../BSV2/GenAxisLengths.lean#L35) |
| [GenAxisMark](../BSV2/GenAxisMark.lean) | [`agree`](../BSV2/GenAxisMark.lean#L16) · [`unique`](../BSV2/GenAxisMark.lean#L25) · [`exact_mark`](../BSV2/GenAxisMark.lean#L32) · [`idempotent`](../BSV2/GenAxisMark.lean#L47) · [`generate`](../BSV2/GenAxisMark.lean#L52) |
| [GenAxisOdd](../BSV2/GenAxisOdd.lean) | [`Rotor.padOdd`](../BSV2/GenAxisOdd.lean#L11) · [`oddAxis`](../BSV2/GenAxisOdd.lean#L26) |
| [GenAxisPower](../BSV2/GenAxisPower.lean) | [`radix_rest`](../BSV2/GenAxisPower.lean#L12) · [`aux_div`](../BSV2/GenAxisPower.lean#L21) · [`unitOps`](../BSV2/GenAxisPower.lean#L27) · [`powerPhase`](../BSV2/GenAxisPower.lean#L30) |
| [GenAxisRoot](../BSV2/GenAxisRoot.lean) | [`rotor_crt`](../BSV2/GenAxisRoot.lean#L10) · [`modulus`](../BSV2/GenAxisRoot.lean#L31) · [`axisPhase`](../BSV2/GenAxisRoot.lean#L39) |
| [GenBind](../BSV2/GenBind.lean) | [`Build.follow`](../BSV2/GenBind.lean#L13) · [`Calc.bind`](../BSV2/GenBind.lean#L49) |
| [GenBits](../BSV2/GenBits.lean) | [`Detect.nat`](../BSV2/GenBits.lean#L11) · [`Calc.bits`](../BSV2/GenBits.lean#L19) · [`Calc.encode`](../BSV2/GenBits.lean#L40) |
| [GenBook](../BSV2/GenBook.lean) | [`num_lt`](../BSV2/GenBook.lean#L28) · [`num_inj`](../BSV2/GenBook.lean#L31) · [`card`](../BSV2/GenBook.lean#L34) · [`Known.scope`](../BSV2/GenBook.lean#L41) · [`Known.calc`](../BSV2/GenBook.lean#L44) · [`index_short`](../BSV2/GenBook.lean#L46) · [`Known.congr`](../BSV2/GenBook.lean#L49) · [`Known.test`](../BSV2/GenBook.lean#L52) · [`decode`](../BSV2/GenBook.lean#L55) |
| [GenBookPair](../BSV2/GenBookPair.lean) | [`Known.inl`](../BSV2/GenBookPair.lean#L24) · [`Known.inr`](../BSV2/GenBookPair.lean#L27) · [`Known.left`](../BSV2/GenBookPair.lean#L30) · [`Known.right`](../BSV2/GenBookPair.lean#L33) · [`Known.isLeft`](../BSV2/GenBookPair.lean#L39) · [`Known.pair`](../BSV2/GenBookPair.lean#L47) · [`Known.fst`](../BSV2/GenBookPair.lean#L50) · [`Known.snd`](../BSV2/GenBookPair.lean#L57) |
| [GenBranch](../BSV2/GenBranch.lean) | [`Read.cases`](../BSV2/GenBranch.lean#L9) · [`Calc.cases`](../BSV2/GenBranch.lean#L46) · [`Calc.branch`](../BSV2/GenBranch.lean#L55) |
| [GenBuild](../BSV2/GenBuild.lean) | [`Result.mono`](../BSV2/GenBuild.lean#L18) · [`Build.uniform`](../BSV2/GenBuild.lean#L23) · [`scope`](../BSV2/GenBuild.lean#L37) · [`build`](../BSV2/GenBuild.lean#L40) · [`congr`](../BSV2/GenBuild.lean#L42) · [`single`](../BSV2/GenBuild.lean#L46) · [`Read.calc`](../BSV2/GenBuild.lean#L49) · [`Calc.const`](../BSV2/GenBuild.lean#L61) |
| [GenCodeBasis](../BSV2/GenCodeBasis.lean) | [`rank_pos`](../BSV2/GenCodeBasis.lean#L19) · [`rank_le`](../BSV2/GenCodeBasis.lean#L22) · [`distinct`](../BSV2/GenCodeBasis.lean#L26) · [`Ready.rank_size`](../BSV2/GenCodeBasis.lean#L29) |
| [GenCodeBuild](../BSV2/GenCodeBuild.lean) | [`scope`](../BSV2/GenCodeBuild.lean#L21) · [`degree`](../BSV2/GenCodeBuild.lean#L24) · [`order`](../BSV2/GenCodeBuild.lean#L30) · [`field`](../BSV2/GenCodeBuild.lean#L38) |
| [GenCodeChain](../BSV2/GenCodeChain.lean) | [`Calc.residues`](../BSV2/GenCodeChain.lean#L9) · [`Calc.chain`](../BSV2/GenCodeChain.lean#L17) |
| [GenCodeDivision](../BSV2/GenCodeDivision.lean) | [`first_divisor`](../BSV2/GenCodeDivision.lean#L10) · [`Calc.smallest`](../BSV2/GenCodeDivision.lean#L26) · [`residue_bounds`](../BSV2/GenCodeDivision.lean#L36) |
| [GenCodeFactors](../BSV2/GenCodeFactors.lean) | [`residue_tail`](../BSV2/GenCodeFactors.lean#L11) · [`residue_end`](../BSV2/GenCodeFactors.lean#L25) · [`taken_product`](../BSV2/GenCodeFactors.lean#L36) · [`chain_product`](../BSV2/GenCodeFactors.lean#L48) · [`chain_prime`](../BSV2/GenCodeFactors.lean#L53) |
| [GenCodeLift](../BSV2/GenCodeLift.lean) | [`model`](../BSV2/GenCodeLift.lean#L16) · [`poly_ok`](../BSV2/GenCodeLift.lean#L32) |
| [GenCodeOrder](../BSV2/GenCodeOrder.lean) | [`dim_pos`](../BSV2/GenCodeOrder.lean#L17) · [`fits`](../BSV2/GenCodeOrder.lean#L20) · [`dim_le`](../BSV2/GenCodeOrder.lean#L25) · [`size_le`](../BSV2/GenCodeOrder.lean#L33) |
| [GenCodePoints](../BSV2/GenCodePoints.lean) | [`properties`](../BSV2/GenCodePoints.lean#L18) |
| [GenCodeUnits](../BSV2/GenCodeUnits.lean) | [`invertible_power`](../BSV2/GenCodeUnits.lean#L13) · [`Ready.units`](../BSV2/GenCodeUnits.lean#L19) · [`Ready.points`](../BSV2/GenCodeUnits.lean#L36) |
| [GenColumns](../BSV2/GenColumns.lean) | [`joined`](../BSV2/GenColumns.lean#L11) · [`Calc.single`](../BSV2/GenColumns.lean#L34) · [`Seq.column`](../BSV2/GenColumns.lean#L42) · [`Column.append`](../BSV2/GenColumns.lean#L46) · [`Column.output`](../BSV2/GenColumns.lean#L62) · [`Build.implies`](../BSV2/GenColumns.lean#L66) |
| [GenContext](../BSV2/GenContext.lean) | [`pad_two`](../BSV2/GenContext.lean#L25) · [`pad_le`](../BSV2/GenContext.lean#L28) · [`size_le`](../BSV2/GenContext.lean#L31) · [`L_le`](../BSV2/GenContext.lean#L33) · [`ell_le`](../BSV2/GenContext.lean#L37) · [`setup`](../BSV2/GenContext.lean#L51) |
| [GenCoord](../BSV2/GenCoord.lean) | [`basis`](../BSV2/GenCoord.lean#L15) · [`cover`](../BSV2/GenCoord.lean#L18) · [`zero`](../BSV2/GenCoord.lean#L23) · [`nonzero`](../BSV2/GenCoord.lean#L25) · [`add`](../BSV2/GenCoord.lean#L34) · [`sub`](../BSV2/GenCoord.lean#L37) · [`scale`](../BSV2/GenCoord.lean#L40) · [`scalar`](../BSV2/GenCoord.lean#L45) · [`small`](../BSV2/GenCoord.lean#L51) |
| [GenDetect](../BSV2/GenDetect.lean) | [`Calc.test`](../BSV2/GenDetect.lean#L12) · [`Calc.less`](../BSV2/GenDetect.lean#L18) · [`scope`](../BSV2/GenDetect.lean#L26) · [`congr`](../BSV2/GenDetect.lean#L29) · [`cases`](../BSV2/GenDetect.lean#L32) · [`branch`](../BSV2/GenDetect.lean#L39) · [`ite`](../BSV2/GenDetect.lean#L48) · [`neg`](../BSV2/GenDetect.lean#L52) · [`and`](../BSV2/GenDetect.lean#L58) |
| [GenElements](../BSV2/GenElements.lean) | [`Elements.scope`](../BSV2/GenElements.lean#L14) · [`Elements.get`](../BSV2/GenElements.lean#L17) · [`Elements.make`](../BSV2/GenElements.lean#L20) · [`Elements.loop`](../BSV2/GenElements.lean#L26) |
| [GenEmitLong](../BSV2/GenEmitLong.lean) | [`npos`](../BSV2/GenEmitLong.lean#L13) · [`fits`](../BSV2/GenEmitLong.lean#L15) · [`Linear.factor`](../BSV2/GenEmitLong.lean#L22) · [`Linear.of_le`](../BSV2/GenEmitLong.lean#L29) · [`Linear.time`](../BSV2/GenEmitLong.lean#L32) · [`block_reg`](../BSV2/GenEmitLong.lean#L52) · [`emit`](../BSV2/GenEmitLong.lean#L60) |
| [GeneratedArray](../BSV2/GeneratedArray.lean) | [`WritesArray.short`](../BSV2/GeneratedArray.lean#L17) · [`WritesArray.table`](../BSV2/GeneratedArray.lean#L26) |
| [GenExecute](../BSV2/GenExecute.lean) | [`scratch_small`](../BSV2/GenExecute.lean#L10) · [`design_budget`](../BSV2/GenExecute.lean#L16) · [`generates_at`](../BSV2/GenExecute.lean#L34) · [`generates`](../BSV2/GenExecute.lean#L55) |
| [GenExt](../BSV2/GenExt.lean) | [`Digits.scope`](../BSV2/GenExt.lean#L14) · [`Digits.get`](../BSV2/GenExt.lean#L17) · [`Ext.scope`](../BSV2/GenExt.lean#L27) · [`scope`](../BSV2/GenExt.lean#L36) · [`get`](../BSV2/GenExt.lean#L39) · [`congr`](../BSV2/GenExt.lean#L42) · [`make`](../BSV2/GenExt.lean#L44) · [`zero`](../BSV2/GenExt.lean#L50) · [`add`](../BSV2/GenExt.lean#L53) · [`sub`](../BSV2/GenExt.lean#L57) · [`scale`](../BSV2/GenExt.lean#L61) |
| [GenFactors](../BSV2/GenFactors.lean) | [`Elt.powProduct`](../BSV2/GenFactors.lean#L11) · [`Ext.next`](../BSV2/GenFactors.lean#L26) · [`next_bound`](../BSV2/GenFactors.lean#L33) |
| [GenFermat](../BSV2/GenFermat.lean) | [`unit_period`](../BSV2/GenFermat.lean#L12) · [`Elt.fermat`](../BSV2/GenFermat.lean#L27) |
| [GenFill](../BSV2/GenFill.lean) | [`Step.fill`](../BSV2/GenFill.lean#L9) · [`Read.tabulate`](../BSV2/GenFill.lean#L44) · [`Calc.tabulate`](../BSV2/GenFill.lean#L67) |
| [GenFilter](../BSV2/GenFilter.lean) | [`selected_bound`](../BSV2/GenFilter.lean#L14) · [`selected_step`](../BSV2/GenFilter.lean#L18) · [`selected_lb`](../BSV2/GenFilter.lean#L22) · [`item_concat`](../BSV2/GenFilter.lean#L28) · [`selected_sort`](../BSV2/GenFilter.lean#L38) · [`Criteria.scope`](../BSV2/GenFilter.lean#L58) · [`Criteria.count`](../BSV2/GenFilter.lean#L61) · [`Criteria.list`](../BSV2/GenFilter.lean#L70) · [`Criteria.sorted`](../BSV2/GenFilter.lean#L86) |
| [GenFiltered](../BSV2/GenFiltered.lean) | [`Book.filtered`](../BSV2/GenFiltered.lean#L10) |
| [GenFlatHeader](../BSV2/GenFlatHeader.lean) | [`InputBlock.scope`](../BSV2/GenFlatHeader.lean#L13) · [`InputBlock.header`](../BSV2/GenFlatHeader.lean#L16) · [`SourceRuns.scope`](../BSV2/GenFlatHeader.lean#L27) |
| [GenFlatQuery](../BSV2/GenFlatQuery.lean) | [`SourceRuns.build`](../BSV2/GenFlatQuery.lean#L12) · [`SourceRuns.get`](../BSV2/GenFlatQuery.lean#L37) |
| [GenFlatStrip](../BSV2/GenFlatStrip.lean) | [`SourceRuns.strip`](../BSV2/GenFlatStrip.lean#L11) |
| [GenGeo](../BSV2/GenGeo.lean) | [`Calc.shr`](../BSV2/GenGeo.lean#L12) · [`bits_back`](../BSV2/GenGeo.lean#L18) · [`Elt.geo`](../BSV2/GenGeo.lean#L21) |
| [GenGridAtlas](../BSV2/GenGridAtlas.lean) | [`scope`](../BSV2/GenGridAtlas.lean#L27) |
| [GenGridBare](../BSV2/GenGridBare.lean) | [`Visible.seed`](../BSV2/GenGridBare.lean#L23) |
| [GenGridCells](../BSV2/GenGridCells.lean) | [`cells`](../BSV2/GenGridCells.lean#L17) |
| [GenGridDials](../BSV2/GenGridDials.lean) | [`Visible.cut`](../BSV2/GenGridDials.lean#L18) · [`Visible.prepare`](../BSV2/GenGridDials.lean#L24) |
| [GenGridMatching](../BSV2/GenGridMatching.lean) | [`Visible.scope`](../BSV2/GenGridMatching.lean#L24) · [`Visible.pairing`](../BSV2/GenGridMatching.lean#L29) · [`Pairing.scope`](../BSV2/GenGridMatching.lean#L36) |
| [GenGridNumber](../BSV2/GenGridNumber.lean) | [`Point.scope`](../BSV2/GenGridNumber.lean#L22) · [`Point.number`](../BSV2/GenGridNumber.lean#L26) |
| [GenGridPayload](../BSV2/GenGridPayload.lean) | [`Pairing.strip`](../BSV2/GenGridPayload.lean#L23) · [`Visible.sources`](../BSV2/GenGridPayload.lean#L31) · [`Visible.scales`](../BSV2/GenGridPayload.lean#L39) |
| [GenGridRecord](../BSV2/GenGridRecord.lean) | [`Visible.fields`](../BSV2/GenGridRecord.lean#L30) |
| [GenGridRecords](../BSV2/GenGridRecords.lean) | [`Payload.query`](../BSV2/GenGridRecords.lean#L21) · [`Visible.records`](../BSV2/GenGridRecords.lean#L46) |
| [GenGridScalar](../BSV2/GenGridScalar.lean) | [`directory`](../BSV2/GenGridScalar.lean#L16) · [`scalar`](../BSV2/GenGridScalar.lean#L27) |
| [GenGridVisible](../BSV2/GenGridVisible.lean) | [`Visible.atGroup`](../BSV2/GenGridVisible.lean#L21) · [`openTape`](../BSV2/GenGridVisible.lean#L31) |
| [GenGroupAll](../BSV2/GenGroupAll.lean) | [`all`](../BSV2/GenGroupAll.lean#L14) |
| [GenGroupChoice](../BSV2/GenGroupChoice.lean) | [`visible`](../BSV2/GenGroupChoice.lean#L21) · [`action`](../BSV2/GenGroupChoice.lean#L24) · [`acts`](../BSV2/GenGroupChoice.lean#L30) · [`global`](../BSV2/GenGroupChoice.lean#L35) · [`slice_act`](../BSV2/GenGroupChoice.lean#L44) |
| [GenGroupCompile](../BSV2/GenGroupCompile.lean) | [`compile`](../BSV2/GenGroupCompile.lean#L27) |
| [GenGroupComplete](../BSV2/GenGroupComplete.lean) | [`entire`](../BSV2/GenGroupComplete.lean#L16) |
| [GenGroupConjugate](../BSV2/GenGroupConjugate.lean) | [`conjugate`](../BSV2/GenGroupConjugate.lean#L18) |
| [GenGroupCount](../BSV2/GenGroupCount.lean) | [`count_pos`](../BSV2/GenGroupCount.lean#L15) · [`count`](../BSV2/GenGroupCount.lean#L17) · [`positions`](../BSV2/GenGroupCount.lean#L26) |
| [GenGroupCRT](../BSV2/GenGroupCRT.lean) | [`pos`](../BSV2/GenGroupCRT.lean#L23) · [`encode_sub`](../BSV2/GenGroupCRT.lean#L27) · [`erase_total`](../BSV2/GenGroupCRT.lean#L41) · [`tail_large`](../BSV2/GenGroupCRT.lean#L50) |
| [GenGroupGeometry](../BSV2/GenGroupGeometry.lean) | [`index_eq`](../BSV2/GenGroupGeometry.lean#L18) · [`local_run`](../BSV2/GenGroupGeometry.lean#L25) · [`expanded`](../BSV2/GenGroupGeometry.lean#L31) |
| [GenGroupGrid](../BSV2/GenGroupGrid.lean) | [`atlas`](../BSV2/GenGroupGrid.lean#L20) · [`play`](../BSV2/GenGroupGrid.lean#L26) |
| [GenGroupKit](../BSV2/GenGroupKit.lean) | [`scope`](../BSV2/GenGroupKit.lean#L36) |
| [GenGroupLetters](../BSV2/GenGroupLetters.lean) | [`reduce`](../BSV2/GenGroupLetters.lean#L25) · [`short`](../BSV2/GenGroupLetters.lean#L32) |
| [GenGroupLimits](../BSV2/GenGroupLimits.lean) | [`total`](../BSV2/GenGroupLimits.lean#L17) · [`arity_bound`](../BSV2/GenGroupLimits.lean#L20) · [`fits`](../BSV2/GenGroupLimits.lean#L26) · [`seed`](../BSV2/GenGroupLimits.lean#L29) |
| [GenGroupLookup](../BSV2/GenGroupLookup.lean) | [`lookup`](../BSV2/GenGroupLookup.lean#L14) |
| [GenGroupMap](../BSV2/GenGroupMap.lean) | [`label`](../BSV2/GenGroupMap.lean#L21) · [`table`](../BSV2/GenGroupMap.lean#L29) |
| [GenGroupOrdinal](../BSV2/GenGroupOrdinal.lean) | [`before_zero`](../BSV2/GenGroupOrdinal.lean#L20) · [`before_all`](../BSV2/GenGroupOrdinal.lean#L24) · [`next_num`](../BSV2/GenGroupOrdinal.lean#L29) · [`before_insert`](../BSV2/GenGroupOrdinal.lean#L33) · [`next_calc`](../BSV2/GenGroupOrdinal.lean#L44) |
| [GenGroupPeel](../BSV2/GenGroupPeel.lean) | [`peel`](../BSV2/GenGroupPeel.lean#L16) |
| [GenGroupProduct](../BSV2/GenGroupProduct.lean) | [`product`](../BSV2/GenGroupProduct.lean#L13) |
| [GenGroupRadix](../BSV2/GenGroupRadix.lean) | [`arity_short`](../BSV2/GenGroupRadix.lean#L18) · [`arity_calc`](../BSV2/GenGroupRadix.lean#L21) |
| [GenGroupStep](../BSV2/GenGroupStep.lean) | [`step`](../BSV2/GenGroupStep.lean#L16) |
| [GenGroupTape](../BSV2/GenGroupTape.lean) | [`tape`](../BSV2/GenGroupTape.lean#L15) |
| [GenGroupTensor](../BSV2/GenGroupTensor.lean) | [`tensor`](../BSV2/GenGroupTensor.lean#L14) |
| [GenIterate](../BSV2/GenIterate.lean) | [`Elt.loop`](../BSV2/GenIterate.lean#L11) · [`Elt.sum`](../BSV2/GenIterate.lean#L24) · [`Elt.mulRootPow`](../BSV2/GenIterate.lean#L35) |
| [GenLanes](../BSV2/GenLanes.lean) | [`Calc.log2`](../BSV2/GenLanes.lean#L8) · [`Calc.lanes`](../BSV2/GenLanes.lean#L17) · [`Calc.chunks`](../BSV2/GenLanes.lean#L29) · [`chunks_bound`](../BSV2/GenLanes.lean#L33) |
| [GenList](../BSV2/GenList.lean) | [`item_at`](../BSV2/GenList.lean#L12) · [`item_mem`](../BSV2/GenList.lean#L15) · [`scope`](../BSV2/GenList.lean#L25) · [`get`](../BSV2/GenList.lean#L28) · [`congr`](../BSV2/GenList.lean#L31) · [`drop`](../BSV2/GenList.lean#L33) · [`take`](../BSV2/GenList.lean#L44) · [`append`](../BSV2/GenList.lean#L51) · [`replicate`](../BSV2/GenList.lean#L70) |
| [GenLog](../BSV2/GenLog.lean) | [`cap_next`](../BSV2/GenLog.lean#L9) · [`Calc.exp`](../BSV2/GenLog.lean#L17) · [`Calc.cap`](../BSV2/GenLog.lean#L26) · [`Calc.clogBound`](../BSV2/GenLog.lean#L35) · [`Calc.clog`](../BSV2/GenLog.lean#L52) |
| [GenLong](../BSV2/GenLong.lean) | [`Table.longBody`](../BSV2/GenLong.lean#L16) · [`length_duration`](../BSV2/GenLong.lean#L43) · [`time_duration`](../BSV2/GenLong.lean#L48) · [`Table.longRun`](../BSV2/GenLong.lean#L52) |
| [GenLookup](../BSV2/GenLookup.lean) | [`pack_eq`](../BSV2/GenLookup.lean#L15) · [`Maybe.test`](../BSV2/GenLookup.lean#L21) · [`find`](../BSV2/GenLookup.lean#L25) · [`Sends.scope`](../BSV2/GenLookup.lean#L55) · [`Sends.preimage`](../BSV2/GenLookup.lean#L59) · [`Sends.symm`](../BSV2/GenLookup.lean#L66) |
| [GenLoop](../BSV2/GenLoop.lean) | [`Calc.scan`](../BSV2/GenLoop.lean#L9) · [`Calc.loop`](../BSV2/GenLoop.lean#L33) · [`Table.cache`](../BSV2/GenLoop.lean#L42) |
| [GenMarksActive](../BSV2/GenMarksActive.lean) | [`Marks.hit`](../BSV2/GenMarksActive.lean#L12) · [`Marks.full`](../BSV2/GenMarksActive.lean#L24) · [`Marks.hits_list`](../BSV2/GenMarksActive.lean#L36) |
| [GenMarksDecoder](../BSV2/GenMarksDecoder.lean) | [`Marks.slots`](../BSV2/GenMarksDecoder.lean#L19) · [`Marks.scalar`](../BSV2/GenMarksDecoder.lean#L24) |
| [GenMarksIncoming](../BSV2/GenMarksIncoming.lean) | [`link_eq`](../BSV2/GenMarksIncoming.lean#L11) · [`Edges.head`](../BSV2/GenMarksIncoming.lean#L24) · [`Edges.none`](../BSV2/GenMarksIncoming.lean#L33) |
| [GenMarksLetter](../BSV2/GenMarksLetter.lean) | [`mark_bound`](../BSV2/GenMarksLetter.lean#L12) · [`mark_cast`](../BSV2/GenMarksLetter.lean#L14) · [`mark_neg`](../BSV2/GenMarksLetter.lean#L17) · [`Edges.marked`](../BSV2/GenMarksLetter.lean#L23) |
| [GenMarksNeed](../BSV2/GenMarksNeed.lean) | [`sqrt_locate`](../BSV2/GenMarksNeed.lean#L14) · [`Calc.squareRoot`](../BSV2/GenMarksNeed.lean#L26) · [`Calc.multiplicity`](../BSV2/GenMarksNeed.lean#L32) |
| [GenMarksScale](../BSV2/GenMarksScale.lean) | [`Calc.dyadic`](../BSV2/GenMarksScale.lean#L15) · [`Marks.qualifies`](../BSV2/GenMarksScale.lean#L20) |
| [GenMarksSelect](../BSV2/GenMarksSelect.lean) | [`least_iff`](../BSV2/GenMarksSelect.lean#L15) · [`Marks.assigned_row`](../BSV2/GenMarksSelect.lean#L31) |
| [GenMarksSequence](../BSV2/GenMarksSequence.lean) | [`Marks.scope`](../BSV2/GenMarksSequence.lean#L19) · [`Pairing.marks`](../BSV2/GenMarksSequence.lean#L28) |
| [GenMarksSum](../BSV2/GenMarksSum.lean) | [`Residue.finSum`](../BSV2/GenMarksSum.lean#L11) |
| [GenMarksWindow](../BSV2/GenMarksWindow.lean) | [`Marks.window_eq`](../BSV2/GenMarksWindow.lean#L14) · [`Marks.window_run`](../BSV2/GenMarksWindow.lean#L23) |
| [GenMaybe](../BSV2/GenMaybe.lean) | [`Maybe.calc`](../BSV2/GenMaybe.lean#L18) · [`Maybe.scope`](../BSV2/GenMaybe.lean#L20) · [`Maybe.congr`](../BSV2/GenMaybe.lean#L23) · [`Maybe.none`](../BSV2/GenMaybe.lean#L26) · [`Known.some`](../BSV2/GenMaybe.lean#L28) · [`Maybe.blank`](../BSV2/GenMaybe.lean#L31) · [`Maybe.item`](../BSV2/GenMaybe.lean#L38) · [`Maybe.map`](../BSV2/GenMaybe.lean#L41) |
| [GenModulus](../BSV2/GenModulus.lean) | [`scalar`](../BSV2/GenModulus.lean#L12) · [`one`](../BSV2/GenModulus.lean#L19) · [`shift`](../BSV2/GenModulus.lean#L22) · [`gen`](../BSV2/GenModulus.lean#L38) · [`nonzero`](../BSV2/GenModulus.lean#L41) · [`isZero`](../BSV2/GenModulus.lean#L48) · [`test`](../BSV2/GenModulus.lean#L51) |
| [GenOrbit](../BSV2/GenOrbit.lean) | [`entry_next`](../BSV2/GenOrbit.lean#L10) · [`Ext.entries`](../BSV2/GenOrbit.lean#L19) · [`Ext.entryAt`](../BSV2/GenOrbit.lean#L43) |
| [GenOutput](../BSV2/GenOutput.lean) | [`Table.exponent`](../BSV2/GenOutput.lean#L9) · [`Table.fill`](../BSV2/GenOutput.lean#L22) · [`Table.output`](../BSV2/GenOutput.lean#L32) |
| [GenPad](../BSV2/GenPad.lean) | [`Sends.pad`](../BSV2/GenPad.lean#L15) |
| [GenPhase](../BSV2/GenPhase.lean) | [`Calc.finite`](../BSV2/GenPhase.lean#L9) · [`Residue.map`](../BSV2/GenPhase.lean#L20) · [`remaining_le`](../BSV2/GenPhase.lean#L29) · [`remaining_prod`](../BSV2/GenPhase.lean#L35) · [`tail`](../BSV2/GenPhase.lean#L50) · [`root`](../BSV2/GenPhase.lean#L57) · [`inv`](../BSV2/GenPhase.lean#L66) |
| [GenPlan](../BSV2/GenPlan.lean) | [`Elt.column`](../BSV2/GenPlan.lean#L10) · [`Ext.column`](../BSV2/GenPlan.lean#L14) · [`at_one`](../BSV2/GenPlan.lean#L17) · [`Setup.output`](../BSV2/GenPlan.lean#L38) · [`Setup.uniform`](../BSV2/GenPlan.lean#L51) |
| [GenPlanFrame](../BSV2/GenPlanFrame.lean) | [`plan_fit`](../BSV2/GenPlanFrame.lean#L12) · [`Plan.left`](../BSV2/GenPlanFrame.lean#L32) · [`Plan.at_block`](../BSV2/GenPlanFrame.lean#L40) |
| [GenPolynomial](../BSV2/GenPolynomial.lean) | [`Ext.ofDegree`](../BSV2/GenPolynomial.lean#L11) · [`Ext.monicOf`](../BSV2/GenPolynomial.lean#L17) · [`Ext.expand`](../BSV2/GenPolynomial.lean#L25) · [`Elt.polynomial`](../BSV2/GenPolynomial.lean#L40) |
| [GenPolynomialCode](../BSV2/GenPolynomialCode.lean) | [`record_le`](../BSV2/GenPolynomialCode.lean#L12) · [`Ext.pack`](../BSV2/GenPolynomialCode.lean#L21) · [`Ext.unpack`](../BSV2/GenPolynomialCode.lean#L33) · [`Ext.loop`](../BSV2/GenPolynomialCode.lean#L44) |
| [GenPrefix](../BSV2/GenPrefix.lean) | [`prefix_take`](../BSV2/GenPrefix.lean#L9) · [`prefix_at`](../BSV2/GenPrefix.lean#L13) · [`prefix_length`](../BSV2/GenPrefix.lean#L32) · [`Seq.prefix`](../BSV2/GenPrefix.lean#L48) |
| [GenProduct](../BSV2/GenProduct.lean) | [`prod_take_le`](../BSV2/GenProduct.lean#L9) · [`Seq.prod`](../BSV2/GenProduct.lean#L16) · [`cap_mul`](../BSV2/GenProduct.lean#L29) · [`Seq.caps`](../BSV2/GenProduct.lean#L36) |
| [GenResidue](../BSV2/GenResidue.lean) | [`val`](../BSV2/GenResidue.lean#L15) · [`scope`](../BSV2/GenResidue.lean#L17) · [`congr`](../BSV2/GenResidue.lean#L20) · [`const`](../BSV2/GenResidue.lean#L23) · [`test`](../BSV2/GenResidue.lean#L28) · [`ofNat`](../BSV2/GenResidue.lean#L31) · [`add`](../BSV2/GenResidue.lean#L34) · [`mul`](../BSV2/GenResidue.lean#L38) · [`neg`](../BSV2/GenResidue.lean#L42) · [`sub`](../BSV2/GenResidue.lean#L47) · [`branch`](../BSV2/GenResidue.lean#L52) · [`ite`](../BSV2/GenResidue.lean#L64) |
| [GenRows](../BSV2/GenRows.lean) | [`flat_index`](../BSV2/GenRows.lean#L12) · [`Table.row`](../BSV2/GenRows.lean#L17) · [`Rows.scope`](../BSV2/GenRows.lean#L32) · [`Rows.get`](../BSV2/GenRows.lean#L36) · [`Rows.table`](../BSV2/GenRows.lean#L39) · [`Table.rows`](../BSV2/GenRows.lean#L46) |
| [GenRunCall](../BSV2/GenRunCall.lean) | [`execute`](../BSV2/GenRunCall.lean#L14) · [`array`](../BSV2/GenRunCall.lean#L22) |
| [GenRunLevel](../BSV2/GenRunLevel.lean) | [`read`](../BSV2/GenRunLevel.lean#L28) |
| [GenScope](../BSV2/GenScope.lean) | [`short`](../BSV2/GenScope.lean#L57) · [`wide`](../BSV2/GenScope.lean#L60) · [`scope`](../BSV2/GenScope.lean#L71) · [`query`](../BSV2/GenScope.lean#L74) · [`wide`](../BSV2/GenScope.lean#L75) · [`const`](../BSV2/GenScope.lean#L76) · [`reg`](../BSV2/GenScope.lean#L77) · [`load`](../BSV2/GenScope.lean#L80) · [`add`](../BSV2/GenScope.lean#L84) |
| [GenScreen](../BSV2/GenScreen.lean) | [`Elt.screen`](../BSV2/GenScreen.lean#L11) · [`Elt.digit`](../BSV2/GenScreen.lean#L16) · [`Elt.mark`](../BSV2/GenScreen.lean#L25) · [`collect_digit`](../BSV2/GenScreen.lean#L34) · [`Elt.digits`](../BSV2/GenScreen.lean#L44) |
| [GenSeed](../BSV2/GenSeed.lean) | [`Calc.exponent`](../BSV2/GenSeed.lean#L11) · [`Calc.degree`](../BSV2/GenSeed.lean#L20) · [`Calc.factors`](../BSV2/GenSeed.lean#L38) · [`Calc.seed`](../BSV2/GenSeed.lean#L43) · [`Calc.lifted`](../BSV2/GenSeed.lean#L51) |
| [GenSegment](../BSV2/GenSegment.lean) | [`section_snoc`](../BSV2/GenSegment.lean#L9) · [`section_action`](../BSV2/GenSegment.lean#L25) |
| [GenSegmentClock](../BSV2/GenSegmentClock.lean) | [`keep_first`](../BSV2/GenSegmentClock.lean#L10) · [`keep_second`](../BSV2/GenSegmentClock.lean#L20) · [`cut_action`](../BSV2/GenSegmentClock.lean#L29) |
| [GenSelect](../BSV2/GenSelect.lean) | [`Elt.cases`](../BSV2/GenSelect.lean#L9) · [`Elt.branch`](../BSV2/GenSelect.lean#L22) · [`Elt.ite`](../BSV2/GenSelect.lean#L31) · [`Elt.size`](../BSV2/GenSelect.lean#L35) |
| [GenSelectIndex](../BSV2/GenSelectIndex.lean) | [`Chosen.includeVal`](../BSV2/GenSelectIndex.lean#L14) · [`other`](../BSV2/GenSelectIndex.lean#L33) · [`Sends.join`](../BSV2/GenSelectIndex.lean#L39) · [`Sends.comp`](../BSV2/GenSelectIndex.lean#L56) · [`Sends.inl`](../BSV2/GenSelectIndex.lean#L61) · [`Sends.inr`](../BSV2/GenSelectIndex.lean#L65) |
| [GenSeriesCoeffs](../BSV2/GenSeriesCoeffs.lean) | [`scope`](../BSV2/GenSeriesCoeffs.lean#L20) · [`initial`](../BSV2/GenSeriesCoeffs.lean#L23) · [`shift`](../BSV2/GenSeriesCoeffs.lean#L30) · [`grow`](../BSV2/GenSeriesCoeffs.lean#L37) |
| [GenSeriesColumn](../BSV2/GenSeriesColumn.lean) | [`Nodes.get`](../BSV2/GenSeriesColumn.lean#L18) · [`Nodes.column`](../BSV2/GenSeriesColumn.lean#L23) |
| [GenSeriesInverse](../BSV2/GenSeriesInverse.lean) | [`Nodes.inverse`](../BSV2/GenSeriesInverse.lean#L15) · [`Elt.rho`](../BSV2/GenSeriesInverse.lean#L22) |
| [GenSeriesLoop](../BSV2/GenSeriesLoop.lean) | [`Values.loop`](../BSV2/GenSeriesLoop.lean#L12) |
| [GenSeriesRows](../BSV2/GenSeriesRows.lean) | [`scope`](../BSV2/GenSeriesRows.lean#L18) · [`get`](../BSV2/GenSeriesRows.lean#L21) · [`table`](../BSV2/GenSeriesRows.lean#L24) · [`from_table`](../BSV2/GenSeriesRows.lean#L29) · [`make`](../BSV2/GenSeriesRows.lean#L33) |
| [GenSeriesWeights](../BSV2/GenSeriesWeights.lean) | [`Picks.nodes`](../BSV2/GenSeriesWeights.lean#L18) · [`Picks.weight`](../BSV2/GenSeriesWeights.lean#L23) |
| [GenSetup](../BSV2/GenSetup.lean) | [`scope`](../BSV2/GenSetup.lean#L19) · [`pad`](../BSV2/GenSetup.lean#L23) · [`field`](../BSV2/GenSetup.lean#L33) · [`rank`](../BSV2/GenSetup.lean#L36) · [`list`](../BSV2/GenSetup.lean#L39) · [`period`](../BSV2/GenSetup.lean#L44) · [`rows`](../BSV2/GenSetup.lean#L53) |
| [GenShape](../BSV2/GenShape.lean) | [`Setup.shape`](../BSV2/GenShape.lean#L16) · [`scope`](../BSV2/GenShape.lean#L21) · [`lengths`](../BSV2/GenShape.lean#L24) · [`key`](../BSV2/GenShape.lean#L31) · [`reach`](../BSV2/GenShape.lean#L41) |
| [GenSpare](../BSV2/GenSpare.lean) | [`Sends.extend`](../BSV2/GenSpare.lean#L15) · [`Sends.spare`](../BSV2/GenSpare.lean#L56) |
| [GenStart](../BSV2/GenStart.lean) | [`Tables.left`](../BSV2/GenStart.lean#L15) · [`initial_budget`](../BSV2/GenStart.lean#L24) · [`start_at`](../BSV2/GenStart.lean#L34) · [`start`](../BSV2/GenStart.lean#L57) · [`Starts.run`](../BSV2/GenStart.lean#L63) |
| [GenStrip](../BSV2/GenStrip.lean) | [`output`](../BSV2/GenStrip.lean#L16) · [`implies`](../BSV2/GenStrip.lean#L20) · [`cast`](../BSV2/GenStrip.lean#L24) · [`append`](../BSV2/GenStrip.lean#L26) · [`one`](../BSV2/GenStrip.lean#L34) · [`pad`](../BSV2/GenStrip.lean#L38) |
| [GenStripMany](../BSV2/GenStripMany.lean) | [`many`](../BSV2/GenStripMany.lean#L13) · [`widen`](../BSV2/GenStripMany.lean#L32) |
| [GenStripRows](../BSV2/GenStripRows.lean) | [`tile`](../BSV2/GenStripRows.lean#L16) · [`each`](../BSV2/GenStripRows.lean#L26) |
| [GenSubset](../BSV2/GenSubset.lean) | [`Chosen.scope`](../BSV2/GenSubset.lean#L19) · [`size_bound`](../BSV2/GenSubset.lean#L23) · [`Chosen.rank`](../BSV2/GenSubset.lean#L27) · [`Chosen.length`](../BSV2/GenSubset.lean#L48) |
| [GenTable](../BSV2/GenTable.lean) | [`scope`](../BSV2/GenTable.lean#L21) · [`get`](../BSV2/GenTable.lean#L24) · [`read`](../BSV2/GenTable.lean#L27) · [`congr`](../BSV2/GenTable.lean#L38) · [`Step.scope`](../BSV2/GenTable.lean#L46) · [`Step.body`](../BSV2/GenTable.lean#L57) |
| [GenTickAdd](../BSV2/GenTickAdd.lean) | [`Plus.negative`](../BSV2/GenTickAdd.lean#L25) · [`Plus.compose`](../BSV2/GenTickAdd.lean#L46) |
| [GenTickAtom](../BSV2/GenTickAtom.lean) | [`Book.Known.single`](../BSV2/GenTickAtom.lean#L16) · [`Tape.elem`](../BSV2/GenTickAtom.lean#L24) · [`Tape.diag`](../BSV2/GenTickAtom.lean#L32) · [`Book.Known.literal`](../BSV2/GenTickAtom.lean#L37) · [`Tape.elemAt`](../BSV2/GenTickAtom.lean#L40) |
| [GenTickBasic](../BSV2/GenTickBasic.lean) | [`Book.Values.scope`](../BSV2/GenTickBasic.lean#L26) · [`Book.Mates.scope`](../BSV2/GenTickBasic.lean#L30) · [`Elt.broadcast`](../BSV2/GenTickBasic.lean#L34) · [`move`](../BSV2/GenTickBasic.lean#L39) · [`scale`](../BSV2/GenTickBasic.lean#L47) · [`perm`](../BSV2/GenTickBasic.lean#L51) · [`shear`](../BSV2/GenTickBasic.lean#L55) |
| [GenTickBorrow](../BSV2/GenTickBorrow.lean) | [`Tape.borrow`](../BSV2/GenTickBorrow.lean#L17) · [`copy_slot`](../BSV2/GenTickBorrow.lean#L35) · [`Room.copies`](../BSV2/GenTickBorrow.lean#L50) |
| [GenTickButterfly](../BSV2/GenTickButterfly.lean) | [`Tape.butterfly`](../BSV2/GenTickButterfly.lean#L16) · [`Tape.radixStep`](../BSV2/GenTickButterfly.lean#L40) |
| [GenTickChirp](../BSV2/GenTickChirp.lean) | [`chirp`](../BSV2/GenTickChirp.lean#L20) · [`entries`](../BSV2/GenTickChirp.lean#L26) · [`undo`](../BSV2/GenTickChirp.lean#L31) · [`normalize`](../BSV2/GenTickChirp.lean#L37) · [`image`](../BSV2/GenTickChirp.lean#L43) · [`kernel`](../BSV2/GenTickChirp.lean#L58) |
| [GenTickChirpAdd](../BSV2/GenTickChirpAdd.lean) | [`adders`](../BSV2/GenTickChirpAdd.lean#L19) |
| [GenTickCircular](../BSV2/GenTickCircular.lean) | [`circular`](../BSV2/GenTickCircular.lean#L20) · [`restricted`](../BSV2/GenTickCircular.lean#L44) |
| [GenTickCopies](../BSV2/GenTickCopies.lean) | [`duplicate_get`](../BSV2/GenTickCopies.lean#L21) · [`duplicate_run`](../BSV2/GenTickCopies.lean#L28) · [`Tape.copies`](../BSV2/GenTickCopies.lean#L43) |
| [GenTickCut](../BSV2/GenTickCut.lean) | [`Entry.keep`](../BSV2/GenTickCut.lean#L25) · [`Issued.cut`](../BSV2/GenTickCut.lean#L39) |
| [GenTickCycles](../BSV2/GenTickCycles.lean) | [`run_split`](../BSV2/GenTickCycles.lean#L14) · [`issue`](../BSV2/GenTickCycles.lean#L29) · [`segment`](../BSV2/GenTickCycles.lean#L38) · [`Tape.cycles`](../BSV2/GenTickCycles.lean#L53) |
| [GenTickDFT](../BSV2/GenTickDFT.lean) | [`two`](../BSV2/GenTickDFT.lean#L18) · [`three`](../BSV2/GenTickDFT.lean#L27) · [`radix`](../BSV2/GenTickDFT.lean#L42) |
| [GenTickEntry](../BSV2/GenTickEntry.lean) | [`Entry.scope`](../BSV2/GenTickEntry.lean#L20) · [`Entry.congr`](../BSV2/GenTickEntry.lean#L24) · [`Entry.cases`](../BSV2/GenTickEntry.lean#L27) · [`Tape.scope`](../BSV2/GenTickEntry.lean#L48) · [`Tape.congr`](../BSV2/GenTickEntry.lean#L53) |
| [GenTickFibres](../BSV2/GenTickFibres.lean) | [`Room.fibres_fin`](../BSV2/GenTickFibres.lean#L14) |
| [GenTickJoin](../BSV2/GenTickJoin.lean) | [`Entry.inl`](../BSV2/GenTickJoin.lean#L17) · [`Entry.inr`](../BSV2/GenTickJoin.lean#L22) · [`run_both`](../BSV2/GenTickJoin.lean#L27) · [`Tape.join`](../BSV2/GenTickJoin.lean#L41) |
| [GenTickOdd](../BSV2/GenTickOdd.lean) | [`Rotor.odd`](../BSV2/GenTickOdd.lean#L18) |
| [GenTickPaired](../BSV2/GenTickPaired.lean) | [`Plus.paired`](../BSV2/GenTickPaired.lean#L18) |
| [GenTickPairIndex](../BSV2/GenTickPairIndex.lean) | [`Book.Known.finVal`](../BSV2/GenTickPairIndex.lean#L16) · [`Book.merge`](../BSV2/GenTickPairIndex.lean#L19) · [`Book.zip`](../BSV2/GenTickPairIndex.lean#L25) · [`Book.unshuffle`](../BSV2/GenTickPairIndex.lean#L33) |
| [GenTickPartial](../BSV2/GenTickPartial.lean) | [`Book.Picks.connect`](../BSV2/GenTickPartial.lean#L22) · [`Tape.partialAdd`](../BSV2/GenTickPartial.lean#L40) |
| [GenTickPorts](../BSV2/GenTickPorts.lean) | [`Book.Sends.pull`](../BSV2/GenTickPorts.lean#L17) · [`takeAdd`](../BSV2/GenTickPorts.lean#L32) · [`putAdd`](../BSV2/GenTickPorts.lean#L42) · [`diagAdd`](../BSV2/GenTickPorts.lean#L56) |
| [GenTickPower](../BSV2/GenTickPower.lean) | [`radix_size`](../BSV2/GenTickPower.lean#L16) · [`Tape.power`](../BSV2/GenTickPower.lean#L23) |
| [GenTickRaw](../BSV2/GenTickRaw.lean) | [`Elt.raw`](../BSV2/GenTickRaw.lean#L22) · [`Ext.poly`](../BSV2/GenTickRaw.lean#L27) · [`Book.Maybe.encoded`](../BSV2/GenTickRaw.lean#L38) |
| [GenTickRelease](../BSV2/GenTickRelease.lean) | [`Room.release`](../BSV2/GenTickRelease.lean#L16) · [`Book.Values.join`](../BSV2/GenTickRelease.lean#L36) · [`Book.swap_sum`](../BSV2/GenTickRelease.lean#L53) |
| [GenTickRequest](../BSV2/GenTickRequest.lean) | [`Elt.argument`](../BSV2/GenTickRequest.lean#L15) · [`Entry.argument`](../BSV2/GenTickRequest.lean#L22) · [`index`](../BSV2/GenTickRequest.lean#L36) · [`invoke`](../BSV2/GenTickRequest.lean#L45) |
| [GenTickRotor](../BSV2/GenTickRotor.lean) | [`Elt.inv_unique`](../BSV2/GenTickRotor.lean#L22) · [`Book.Values.sum`](../BSV2/GenTickRotor.lean#L29) · [`scope`](../BSV2/GenTickRotor.lean#L44) · [`mirror`](../BSV2/GenTickRotor.lean#L48) · [`inv`](../BSV2/GenTickRotor.lean#L56) · [`axis`](../BSV2/GenTickRotor.lean#L61) |
| [GenTickRows](../BSV2/GenTickRows.lean) | [`Room.fibres`](../BSV2/GenTickRows.lean#L13) |
| [GenTickScale](../BSV2/GenTickScale.lean) | [`Book.Mates.scaler`](../BSV2/GenTickScale.lean#L18) · [`Tape.weighted_unit`](../BSV2/GenTickScale.lean#L26) · [`Tape.weighted`](../BSV2/GenTickScale.lean#L43) |
| [GenTickSeq](../BSV2/GenTickSeq.lean) | [`seq`](../BSV2/GenTickSeq.lean#L16) · [`idle`](../BSV2/GenTickSeq.lean#L35) · [`grow`](../BSV2/GenTickSeq.lean#L46) · [`duration`](../BSV2/GenTickSeq.lean#L53) |
| [GenTickSpace](../BSV2/GenTickSpace.lean) | [`Tape.embedded`](../BSV2/GenTickSpace.lean#L16) · [`Tape.inplace`](../BSV2/GenTickSpace.lean#L38) · [`congr`](../BSV2/GenTickSpace.lean#L43) · [`seq`](../BSV2/GenTickSpace.lean#L47) · [`grow`](../BSV2/GenTickSpace.lean#L54) · [`transport`](../BSV2/GenTickSpace.lean#L58) |
| [GenTickSpan](../BSV2/GenTickSpan.lean) | [`Room.atLink`](../BSV2/GenTickSpan.lean#L15) · [`span_next`](../BSV2/GenTickSpan.lean#L41) |
| [GenTickSpanBatch](../BSV2/GenTickSpanBatch.lean) | [`reach_bound`](../BSV2/GenTickSpanBatch.lean#L16) · [`reach_all`](../BSV2/GenTickSpanBatch.lean#L23) · [`Calc.reach`](../BSV2/GenTickSpanBatch.lean#L27) · [`Room.span`](../BSV2/GenTickSpanBatch.lean#L31) |
| [GenTickTransport](../BSV2/GenTickTransport.lean) | [`Entry.relabel`](../BSV2/GenTickTransport.lean#L16) · [`run_along`](../BSV2/GenTickTransport.lean#L22) · [`Tape.transport`](../BSV2/GenTickTransport.lean#L35) |
| [GenTickTwoBanks](../BSV2/GenTickTwoBanks.lean) | [`Banks.mul`](../BSV2/GenTickTwoBanks.lean#L23) · [`Banks.change`](../BSV2/GenTickTwoBanks.lean#L34) · [`Banks.diagonal`](../BSV2/GenTickTwoBanks.lean#L37) · [`Banks.release`](../BSV2/GenTickTwoBanks.lean#L47) |
| [GenUnitOps](../BSV2/GenUnitOps.lean) | [`UnitOps.scope`](../BSV2/GenUnitOps.lean#L19) · [`Elt.inverse`](../BSV2/GenUnitOps.lean#L23) · [`Elt.isUnit`](../BSV2/GenUnitOps.lean#L26) · [`Elt.neg`](../BSV2/GenUnitOps.lean#L31) · [`unit_formula`](../BSV2/GenUnitOps.lean#L34) · [`lifted_ops`](../BSV2/GenUnitOps.lean#L43) |
| [GenUsable](../BSV2/GenUsable.lean) | [`Calc.dvd`](../BSV2/GenUsable.lean#L9) · [`Calc.prime`](../BSV2/GenUsable.lean#L19) · [`Calc.usable`](../BSV2/GenUsable.lean#L31) |
| [GenVanderCompile](../BSV2/GenVanderCompile.lean) | [`Ready.bank`](../BSV2/GenVanderCompile.lean#L12) |
| [GenVanderPower](../BSV2/GenVanderPower.lean) | [`triangular`](../BSV2/GenVanderPower.lean#L15) · [`Ready.falling`](../BSV2/GenVanderPower.lean#L21) · [`Ready.rising`](../BSV2/GenVanderPower.lean#L27) |
| [GenVanderStreams](../BSV2/GenVanderStreams.lean) | [`digits`](../BSV2/GenVanderStreams.lean#L14) · [`streams`](../BSV2/GenVanderStreams.lean#L22) |
| [GenVanderTable](../BSV2/GenVanderTable.lean) | [`table_rect`](../BSV2/GenVanderTable.lean#L17) |
| [GenVector](../BSV2/GenVector.lean) | [`Next.step`](../BSV2/GenVector.lean#L15) · [`Calc.history`](../BSV2/GenVector.lean#L44) · [`Calc.vector`](../BSV2/GenVector.lean#L61) |
| [GenWeightExec](../BSV2/GenWeightExec.lean) | [`Case.weight_bound`](../BSV2/GenWeightExec.lean#L10) · [`weight_exec_at`](../BSV2/GenWeightExec.lean#L27) · [`weight_exec`](../BSV2/GenWeightExec.lean#L45) · [`Case.weight_fit_at`](../BSV2/GenWeightExec.lean#L51) · [`Case.weight_fit`](../BSV2/GenWeightExec.lean#L60) |
| [GenWeightRun](../BSV2/GenWeightRun.lean) | [`Setup.weight`](../BSV2/GenWeightRun.lean#L10) |
| [GenWeightTable](../BSV2/GenWeightTable.lean) | [`Setup.groups`](../BSV2/GenWeightTable.lean#L20) · [`Setup.weightSize`](../BSV2/GenWeightTable.lean#L26) · [`Setup.weights`](../BSV2/GenWeightTable.lean#L31) · [`weight_index`](../BSV2/GenWeightTable.lean#L47) · [`weight_read`](../BSV2/GenWeightTable.lean#L56) |
| [GenWeightWord](../BSV2/GenWeightWord.lean) | [`Setup.weightWord`](../BSV2/GenWeightWord.lean#L20) · [`packed_weight`](../BSV2/GenWeightWord.lean#L43) |
| [LunaEdgesWeight](../BSV2/LunaEdgesWeight.lean) | [`fine_two`](../BSV2/LunaEdgesWeight.lean#L12) · [`fine_H`](../BSV2/LunaEdgesWeight.lean#L17) · [`fine_L`](../BSV2/LunaEdgesWeight.lean#L22) · [`fine_ell`](../BSV2/LunaEdgesWeight.lean#L27) · [`fine_le`](../BSV2/LunaEdgesWeight.lean#L38) · [`fine_setup`](../BSV2/LunaEdgesWeight.lean#L62) · [`fine_height`](../BSV2/LunaEdgesWeight.lean#L74) · [`fine_small_height`](../BSV2/LunaEdgesWeight.lean#L80) · [`fine_span`](../BSV2/LunaEdgesWeight.lean#L84) |
| [LunaEdgesWeightRun](../BSV2/LunaEdgesWeightRun.lean) | [`fine_weightSize_le`](../BSV2/LunaEdgesWeightRun.lean#L10) · [`fine_weightSize_succ`](../BSV2/LunaEdgesWeightRun.lean#L25) · [`fine_weight_run`](../BSV2/LunaEdgesWeightRun.lean#L36) |
| [LunaMovesAtlasPoint](../BSV2/LunaMovesAtlasPoint.lean) | [`Atlas.Point.move`](../BSV2/LunaMovesAtlasPoint.lean#L14) |
| [LunaMovesCalcAdjacent](../BSV2/LunaMovesCalcAdjacent.lean) | [`codeStep_fin_iff`](../BSV2/LunaMovesCalcAdjacent.lean#L11) · [`codeStep_decode_iff`](../BSV2/LunaMovesCalcAdjacent.lean#L23) · [`Detect.moveStepTest`](../BSV2/LunaMovesCalcAdjacent.lean#L29) · [`codeAdjacent_decode_iff`](../BSV2/LunaMovesCalcAdjacent.lean#L35) · [`Detect.moveAdjacent`](../BSV2/LunaMovesCalcAdjacent.lean#L51) |
| [LunaMovesCalcAll](../BSV2/LunaMovesCalcAll.lean) | [`Detect.forallLt`](../BSV2/LunaMovesCalcAll.lean#L8) · [`codeDecode_all_none_iff`](../BSV2/LunaMovesCalcAll.lean#L19) · [`Detect.moveAllNone`](../BSV2/LunaMovesCalcAll.lean#L27) |
| [LunaMovesCalcChoices](../BSV2/LunaMovesCalcChoices.lean) | [`Detect.moveChoicesOf`](../BSV2/LunaMovesCalcChoices.lean#L11) · [`Detect.moveChoices`](../BSV2/LunaMovesCalcChoices.lean#L28) |
| [LunaMovesCalcDigit](../BSV2/LunaMovesCalcDigit.lean) | [`Calc.moveDigit`](../BSV2/LunaMovesCalcDigit.lean#L12) · [`moveDigit_lt`](../BSV2/LunaMovesCalcDigit.lean#L22) · [`moveDigit_eq`](../BSV2/LunaMovesCalcDigit.lean#L25) |
| [LunaMovesCalcSelected](../BSV2/LunaMovesCalcSelected.lean) | [`selectedChanges_iff_axis`](../BSV2/LunaMovesCalcSelected.lean#L8) · [`Detect.moveSelected`](../BSV2/LunaMovesCalcSelected.lean#L22) |
| [LunaMovesCalcTests](../BSV2/LunaMovesCalcTests.lean) | [`Detect.moveNone`](../BSV2/LunaMovesCalcTests.lean#L9) · [`Detect.moveSome`](../BSV2/LunaMovesCalcTests.lean#L17) · [`Detect.moveAxis`](../BSV2/LunaMovesCalcTests.lean#L26) |
| [LunaMovesFlatWideGet](../BSV2/LunaMovesFlatWideGet.lean) | [`SourceRuns.build_wide`](../BSV2/LunaMovesFlatWideGet.lean#L11) · [`SourceRuns.get_wide`](../BSV2/LunaMovesFlatWideGet.lean#L39) |
| [LunaMovesLower](../BSV2/LunaMovesLower.lean) | [`lower_paired_eq`](../BSV2/LunaMovesLower.lean#L8) · [`Edges.lowerKnown`](../BSV2/LunaMovesLower.lean#L29) |
| [LunaMovesNormal](../BSV2/LunaMovesNormal.lean) | [`Atlas.Pairing.normalTest`](../BSV2/LunaMovesNormal.lean#L13) · [`Atlas.Pairing.changeTest`](../BSV2/LunaMovesNormal.lean#L30) |
| [LunaMovesPairLink](../BSV2/LunaMovesPairLink.lean) | [`lower_paired_ne_iff`](../BSV2/LunaMovesPairLink.lean#L8) · [`pairPlan_next_link`](../BSV2/LunaMovesPairLink.lean#L25) |
| [LunaMovesShearChoices](../BSV2/LunaMovesShearChoices.lean) | [`Atlas.Pairing.choicesTest`](../BSV2/LunaMovesShearChoices.lean#L13) |
| [LunaMovesVDense](../BSV2/LunaMovesVDense.lean) | [`Point.tickSource`](../BSV2/LunaMovesVDense.lean#L18) · [`Point.tickSourceNumber`](../BSV2/LunaMovesVDense.lean#L25) · [`Point.tickScale`](../BSV2/LunaMovesVDense.lean#L35) |
| [LunaMovesVDenseRaw](../BSV2/LunaMovesVDenseRaw.lean) | [`zerosStrip`](../BSV2/LunaMovesVDenseRaw.lean#L12) · [`Elt.rawDouble`](../BSV2/LunaMovesVDenseRaw.lean#L19) · [`Ext.polyDouble`](../BSV2/LunaMovesVDenseRaw.lean#L41) |
| [LunaReachDecode](../BSV2/LunaReachDecode.lean) | [`Atlas.pointDecode`](../BSV2/LunaReachDecode.lean#L10) |
| [LunaReachEntry](../BSV2/LunaReachEntry.lean) | [`Visible.parallelEntry`](../BSV2/LunaReachEntry.lean#L18) · [`Visible.parallelEntryCalc`](../BSV2/LunaReachEntry.lean#L34) |
| [LunaReachGenericEquivalent](../BSV2/LunaReachGenericEquivalent.lean) | [`LocalTables.ofVisible`](../BSV2/LunaReachGenericEquivalent.lean#L15) |
| [LunaReachGenericVisible](../BSV2/LunaReachGenericVisible.lean) | [`visible`](../BSV2/LunaReachGenericVisible.lean#L45) · [`run`](../BSV2/LunaReachGenericVisible.lean#L53) |
| [LunaReachMono](../BSV2/LunaReachMono.lean) | [`Visible.parallelScale`](../BSV2/LunaReachMono.lean#L17) |
| [LunaReachNetArity](../BSV2/LunaReachNetArity.lean) | [`calcMax`](../BSV2/LunaReachNetArity.lean#L13) · [`Atlas.maxArity`](../BSV2/LunaReachNetArity.lean#L17) |
| [LunaReachVDensePoint](../BSV2/LunaReachVDensePoint.lean) | [`Atlas.pointOfNumber`](../BSV2/LunaReachVDensePoint.lean#L10) · [`Atlas.pointOfDigits`](../BSV2/LunaReachVDensePoint.lean#L17) |
| [LunaReachVDenseVolume](../BSV2/LunaReachVDenseVolume.lean) | [`Atlas.volumeCalc`](../BSV2/LunaReachVDenseVolume.lean#L10) |
| [LunaReachVDenseVolumeSelect](../BSV2/LunaReachVDenseVolumeSelect.lean) | [`selectedVolume_le`](../BSV2/LunaReachVDenseVolumeSelect.lean#L7) · [`selectedVolume_wide`](../BSV2/LunaReachVDenseVolumeSelect.lean#L16) |
| [LunaReachWeight](../BSV2/LunaReachWeight.lean) | [`Atlas.radixWeight`](../BSV2/LunaReachWeight.lean#L10) |
| [LunaScaleBound](../BSV2/LunaScaleBound.lean) | [`scaleWeight_le`](../BSV2/LunaScaleBound.lean#L6) · [`scaleWeight_bound`](../BSV2/LunaScaleBound.lean#L21) · [`scaleWeight_wide`](../BSV2/LunaScaleBound.lean#L25) |
| [LunaScaleChoiceDefs](../BSV2/LunaScaleChoiceDefs.lean) | [`Calc.log2Bound`](../BSV2/LunaScaleChoiceDefs.lean#L8) · [`points_lt_height`](../BSV2/LunaScaleChoiceDefs.lean#L34) · [`heightJ_le`](../BSV2/LunaScaleChoiceDefs.lean#L38) · [`betaJ_le`](../BSV2/LunaScaleChoiceDefs.lean#L44) |
| [LunaScaleFlatLocalBridge](../BSV2/LunaScaleFlatLocalBridge.lean) | [`LocalWords.ofSource`](../BSV2/LunaScaleFlatLocalBridge.lean#L17) |
| [LunaScaleFlatLocalRows](../BSV2/LunaScaleFlatLocalRows.lean) | [`digit_bound`](../BSV2/LunaScaleFlatLocalRows.lean#L15) · [`localCell_lt`](../BSV2/LunaScaleFlatLocalRows.lean#L22) · [`localCell_get`](../BSV2/LunaScaleFlatLocalRows.lean#L29) · [`localWords_read`](../BSV2/LunaScaleFlatLocalRows.lean#L61) · [`LocalWords.tables`](../BSV2/LunaScaleFlatLocalRows.lean#L76) |
| [LunaScaleFlatLocalSource](../BSV2/LunaScaleFlatLocalSource.lean) | [`SourceRuns.table`](../BSV2/LunaScaleFlatLocalSource.lean#L13) |
| [LunaScaleGridArity](../BSV2/LunaScaleGridArity.lean) | [`axis_card_old`](../BSV2/LunaScaleGridArity.lean#L10) · [`padded_arity`](../BSV2/LunaScaleGridArity.lean#L15) · [`paddedAtlas`](../BSV2/LunaScaleGridArity.lean#L49) |
| [LunaScaleGridAtlas](../BSV2/LunaScaleGridAtlas.lean) | [`axis_card_new`](../BSV2/LunaScaleGridAtlas.lean#L18) · [`padded_bound`](../BSV2/LunaScaleGridAtlas.lean#L22) · [`Calc.padded`](../BSV2/LunaScaleGridAtlas.lean#L25) · [`short_padded`](../BSV2/LunaScaleGridAtlas.lean#L33) · [`padKeys_old`](../BSV2/LunaScaleGridAtlas.lean#L44) · [`padKeys_new`](../BSV2/LunaScaleGridAtlas.lean#L49) |
| [LunaScaleGridEntry](../BSV2/LunaScaleGridEntry.lean) | [`Entry.reindex`](../BSV2/LunaScaleGridEntry.lean#L12) · [`Entry.idle`](../BSV2/LunaScaleGridEntry.lean#L35) |
| [LunaScaleGridPoint](../BSV2/LunaScaleGridPoint.lean) | [`padded_point`](../BSV2/LunaScaleGridPoint.lean#L12) · [`projected_point`](../BSV2/LunaScaleGridPoint.lean#L35) |
| [LunaScaleGridTables](../BSV2/LunaScaleGridTables.lean) | [`LocalTables.pad`](../BSV2/LunaScaleGridTables.lean#L15) |
| [LunaScaleGridVisible](../BSV2/LunaScaleGridVisible.lean) | [`padded_query`](../BSV2/LunaScaleGridVisible.lean#L15) · [`padded_visible`](../BSV2/LunaScaleGridVisible.lean#L60) |
| [LunaScaleMonomial](../BSV2/LunaScaleMonomial.lean) | [`Visible.monoPoint`](../BSV2/LunaScaleMonomial.lean#L17) · [`Visible.scaleAt`](../BSV2/LunaScaleMonomial.lean#L29) |
| [LunaScaleRoot](../BSV2/LunaScaleRoot.lean) | [`Calc.sparseRoot`](../BSV2/LunaScaleRoot.lean#L10) · [`Detect.sparseRootFits`](../BSV2/LunaScaleRoot.lean#L25) |
| [LunaScaleWeights](../BSV2/LunaScaleWeights.lean) | [`Detect.sparseValid`](../BSV2/LunaScaleWeights.lean#L13) · [`Calc.scaleWeight`](../BSV2/LunaScaleWeights.lean#L28) · [`strip_scaleWeights`](../BSV2/LunaScaleWeights.lean#L39) |
| [LunaSectionLambdaFunctional](../BSV2/LunaSectionLambdaFunctional.lean) | [`stored_bit`](../BSV2/LunaSectionLambdaFunctional.lean#L11) · [`stored_functional`](../BSV2/LunaSectionLambdaFunctional.lean#L33) |
| [LunaSectionLambdaRead](../BSV2/LunaSectionLambdaRead.lean) | [`storedCoeff_eq`](../BSV2/LunaSectionLambdaRead.lean#L15) |
| [LunaSectionVDenseAddresses](../BSV2/LunaSectionVDenseAddresses.lean) | [`Atlas.fillAddresses`](../BSV2/LunaSectionVDenseAddresses.lean#L11) |
| [LunaSectionVDenseAtlas](../BSV2/LunaSectionVDenseAtlas.lean) | [`selected`](../BSV2/LunaSectionVDenseAtlas.lean#L25) · [`Visible.selectedSlice`](../BSV2/LunaSectionVDenseAtlas.lean#L29) · [`Visible.selected`](../BSV2/LunaSectionVDenseAtlas.lean#L46) |
| [LunaSectionVDenseBlocks](../BSV2/LunaSectionVDenseBlocks.lean) | [`Task.fillBlocks`](../BSV2/LunaSectionVDenseBlocks.lean#L16) |
| [LunaSectionVDenseRows](../BSV2/LunaSectionVDenseRows.lean) | [`Task.fillRowsWide`](../BSV2/LunaSectionVDenseRows.lean#L13) |
| [LunaSectionVDenseSpec](../BSV2/LunaSectionVDenseSpec.lean) | [`Strip.capture`](../BSV2/LunaSectionVDenseSpec.lean#L9) · [`Task.fillRowsSpec`](../BSV2/LunaSectionVDenseSpec.lean#L22) |
| [LunaSectionVDenseStrip](../BSV2/LunaSectionVDenseStrip.lean) | [`scope`](../BSV2/LunaSectionVDenseStrip.lean#L12) · [`taskAt`](../BSV2/LunaSectionVDenseStrip.lean#L18) |
| [LunaSelectGridEmptyTables](../BSV2/LunaSelectGridEmptyTables.lean) | [`pieceSchedule_idlePiece`](../BSV2/LunaSelectGridEmptyTables.lean#L14) · [`LocalTables.pieces1`](../BSV2/LunaSelectGridEmptyTables.lean#L19) |
| [LunaSelectVDenseLedgerTask](../BSV2/LunaSelectVDenseLedgerTask.lean) | [`Visible.ledgerTask`](../BSV2/LunaSelectVDenseLedgerTask.lean#L25) |

## `BSV2.RAM.Gen.Atlas`

| 源码 | 声明 |
|---|---|
| [LunaSectionMapsGen](../BSV2/LunaSectionMapsGen.lean) | [`Visible.sectionMonoMap`](../BSV2/LunaSectionMapsGen.lean#L14) |
| [LunaSectionPerm](../BSV2/LunaSectionPerm.lean) | [`sectionPointOfPlans`](../BSV2/LunaSectionPerm.lean#L12) |
| [LunaSectionVisible](../BSV2/LunaSectionVisible.lean) | [`Visible.sectionMonoEntry`](../BSV2/LunaSectionVisible.lean#L16) |
| [LunaSelectGenericAnswer](../BSV2/LunaSelectGenericAnswer.lean) | [`Visible.shearAnswerAt`](../BSV2/LunaSelectGenericAnswer.lean#L30) · [`Visible.monoAnswerAt`](../BSV2/LunaSelectGenericAnswer.lean#L45) |
| [LunaSelectGenericMono](../BSV2/LunaSelectGenericMono.lean) | [`Visible.monoCandidateAt`](../BSV2/LunaSelectGenericMono.lean#L20) · [`Visible.monoDestinationAt`](../BSV2/LunaSelectGenericMono.lean#L29) · [`Visible.monoCoefficientAt`](../BSV2/LunaSelectGenericMono.lean#L42) |
| [LunaSelectGenericShear](../BSV2/LunaSelectGenericShear.lean) | [`Visible.shearCandidateAt`](../BSV2/LunaSelectGenericShear.lean#L16) · [`Visible.shearDestinationAt`](../BSV2/LunaSelectGenericShear.lean#L31) |
| [LunaSelectGenericShearCoeff](../BSV2/LunaSelectGenericShearCoeff.lean) | [`Visible.shearCoefficientAt`](../BSV2/LunaSelectGenericShearCoeff.lean#L16) |
| [LunaSelectVDenseRows](../BSV2/LunaSelectVDenseRows.lean) | [`Visible.rows`](../BSV2/LunaSelectVDenseRows.lean#L14) |

## `BSV2.RAM.Gen.Case`

| 源码 | 声明 |
|---|---|
| [LunaEdgesWeightExec](../BSV2/LunaEdgesWeightExec.lean) | [`fine_le_limit`](../BSV2/LunaEdgesWeightExec.lean#L8) · [`fine_time`](../BSV2/LunaEdgesWeightExec.lean#L19) · [`fine_weight_exec`](../BSV2/LunaEdgesWeightExec.lean#L31) · [`fine_le_HEL`](../BSV2/LunaEdgesWeightExec.lean#L67) · [`fine_cost_le_HEL`](../BSV2/LunaEdgesWeightExec.lean#L78) |

## `BSV2.RAM.Gen.Elt`

| 源码 | 声明 |
|---|---|
| [GenMultiply](../BSV2/GenMultiply.lean) | [`mul`](../BSV2/GenMultiply.lean#L10) · [`pow`](../BSV2/GenMultiply.lean#L23) · [`powConst`](../BSV2/GenMultiply.lean#L30) · [`towers`](../BSV2/GenMultiply.lean#L33) |

## `BSV2.RAM.Gen.FlatMeta`

| 源码 | 声明 |
|---|---|
| [LunaReachFlatMeta](../BSV2/LunaReachFlatMeta.lean) | [`words_length`](../BSV2/LunaReachFlatMeta.lean#L21) · [`words_groups`](../BSV2/LunaReachFlatMeta.lean#L24) · [`words_rank`](../BSV2/LunaReachFlatMeta.lean#L27) · [`words_axis`](../BSV2/LunaReachFlatMeta.lean#L30) · [`words_coeff`](../BSV2/LunaReachFlatMeta.lean#L35) · [`from_values`](../BSV2/LunaReachFlatMeta.lean#L40) · [`from_memory`](../BSV2/LunaReachFlatMeta.lean#L46) · [`length_calc`](../BSV2/LunaReachFlatMeta.lean#L53) · [`groups_calc`](../BSV2/LunaReachFlatMeta.lean#L57) · [`rank_calc`](../BSV2/LunaReachFlatMeta.lean#L61) · [`axis_calc`](../BSV2/LunaReachFlatMeta.lean#L66) · [`coeffs`](../BSV2/LunaReachFlatMeta.lean#L77) · [`extension`](../BSV2/LunaReachFlatMeta.lean#L87) · [`atlas`](../BSV2/LunaReachFlatMeta.lean#L92) |

## `BSV2.RAM.Gen.LambdaTable`

| 源码 | 声明 |
|---|---|
| [LambdaConstruction](../BSV2/LambdaConstruction.lean) | [`extension_time`](../BSV2/LambdaConstruction.lean#L12) · [`coefficient_time`](../BSV2/LambdaConstruction.lean#L31) |
| [LambdaCost](../BSV2/LambdaCost.lean) | [`local_factors`](../BSV2/LambdaCost.lean#L13) · [`size`](../BSV2/LambdaCost.lean#L34) · [`emit`](../BSV2/LambdaCost.lean#L50) |
| [LambdaDesign](../BSV2/LambdaDesign.lean) | [`emit_design`](../BSV2/LambdaDesign.lean#L10) · [`writes_design`](../BSV2/LambdaDesign.lean#L23) · [`construct_extension`](../BSV2/LambdaDesign.lean#L36) |
| [LambdaInput](../BSV2/LambdaInput.lean) | [`start_ok`](../BSV2/LambdaInput.lean#L16) · [`of_root`](../BSV2/LambdaInput.lean#L45) |
| [LambdaPaper](../BSV2/LambdaPaper.lean) | [`functional_card`](../BSV2/LambdaPaper.lean#L14) · [`lambda_lemma`](../BSV2/LambdaPaper.lean#L28) |
| [LambdaScope](../BSV2/LambdaScope.lean) | [`base_two`](../BSV2/LambdaScope.lean#L20) · [`base_le`](../BSV2/LambdaScope.lean#L23) · [`short_height`](../BSV2/LambdaScope.lean#L46) · [`calc_height`](../BSV2/LambdaScope.lean#L50) · [`setup`](../BSV2/LambdaScope.lean#L53) · [`span`](../BSV2/LambdaScope.lean#L68) |
| [LambdaSearch](../BSV2/LambdaSearch.lean) | [`setup_time_le`](../BSV2/LambdaSearch.lean#L12) · [`setup_subpower`](../BSV2/LambdaSearch.lean#L28) |
| [LambdaSubpower](../BSV2/LambdaSubpower.lean) | [`subpower_of_padding`](../BSV2/LambdaSubpower.lean#L11) · [`local_limit`](../BSV2/LambdaSubpower.lean#L38) · [`local_subpower`](../BSV2/LambdaSubpower.lean#L52) |
| [LambdaTight](../BSV2/LambdaTight.lean) | [`start_short`](../BSV2/LambdaTight.lean#L13) · [`short_local`](../BSV2/LambdaTight.lean#L31) · [`poly_add`](../BSV2/LambdaTight.lean#L45) · [`short_program`](../BSV2/LambdaTight.lean#L57) |
| [LambdaUniformCost](../BSV2/LambdaUniformCost.lean) | [`local_absorb`](../BSV2/LambdaUniformCost.lean#L11) · [`period_absorb`](../BSV2/LambdaUniformCost.lean#L22) · [`period_little`](../BSV2/LambdaUniformCost.lean#L31) · [`weight_fit`](../BSV2/LambdaUniformCost.lean#L43) |

## `BSV2.RAM.Gen.ListedGrid`

| 源码 | 声明 |
|---|---|
| [ListedGridBind](../BSV2/ListedGridBind.lean) | [`Writer.bind`](../BSV2/ListedGridBind.lean#L17) · [`Writer.append`](../BSV2/ListedGridBind.lean#L28) |
| [ListedGridBlocks](../BSV2/ListedGridBlocks.lean) | [`Writer.blocks`](../BSV2/ListedGridBlocks.lean#L15) |
| [ListedGridBuild](../BSV2/ListedGridBuild.lean) | [`of_run`](../BSV2/ListedGridBuild.lean#L34) · [`selected_count`](../BSV2/ListedGridBuild.lean#L50) |
| [ListedGridDirect](../BSV2/ListedGridDirect.lean) | [`Writer.direct`](../BSV2/ListedGridDirect.lean#L16) |
| [ListedGridEvaluate](../BSV2/ListedGridEvaluate.lean) | [`Sequence.tick`](../BSV2/ListedGridEvaluate.lean#L33) · [`Sequence.tick_cost`](../BSV2/ListedGridEvaluate.lean#L39) · [`Sequence.action`](../BSV2/ListedGridEvaluate.lean#L49) · [`Sequence.cost`](../BSV2/ListedGridEvaluate.lean#L54) |
| [ListedGridExtract](../BSV2/ListedGridExtract.lean) | [`saved_output`](../BSV2/ListedGridExtract.lean#L24) |
| [ListedGridGenerate](../BSV2/ListedGridGenerate.lean) | [`builds`](../BSV2/ListedGridGenerate.lean#L26) |
| [ListedGridImage](../BSV2/ListedGridImage.lean) | [`readAs_eq`](../BSV2/ListedGridImage.lean#L36) |
| [ListedGridLedger](../BSV2/ListedGridLedger.lean) | [`denseLen_calc`](../BSV2/ListedGridLedger.lean#L17) · [`ledger_writer`](../BSV2/ListedGridLedger.lean#L25) |
| [ListedGridLimits](../BSV2/ListedGridLimits.lean) | [`Builds.listed`](../BSV2/ListedGridLimits.lean#L36) |
| [ListedGridMono](../BSV2/ListedGridMono.lean) | [`MonoList.action`](../BSV2/ListedGridMono.lean#L38) · [`MonoList.cost`](../BSV2/ListedGridMono.lean#L58) |
| [ListedGridMonoRows](../BSV2/ListedGridMonoRows.lean) | [`Saved.self`](../BSV2/ListedGridMonoRows.lean#L17) · [`Saved.weaken`](../BSV2/ListedGridMonoRows.lean#L20) · [`Certified.saved`](../BSV2/ListedGridMonoRows.lean#L29) · [`row_end`](../BSV2/ListedGridMonoRows.lean#L34) · [`mono_ready`](../BSV2/ListedGridMonoRows.lean#L40) |
| [ListedGridMonoWriter](../BSV2/ListedGridMonoWriter.lean) | [`mono_writer`](../BSV2/ListedGridMonoWriter.lean#L14) |
| [ListedGridOrdinal](../BSV2/ListedGridOrdinal.lean) | [`MonoList.represents`](../BSV2/ListedGridOrdinal.lean#L42) · [`MonoList.size`](../BSV2/ListedGridOrdinal.lean#L51) · [`pages_represent`](../BSV2/ListedGridOrdinal.lean#L57) · [`Sequence.represents_tick`](../BSV2/ListedGridOrdinal.lean#L65) · [`Sequence.size_tick`](../BSV2/ListedGridOrdinal.lean#L71) · [`Sequence.represents`](../BSV2/ListedGridOrdinal.lean#L81) · [`Sequence.forward_size`](../BSV2/ListedGridOrdinal.lean#L87) |
| [ListedGridOriented](../BSV2/ListedGridOriented.lean) | [`Represents.oriented`](../BSV2/ListedGridOriented.lean#L24) · [`Sequence.oriented`](../BSV2/ListedGridOriented.lean#L35) · [`Sequence.gates`](../BSV2/ListedGridOriented.lean#L41) |
| [ListedGridPaper](../BSV2/ListedGridPaper.lean) | [`dense_of_shear`](../BSV2/ListedGridPaper.lean#L41) · [`dense_of_listing`](../BSV2/ListedGridPaper.lean#L52) · [`dense_prime_power`](../BSV2/ListedGridPaper.lean#L61) · [`dense_prime_power_of_listing`](../BSV2/ListedGridPaper.lean#L67) |
| [ListedGridParams](../BSV2/ListedGridParams.lean) | [`Writer.two`](../BSV2/ListedGridParams.lean#L17) · [`Writer.three`](../BSV2/ListedGridParams.lean#L28) · [`bank_writer`](../BSV2/ListedGridParams.lean#L40) |
| [ListedGridRank](../BSV2/ListedGridRank.lean) | [`rank_limit`](../BSV2/ListedGridRank.lean#L21) |
| [ListedGridRepresents](../BSV2/ListedGridRepresents.lean) | [`Represents.seq`](../BSV2/ListedGridRepresents.lean#L13) · [`Represents.play`](../BSV2/ListedGridRepresents.lean#L19) · [`numberMatrix_run`](../BSV2/ListedGridRepresents.lean#L31) · [`Represents.matrix`](../BSV2/ListedGridRepresents.lean#L37) · [`Represents.interpret`](../BSV2/ListedGridRepresents.lean#L44) |
| [ListedGridRow](../BSV2/ListedGridRow.lean) | [`dense_stride`](../BSV2/ListedGridRow.lean#L28) · [`write_row`](../BSV2/ListedGridRow.lean#L32) |
| [ListedGridSequence](../BSV2/ListedGridSequence.lean) | [`sequence_writer`](../BSV2/ListedGridSequence.lean#L31) |
| [ListedGridSlice](../BSV2/ListedGridSlice.lean) | [`Slice.correct`](../BSV2/ListedGridSlice.lean#L39) · [`Slice.gates`](../BSV2/ListedGridSlice.lean#L50) |
| [ListedGridTick](../BSV2/ListedGridTick.lean) | [`tickWords_calc`](../BSV2/ListedGridTick.lean#L27) · [`tick_writer`](../BSV2/ListedGridTick.lean#L31) |
| [ListedGridWriter](../BSV2/ListedGridWriter.lean) | [`Writer.start`](../BSV2/ListedGridWriter.lean#L25) · [`Writer.scope`](../BSV2/ListedGridWriter.lean#L28) · [`Writer.weaken`](../BSV2/ListedGridWriter.lean#L33) · [`Kept.trans`](../BSV2/ListedGridWriter.lean#L39) · [`Writes.seq`](../BSV2/ListedGridWriter.lean#L43) |
| [LunaMovesVDenseSequence](../BSV2/LunaMovesVDenseSequence.lean) | [`synchronized_step`](../BSV2/LunaMovesVDenseSequence.lean#L16) · [`tickOp_eq`](../BSV2/LunaMovesVDenseSequence.lean#L27) · [`two_step`](../BSV2/LunaMovesVDenseSequence.lean#L38) · [`play_eq`](../BSV2/LunaMovesVDenseSequence.lean#L49) · [`play_feasible`](../BSV2/LunaMovesVDenseSequence.lean#L62) · [`play_net`](../BSV2/LunaMovesVDenseSequence.lean#L74) |
| [LunaRateNetAdj](../BSV2/LunaRateNetAdj.lean) | [`size_reverseNet`](../BSV2/LunaRateNetAdj.lean#L14) · [`run_reverseNet`](../BSV2/LunaRateNetAdj.lean#L17) · [`run_orientNet`](../BSV2/LunaRateNetAdj.lean#L24) · [`size_orientNet`](../BSV2/LunaRateNetAdj.lean#L29) · [`run_ordinalOrient`](../BSV2/LunaRateNetAdj.lean#L37) · [`size_ordinalOrient`](../BSV2/LunaRateNetAdj.lean#L42) |
| [LunaRateNetAdjBy](../BSV2/LunaRateNetAdjBy.lean) | [`length_ordinalList`](../BSV2/LunaRateNetAdjBy.lean#L13) · [`nodup_ordinalList`](../BSV2/LunaRateNetAdjBy.lean#L17) · [`toFinset_ordinalList`](../BSV2/LunaRateNetAdjBy.lean#L20) · [`size_reverseBy`](../BSV2/LunaRateNetAdjBy.lean#L29) · [`pairing_matrix`](../BSV2/LunaRateNetAdjBy.lean#L34) · [`run_reverseBy`](../BSV2/LunaRateNetAdjBy.lean#L45) · [`run_orientBy`](../BSV2/LunaRateNetAdjBy.lean#L60) · [`size_orientBy`](../BSV2/LunaRateNetAdjBy.lean#L67) |
| [LunaRateNetAdjCells](../BSV2/LunaRateNetAdjCells.lean) | [`codes_cells`](../BSV2/LunaRateNetAdjCells.lean#L17) · [`nodup_cells`](../BSV2/LunaRateNetAdjCells.lean#L21) · [`length_cells`](../BSV2/LunaRateNetAdjCells.lean#L24) · [`toFinset_cells`](../BSV2/LunaRateNetAdjCells.lean#L30) |
| [LunaReachVDenseBounds](../BSV2/LunaReachVDenseBounds.lean) | [`shearSize_bound`](../BSV2/LunaReachVDenseBounds.lean#L21) · [`tickSize_bound`](../BSV2/LunaReachVDenseBounds.lean#L28) · [`ticksSize_bound`](../BSV2/LunaReachVDenseBounds.lean#L51) |
| [LunaReachVDenseBoundsPoly](../BSV2/LunaReachVDenseBoundsPoly.lean) | [`absorbTranspose`](../BSV2/LunaReachVDenseBoundsPoly.lean#L13) · [`ticksSize_poly`](../BSV2/LunaReachVDenseBoundsPoly.lean#L23) |
| [LunaScaleNetHeader](../BSV2/LunaScaleNetHeader.lean) | [`word_writer`](../BSV2/LunaScaleNetHeader.lean#L9) · [`header_writer`](../BSV2/LunaScaleNetHeader.lean#L33) |
| [LunaScaleNetMono](../BSV2/LunaScaleNetMono.lean) | [`run_monoNet`](../BSV2/LunaScaleNetMono.lean#L17) · [`size_monoNet`](../BSV2/LunaScaleNetMono.lean#L25) |
| [LunaScaleNetOrdinal](../BSV2/LunaScaleNetOrdinal.lean) | [`size_ordinalMono`](../BSV2/LunaScaleNetOrdinal.lean#L19) · [`run_ordinalMono`](../BSV2/LunaScaleNetOrdinal.lean#L25) |
| [LunaSectionNetSelected](../BSV2/LunaSectionNetSelected.lean) | [`selected_writer`](../BSV2/LunaSectionNetSelected.lean#L21) |
| [LunaSectionNetSelectedCalc](../BSV2/LunaSectionNetSelectedCalc.lean) | [`selected_volume_pos`](../BSV2/LunaSectionNetSelectedCalc.lean#L11) · [`selected_calc`](../BSV2/LunaSectionNetSelectedCalc.lean#L18) |
| [LunaSectionNetSelectedRun](../BSV2/LunaSectionNetSelectedRun.lean) | [`selected_run`](../BSV2/LunaSectionNetSelectedRun.lean#L17) |
| [LunaSelectNetSize](../BSV2/LunaSelectNetSize.lean) | [`sequenceLength_le`](../BSV2/LunaSelectNetSize.lean#L17) · [`control_bound`](../BSV2/LunaSelectNetSize.lean#L44) · [`sequenceLength_bound`](../BSV2/LunaSelectNetSize.lean#L55) · [`sequenceLength_budget`](../BSV2/LunaSelectNetSize.lean#L67) |
| [LunaSelectNetSizeStride](../BSV2/LunaSelectNetSizeStride.lean) | [`bits_bound`](../BSV2/LunaSelectNetSizeStride.lean#L10) · [`width_bound`](../BSV2/LunaSelectNetSizeStride.lean#L13) · [`depth_bound`](../BSV2/LunaSelectNetSizeStride.lean#L18) · [`room_bound`](../BSV2/LunaSelectNetSizeStride.lean#L22) · [`stride_bound`](../BSV2/LunaSelectNetSizeStride.lean#L34) |
| [LunaSpaceNetShift](../BSV2/LunaSpaceNetShift.lean) | [`tickList_shift`](../BSV2/LunaSpaceNetShift.lean#L13) · [`Sequence.shift`](../BSV2/LunaSpaceNetShift.lean#L23) · [`Saved.extractSequence`](../BSV2/LunaSpaceNetShift.lean#L33) |
| [LunaSpaceNetShiftBase](../BSV2/LunaSpaceNetShiftBase.lean) | [`stored_shift`](../BSV2/LunaSpaceNetShiftBase.lean#L9) · [`pages_shift`](../BSV2/LunaSpaceNetShiftBase.lean#L15) · [`ledger_shift`](../BSV2/LunaSpaceNetShiftBase.lean#L23) |
| [LunaSpaceNetShiftRow](../BSV2/LunaSpaceNetShiftRow.lean) | [`atBase_add`](../BSV2/LunaSpaceNetShiftRow.lean#L8) · [`rowMap_shift`](../BSV2/LunaSpaceNetShiftRow.lean#L13) · [`rowNet_shift`](../BSV2/LunaSpaceNetShiftRow.lean#L17) · [`row_shift`](../BSV2/LunaSpaceNetShiftRow.lean#L26) · [`monoList_shift`](../BSV2/LunaSpaceNetShiftRow.lean#L34) |

## `BSV2.RAM.Gen.ListedGrid.DenseStorage`

| 源码 | 声明 |
|---|---|
| [LunaRateDenseStorageBudget](../BSV2/LunaRateDenseStorageBudget.lean) | [`builds_paper_layout`](../BSV2/LunaRateDenseStorageBudget.lean#L23) |
| [LunaRateDenseStorageGenerate](../BSV2/LunaRateDenseStorageGenerate.lean) | [`builds_layout`](../BSV2/LunaRateDenseStorageGenerate.lean#L28) · [`dense_prime_power_layout`](../BSV2/LunaRateDenseStorageGenerate.lean#L68) |
| [LunaRateDenseStorageLayout](../BSV2/LunaRateDenseStorageLayout.lean) | [`copy_layout`](../BSV2/LunaRateDenseStorageLayout.lean#L26) · [`Layout.pages`](../BSV2/LunaRateDenseStorageLayout.lean#L51) · [`Layout.read`](../BSV2/LunaRateDenseStorageLayout.lean#L59) |
| [LunaRateDenseUnitBound](../BSV2/LunaRateDenseUnitBound.lean) | [`fits_mono`](../BSV2/LunaRateDenseUnitBound.lean#L11) · [`physical_command_at`](../BSV2/LunaRateDenseUnitBound.lean#L26) |
| [LunaRateDenseUnitCore](../BSV2/LunaRateDenseUnitCore.lean) | [`fits_iff`](../BSV2/LunaRateDenseUnitCore.lean#L22) · [`physical_run`](../BSV2/LunaRateDenseUnitCore.lean#L51) · [`physical_command`](../BSV2/LunaRateDenseUnitCore.lean#L67) |
| [LunaRateDenseUnitPaper](../BSV2/LunaRateDenseUnitPaper.lean) | [`builds_physical_layout`](../BSV2/LunaRateDenseUnitPaper.lean#L25) |

## `BSV2.RAM.Gen.Radix`

| 源码 | 声明 |
|---|---|
| [GenRadixCut](../BSV2/GenRadixCut.lean) | [`first`](../BSV2/GenRadixCut.lean#L9) · [`last`](../BSV2/GenRadixCut.lean#L15) · [`power`](../BSV2/GenRadixCut.lean#L23) · [`cut_zero`](../BSV2/GenRadixCut.lean#L29) · [`same`](../BSV2/GenRadixCut.lean#L34) · [`cut_all`](../BSV2/GenRadixCut.lean#L39) · [`factor`](../BSV2/GenRadixCut.lean#L44) · [`cut_next`](../BSV2/GenRadixCut.lean#L48) |
| [GenRadixStage](../BSV2/GenRadixStage.lean) | [`zip_val`](../BSV2/GenRadixStage.lean#L12) · [`split_zip`](../BSV2/GenRadixStage.lean#L15) · [`initialAxes_at`](../BSV2/GenRadixStage.lean#L25) · [`step_at`](../BSV2/GenRadixStage.lean#L37) · [`advance`](../BSV2/GenRadixStage.lean#L42) |

## `BSV2.RAM.Gen.Slots`

| 源码 | 声明 |
|---|---|
| [GenSlotsCompute](../BSV2/GenSlotsCompute.lean) | [`constant_run`](../BSV2/GenSlotsCompute.lean#L10) |
| [GenSlotsIndex](../BSV2/GenSlotsIndex.lean) | [`mem`](../BSV2/GenSlotsIndex.lean#L23) · [`injective`](../BSV2/GenSlotsIndex.lean#L26) · [`run`](../BSV2/GenSlotsIndex.lean#L33) |
| [GenSlotsPadded](../BSV2/GenSlotsPadded.lean) | [`apply_padded`](../BSV2/GenSlotsPadded.lean#L17) · [`as_recovery`](../BSV2/GenSlotsPadded.lean#L27) |

## `BSV2.RAM.Gen.coord`

| 源码 | 声明 |
|---|---|
| [GenShift](../BSV2/GenShift.lean) | [`shift`](../BSV2/GenShift.lean#L9) |
