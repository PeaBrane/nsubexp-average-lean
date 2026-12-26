import Front.Separation
import Front.VisitRoot
import Front.NodeLeaf
import Front.RowCodeSize
import Front.RouteSpec
import Front.RouteTime
import Front.FiniteCompiler
import Front.JoinTime
import Front.CombineSpec
import Front.LeafCompiler
import Front.CompilerTransfer
import Front.RowTransfer
import Front.ProductSetup
import Front.TemplateTransfer
import Front.SetupTime
import Front.StreamTransfer
import Front.ChunkReads
import Front.SlotSum
import Front.SlotTime
import Front.RawQueries
import Front.FactorReads
import Front.RawTime
import Front.RowSerial
import Front.AppendBits
import Front.IndexBits
import Front.ReadSlots
import Front.TableAccess
import Front.TableAddress
import Front.DropView
import Front.LittleTime
import Front.Offset
import Front.TableTransfer
import Front.Tape
import Front.CompilerTime
import Front.WireReader
import Front.CellNumber
import Front.TapeFill
import Front.CertificateCode
import Front.Passes
import Front.BatchRead
import Front.RowTime
import Front.RankPass
import Front.Leaf
import Front.LayerSum
import Front.Complement
import Front.MapWidth
import Front.FullTree
import Front.Tree
import Front.Decrease
import Front.Masked
import Front.DecodeEquiv
import Front.PairSplit
import Front.RightSize
import Front.NodeCost
import Front.ExactSelectors
import Front.InitNode
import Front.Node

import Front.ReadBits
import Front.Shape
import Front.Entry
import Front.Widths
import Front.MapPoly
import Front.WordData
import Front.Reader
import Front.Slice
import Front.Scan
import Front.Zip
import Front.Gather
import Front.Room
import Front.Fold
import Front.Views
import Front.FactorPad
import Front.Fast
import Front.Fit

import Front.Fit
import Front.Exact
import Front.Capacity
import Front.Chunk
import Front.Certificate
import Front.Rows
import Front.Lift
import Front.Charge
import Front.Coord
import Front.Address
import Front.Bounds
import Front.Wires
import Front.Lookup
import Front.Projection
import Front.Transfer
import Front.Every
import Front.Recover
import Front.Integral

#print Front.Collapse
#print Front.Source.Covered
#print Front.Source.test
#print Delay.NSUBEXP
#print Complexity.NC
#print Front.transfer_of_cover

#print axioms Delay.separation_iff
#print axioms SumsOfProducts.disjoint_at_scale
#print axioms Front.shared_outputs
#print axioms Front.frontier_nexp_subset
#print axioms Front.nc_one_of_eventually_ofDepth
#print axioms Front.witness_hasDepth
#print axioms Front.source_exists
#print axioms Front.Source.easy
#print axioms Front.Source.resists
#print axioms Front.Source.passes_of_collapse
#print axioms Front.Source.noncollapse
#print axioms Front.uniform_depth
#print axioms Front.every_small_passes
#print axioms Front.paired_identity
#print axioms Front.integral_representation
#print axioms Front.collapse_of_shared
#print axioms Front.separation_of_frontier
#print axioms Front.transfer_of_cover
#print axioms Front.lookup_pass
#print axioms Front.common_omissions

#print axioms Front.all_wire_tables

#print axioms Front.descend_omissions
#print axioms Front.enough_coordinates
#print Front.Source.readdressed
#print axioms Front.Source.robust_witness
#print axioms Front.Source.transfer_of_readdressed_cover

#print axioms Front.saving
#print axioms Front.cert_length
#print axioms Front.Bounded.passCost
#print axioms Front.ShortVerifier.small
#print axioms Front.Source.covered_of_verifier
#print axioms Front.wire_equations_iff
#print axioms Front.bitInt_bound
#print axioms Front.abs_sum_prod_le
#print axioms Front.row_zero_iff
#print axioms Front.row_bound
#print axioms Front.residue_iff
#print axioms Front.gate_rank
#print axioms Front.coord_rank
#print axioms Front.square_rank
#print axioms Front.trace_rank

#print Front.Source.hasData
#print Front.Source.readsData
#print Front.Source.transfer_of_readers
#print axioms Front.row_rank
#print axioms Front.row_square_rank
#print axioms Front.Source.checker_correct
#print axioms Front.Source.combined_budget
#print axioms Front.table_few
#print axioms Front.table_bound
#print axioms Front.table_complete
#print axioms Front.cells
#print axioms Front.modulus_room
#print axioms Front.layout_spec
#print axioms Front.slice_budget
#print axioms Front.valid_iff
#print axioms Front.valid_row_rank
#print axioms Front.data_equivalence
#print axioms Front.Source.data_sound
#print axioms Front.Source.data_complete
#print axioms Front.Source.transfer_of_readers

#print axioms Front.cell_saving
#print axioms Front.Source.tables_fit

#print Front.ShortVerifier
#print Front.Source.transfer_of_fast
#print axioms Front.Fast.range

#print axioms Front.Fast.mapWith
#print axioms Front.Fast.gather
#print axioms Front.Fast.zipWith
#print axioms Front.six_coordinates
#print axioms Front.split_agree
#print axioms Front.fold_rank
#print axioms Front.Few.pad
#print axioms Front.Factored.residue

#print axioms Front.sliced_valid
#print axioms Front.sliced_rank
#print axioms Front.sliced_layout
#print axioms Front.Source.sliced_fit
#print axioms Front.clock_on_guesses
#print axioms Front.Source.transfer_of_fast

#print axioms Front.Fast.poly
#print axioms Front.input_fast
#print axioms Front.guess_bits
#print axioms Front.Bounded.log_width
#print axioms Front.Bounded.nat_width
#print axioms Front.word_data

#print axioms Front.Source.descriptor
#print axioms Front.bits_at
#print axioms Front.interval
#print axioms Front.word_agree
#print axioms Front.eventually_fits
#print axioms Front.chunk_shape
#print axioms Front.chunk_valid
#print axioms Front.chunk_volume

#print Front.Tree
#print Front.chunk_tree
#print axioms Front.Omits.decode

#print axioms Front.present_mask
#print axioms Front.decodeEquiv
#print axioms Front.prod_halves
#print axioms Front.pairLeft_sigma
#print axioms Front.pairRight_sigma
#print axioms Front.pairCorrection_sigma
#print axioms Front.trim_suffix
#print axioms Front.tag_suffix
#print axioms Front.node_cost
#print axioms Front.tree_cost
#print axioms Front.exact_selectors
#print axioms Front.selector_ord
#print axioms Front.WordData.initial
#print axioms Front.Presented.relabel

#print axioms Front.split_omits
#print axioms Front.shared_omits
#print axioms Front.select_views
#print axioms Front.left_child
#print axioms Front.right_child
#print axioms Front.correction_child
#print axioms Front.Presented.reduce

#print axioms Front.Presented.tree

#print axioms Front.chunk_tree
#print axioms Front.Source.level_fit

#print axioms Front.undo_layers
#print axioms Front.layers_filter
#print axioms Front.layers_sum_map
#print axioms Front.omitted_zero
#print axioms Front.leafTerm_eq
#print axioms Front.leaf_recover
#print axioms Front.leaf_volume
#print axioms Front.Presented.leaf
#print axioms Front.writeSet_surjective
#print axioms Front.layers_sum
#print axioms Front.complement_sum
#print axioms Front.ranked_mask
#print axioms Front.stream_narrow

#print axioms Front.layers_all
#print axioms Front.upRank_eq
#print axioms Front.rebuild_by_layers

#print axioms Front.block_time
#print axioms Front.Source.entries_time
#print axioms Front.Source.entries_bound
#print axioms Front.Source.entries_count

#check Front.Presented.leaf
#check Front.rebuild_by_layers
#check Front.Source.batch_with
#print axioms Front.repeated_layer
#print axioms Front.Source.batch_with
#print axioms Front.Source.batch_time
#print axioms Front.Source.batch_length
#print axioms Front.Source.batch_get

#check Front.Fast.passes
#print axioms Front.Fast.passes

#print axioms Front.skipBlock_val
#print axioms Front.littleBits_lt
#print axioms Front.littleBits_inj
#print axioms Front.bitNumber_injective
#print axioms Front.wireSerial_injective
#print axioms Front.rowSerial_injective
#print axioms Front.fill_tape
#print axioms Front.prefix_getD
#print axioms Front.Source.width_count
#print axioms Front.Source.wire_count
#print axioms Front.prefix_time
#print axioms Front.cellCount_eq
#print axioms Front.cellNumber_injective
#print axioms Front.slot_injective
#print axioms Front.slot_val
#print axioms Front.Source.headLen_time
#print axioms Front.Source.headLen_narrow
#print axioms Front.Source.compiled_of_decoded
#print axioms Front.Source.compiled_reject
#print axioms Front.Source.compiled_size

#print axioms Front.unpack_exists
#print axioms Front.padCode_eq
#print axioms Front.Source.build_time
#print axioms Front.Source.compiled_time

#print Front.Source.tapeCheck
#check Front.Source.compiled_time
#check Front.Source.tape_iff
#check Front.Source.transfer_of_tape
#print axioms Front.Source.tape_budget
#print axioms Front.Source.tape_sound
#print axioms Front.Source.tape_complete
#print axioms Front.Source.tape_iff
#print axioms Front.Source.transfer_of_tape

#print Front.tableWidth
#print Front.tableVolume
#print Front.DecidesTables
#check Front.transfer_of_tables
#print axioms Front.narrow_prod
#print axioms Front.Fast.then_fast
#print axioms Front.Source.width_time
#print axioms Front.Source.feed_time
#print axioms Front.transfer_of_tables

#print axioms Front.slot_address
#print axioms Front.wordLen_time
#print axioms Front.address_time

#print axioms Front.eraseWord_eq
#print axioms Front.littleBits_eq_ofBits
#print axioms Front.littleBits_time

#print axioms Front.requestPos_time
#print axioms Front.request_correct

#check Front.request_correct
#check Front.readRequests_time
#print axioms Front.meta_narrow
#print axioms Front.table_bound_input
#print axioms Front.meta_fast
#print axioms Front.tape_fast
#print axioms Front.tableWidth_ge
#print axioms Front.Bounded.table_size
#print axioms Front.readRequests_time

#check Front.readRequests_get
#check Front.read_positions
#print axioms Front.readRequests_get
#print axioms Front.positions_time
#print axioms Front.read_positions

#check Front.chunkFactor_eq
#check Front.factorResult_eq
#print axioms Front.gateTerms_eq
#print axioms Front.rowTerms_eq
#print axioms Front.outside_misses
#print axioms Front.prod_pointWeight
#print axioms Front.sum_single
#print axioms Front.atomFactor_eq
#print axioms Front.atomFactor_ignores
#print axioms Front.monomialFactor_eq
#print axioms Front.rowFactor_eq
#print axioms Front.rowFactor_ignores
#print axioms Front.chunkTerm_size
#print axioms Front.termWidth_bound
#print axioms Front.squareFactor_eq
#print axioms Front.squareFactor_ignores
#print axioms Front.slicedFactor_eq
#print axioms Front.chunkFactor_eq
#print axioms Front.chunkFactor_omits
#print axioms Front.chunk_presented
#print axioms Front.chunk_tree_explicit
#print axioms Front.serial_toNat
#print axioms Front.rawGate_code
#print axioms Front.rawArg_code
#print axioms Front.rawOut_code
#print axioms Front.useBit_read
#print axioms Front.rowResult_eq
#print axioms Front.factorResult_eq
#print axioms Front.rawGate_time
#print axioms Front.rawArg_time
#print axioms Front.rawOut_time
#print axioms Front.rowSerial_input
#print axioms Front.rowSerial_gate
#print axioms Front.rowSerial_output
#print axioms Front.rowSerial_bijective
#print axioms Front.length_boolsOf
#print axioms Front.getElem?_boolsOf
#print axioms Front.boolsOf_split
#print axioms Front.bitNumber_bijective
#print axioms Front.littleBits_testBit
#print axioms Front.bitNumber_testBit

#check Front.Batch.process
#check Front.numberedFour_eq
#print axioms Front.Batch.withMeta
#print axioms Front.Batch.pair
#print axioms Front.Batch.bits
#print axioms Front.Batch.two
#print axioms Front.Batch.four
#print axioms Front.Batch.process
#print axioms Front.positions_batch
#print axioms Front.gateCode_eq
#print axioms Front.rowCode_eq
#print axioms Front.numberedQuery_eq
#print axioms Front.numberedRow_eq
#print axioms Front.numberedFour_eq

#check Front.issue_time
#check Front.responses_time
#check Front.factorSlot_correct
#print axioms Front.finiteMap_time
#print axioms Front.aWire_time
#print axioms Front.aCoord_time
#print axioms Front.posTerm_time
#print axioms Front.negTerm_time
#print axioms Front.gateCode_time
#print axioms Front.rowCode_time
#print axioms Front.numberedQuery_time
#print axioms Front.numberedRow_time
#print axioms Front.numberedFour_time
#print axioms Front.issue_time
#print axioms Front.responses_time
#print axioms Front.factorSlot_correct

#check Front.evaluateReply_eq
#check Front.evaluateSlot_time
#check Front.slot_sum
#print axioms Front.oneFlag_eq
#print axioms Front.replyBit_eq
#print axioms Front.signedMul_eq
#print axioms Front.signedBit_eq
#print axioms Front.gateSign
#print axioms Front.rowSign
#print axioms Front.rowReply_eq
#print axioms Front.evaluateReply_eq
#print axioms Front.flagEq_time
#print axioms Front.oneFlag_time
#print axioms Front.replyBit_time
#print axioms Front.signedMul_time
#print axioms Front.rowReply_time
#print axioms Front.evaluateReply_time
#print axioms Front.evaluateSlot_time
#print axioms Front.slot_sum

#check Front.schedule_exists
#check Front.schedule_correct
#check Front.Schedule.entries_eq
#check Front.schedule_inputs
#check Front.Schedule.restore_requests
#check Front.chunkReads_length
#check Front.rowRequests_le
#check Front.rebuildChunk_eq
#check Front.readSum_eq
#print axioms Front.sideSet_mem
#print axioms Front.sideSet_size
#print axioms Front.fixed_views
#print axioms Front.sideSet_omits
#print axioms Front.jointSet_omits
#print axioms Front.write_readSubset
#print axioms Front.leafEval_eq
#print axioms Front.mapFactors_omits
#print axioms Front.mapFactors_sum
#print axioms Front.groupedDecode_apply
#print axioms Front.masks_for
#print axioms Front.mask_count
#print axioms Front.sideFactors_omits
#print axioms Front.jointFactors_omits
#print axioms Front.leftFactors_sum
#print axioms Front.rightFactors_sum
#print axioms Front.jointFactors_sum
#print axioms Front.joinFactors
#print axioms Front.Routing.assemble_eq
#print axioms Front.Routing.side_omits
#print axioms Front.Routing.joint_omits
#print axioms Front.Routing.combine_eq
#print axioms Front.Schedule.run_eq
#print axioms Front.Routing.supply
#print axioms Front.schedule_exists
#print axioms Front.Routing.selCount
#print axioms Front.Routing.output_count
#print axioms Front.Schedule.paths_eq
#print axioms Front.Schedule.entries_eq
#print axioms Front.Schedule.inputs_le
#print axioms Front.chunkSchedule_exists
#print axioms Front.schedule_correct
#print axioms Front.schedule_inputs
#print axioms Front.leafIndex_card
#print axioms Front.leafFinish_load
#print axioms Front.Network.join_size
#print axioms Front.Schedule.network_size
#print axioms Front.Schedule.restore_load
#print axioms Front.Schedule.load_rel
#print axioms Front.ReadProduct.matches_zero
#print axioms Front.ReadProduct.matches_keep
#print axioms Front.ReadProduct.matches_mul
#print axioms Front.ReadProduct.singleton
#print axioms Front.Schedule.requests_match
#print axioms Front.Schedule.restore_requests
#print axioms Front.chunkReads_length
#print axioms Front.rowRequests_le
#print axioms Front.rebuildChunk_eq
#print axioms Front.readSum_eq

#check Front.Layout.stream_length
#check Front.Layout.stream_width
#check Front.Layout.total_eq
#check Front.stream_eval_time
#print Front.ReplyTime
#print Front.AgreesOnLayouts
#check Front.transfer_of_stream
#print axioms Front.rowWidth
#print axioms Front.keyWidth
#print axioms Front.factorSlot_width
#print axioms Front.Schedule.requests_all
#print axioms Front.chunkReads_width
#print axioms Front.layout_exists
#print axioms Front.Layout.count_eq
#print axioms Front.Layout.stream_length
#print axioms Front.Layout.entry_width
#print axioms Front.Layout.stream_width
#print axioms Front.stream_bound
#print axioms Front.stream_width_bound
#print axioms Front.stream_eval_time
#print axioms Front.ReadProduct.finish_eq
#print axioms Front.Layout.fetch_stream
#print axioms Front.Layout.fromReplies_eq
#print axioms Front.Layout.total_eq
#print axioms Front.stream_pipeline
#print axioms Front.transfer_of_stream

#check Front.core_power
#check Front.core_volume
#check Front.coreSchedule_exists
#check Front.core_inputs
#check Front.core_sum
#check Front.core_preprocess
#check Front.table_setup
#check Front.reply_setup
#print axioms Front.core_power
#print axioms Front.core_card
#print axioms Front.core_volume
#print axioms Front.coreSchedule_exists
#print axioms Front.core_inputs
#print axioms Front.coreReads_length
#print axioms Front.coreReads_width
#print axioms Front.rebuildCore_eq
#print axioms Front.core_sum
#print axioms Front.coreCount_time
#print axioms Front.coreCount_bound
#print axioms Front.coreSetup_fast
#print axioms Front.coreSetup_width
#print axioms Front.core_preprocess
#print axioms Front.table_setup
#print axioms Front.reply_meta_narrow
#print axioms Front.reply_meta_fast
#print axioms Front.reply_setup

#check Front.pattern_entries
#check Front.expand_plan
#check Front.batch_expand
#check Front.generateSlots_time
#print Front.AgreesOnPlans
#check Front.transfer_of_plan
#check Front.rowPlan_eq
#check Front.prepare_time
#check Front.guardPlan_eq
#check Front.guarded_generate
#check Front.transfer_of_guarded_plan
#print Front.TemplateAgreement
#check Front.transfer_of_template
#print axioms Front.batch_pipeline
#print axioms Front.batch_interval
#print axioms Front.Batch.localMap
#print axioms Front.Batch.context
#print axioms Front.Batch.pick
#print axioms Front.sourceAt_bound
#print axioms Front.sourceAt_eq
#print axioms Front.sources_eq
#print axioms Front.ReadProduct.map_mul
#print axioms Front.ReadProduct.slots_map
#print axioms Front.Schedule.requests_map
#print axioms Front.fill_pattern
#print axioms Front.pattern_entries
#print axioms Front.freeNumber_testBit
#print axioms Front.freeBits_le
#print axioms Front.recipe_lookup
#print axioms Front.expand_plan
#print axioms Front.plan_exists
#print axioms Front.recipeEntry_width
#print axioms Front.FitsPlan.stream
#print axioms Front.FitsPlan.short
#print axioms Front.plan_stream
#print axioms Front.plan_count
#print axioms Front.plan_narrow
#print axioms Front.freeBits_time
#print axioms Front.recipe_index_time
#print axioms Front.fixing_index_time
#print axioms Front.batch_expand
#print axioms Front.generateSlots_time
#print axioms Front.productOrder_fst
#print axioms Front.productOrder_snd
#print axioms Front.ofFn_map_range
#print axioms Front.takeSource_time
#print axioms Front.runRecipe_time
#print axioms Front.run_makeRecipe
#print axioms Front.run_recipeEntry
#print axioms Front.recipeEntry_bits
#print axioms Front.recipe_width
#print axioms Front.transfer_of_plan
#print axioms Front.stamp_instruction
#print axioms Front.rowTemplate_length
#print axioms Front.replicateRows_eq
#print axioms Front.rowPlan_eq
#print axioms Front.stamp_time
#print axioms Front.stampRow_time
#print axioms Front.rowCount_time
#print axioms Front.prepare_time
#print axioms Front.guardPlan_eq
#print axioms Front.guardPlan_count
#print axioms Front.guardPlan_narrow
#print axioms Front.countLimit_time
#print axioms Front.guardRecipe_time
#print axioms Front.guarded_time
#print axioms Front.guarded_generate
#print axioms Front.transfer_of_guarded_plan
#print axioms Front.TemplateAgreement.agrees
#print axioms Front.transfer_of_template

#check Front.finish_padded
#check Front.entry_used
#check Front.multiplyCells_value
#check Front.passes_preserving_size
#check Front.batch_products
#check Front.prepared_products
#check Front.product_value
#print Front.productTotal
#check Front.productTotal_eq
#print Front.ProductTime
#print Front.ProductAgreement
#check Front.product_setup
#check Front.transfer_of_products
#print axioms Front.productOrder_index
#print axioms Front.rowOrder_index
#print axioms Front.fetch_replyOffset
#print axioms Front.rowTemplate_get
#print axioms Front.prodStep_fst
#print axioms Front.prodSteps_fst
#print axioms Front.prodSteps_length
#print axioms Front.passStrides_time
#print axioms Front.passStrides_count
#print axioms Front.passStrides_width
#print axioms Front.signed_width
#print axioms Front.prodSteps_cellMax
#print axioms Front.prodSteps_size
#print axioms Front.multiplyCells_value
#print axioms Front.Fast.itemCount
#print axioms Front.Fast.oneRead
#print axioms Front.oneReadPass
#print axioms Front.passes_preserving_size
#print axioms Front.prodStep_time
#print axioms Front.batch_products
#print axioms Front.firstSlot_eq
#print axioms Front.slot_number
#print axioms Front.productIndex_lt
#print axioms Front.pattern_nonempty
#print axioms Front.finish_padded
#print axioms Front.entry_used
#print axioms Front.coreReads_nonempty
#print axioms Front.maskedValues_length
#print axioms Front.maskedValues_get
#print axioms Front.maskSlot_time
#print axioms Front.mask_batch
#print axioms Front.index_batch
#print axioms Front.productReplies_length
#print axioms Front.productCount_time
#print axioms Front.firstSlot_time
#print axioms Front.productReplies_time
#print axioms Front.prepared_products
#print axioms Front.rowLayout_offset
#print axioms Front.replyOffset_lt
#print axioms Front.replyOffset_get
#print axioms Front.packed_count
#print axioms Front.marked_entry
#print axioms Front.productReplies_get
#print axioms Front.slot_stride
#print axioms Front.product_value
#print axioms Front.productTotal_eq
#print axioms Front.productHeader_time
#print axioms Front.productModulus_eq
#print axioms Front.product_pipeline
#print axioms Front.header_narrow
#print axioms Front.products_input_bound
#print axioms Front.header_fast
#print axioms Front.products_fast
#print axioms Front.product_setup
#print axioms Front.transfer_of_products

#check Front.sumRegs_window
#check Front.sumRegs_total
#check Front.sumTest_time
#print Front.Restores
#check Front.transfer_of_restoration
#check Front.laneStep_time
#check Front.laneStep_value
#check Front.arrange_eval
#print Front.LaneBudget
#check Front.LaneBudget.execute
#print Front.GateAgreement
#check Front.transfer_of_gates
#print Front.gateLimit
#print Front.RowSize
#print Front.Wired
#print Front.RowAgreement
#check Front.transfer_of_rows
#print axioms Front.residueWord_cast
#print axioms Front.residueWord_size
#print axioms Front.residueOp_cast
#print axioms Front.residueWord_time
#print axioms Front.residueOp_time
#print axioms Front.updateWord_size
#print axioms Front.updateWord_cast
#print axioms Front.updateWord_time
#print axioms Front.sumRegs_window
#print axioms Front.sumSteps_length
#print axioms Front.sumSteps_cellMax
#print axioms Front.sumSteps_size
#print axioms Front.makeRegisters_width
#print axioms Front.sumBits_time
#print axioms Front.sumCount_time
#print axioms Front.sumStrides_time
#print axioms Front.sumCount_bound
#print axioms Front.sumCount_le
#print axioms Front.prodWidth_ge
#print axioms Front.Bounded.prod_size
#print axioms Front.Bounded.prod_log
#print axioms Front.product_interval
#print axioms Front.ProductBatch.withHeader
#print axioms Front.ProductBatch.pick
#print axioms Front.ProductBatch.first
#print axioms Front.sumStep_time
#print axioms Front.init_sum_time
#print axioms Front.sum_passes
#print axioms Front.sumRegs_time
#print axioms Front.sumRegs_total
#print axioms Front.zeroReg_time
#print axioms Front.sumTest_time
#print axioms Front.sumTest_eq
#print axioms Front.outputCount_eq
#print axioms Front.outputOrder_index
#print axioms Front.output_sum
#print axioms Front.Restores.agrees
#print axioms Front.transfer_of_restoration
#print axioms Front.laneStep_length
#print axioms Front.laneStep_width
#print axioms Front.lane_header
#print axioms Front.lane_header_narrow
#print axioms Front.lane_values
#print axioms Front.lane_gates
#print axioms Front.lane_indices
#print axioms Front.lane_log
#print axioms Front.LaneBatch.pair
#print axioms Front.lane_shift_time
#print axioms Front.lane_left_time
#print axioms Front.lane_right_time
#print axioms Front.lane_op_time
#print axioms Front.lane_parts
#print axioms Front.lane_index_lt
#print axioms Front.laneStep_value
#print axioms Front.LaneBatch.withHeader
#print axioms Front.LaneBatch.pick
#print axioms Front.laneStep_time
#print axioms Front.signedWord_cast
#print axioms Front.startWords_time
#print axioms Front.startWords_get
#print axioms Front.lane_state
#print axioms Front.lane_state_size
#print axioms Front.lane_args
#print axioms Front.arrange_eval
#print axioms Front.LaneBudget.execute
#print axioms Front.lane_free_time
#print axioms Front.prepareGates_time
#print axioms Front.GateAgreement.restores
#print axioms Front.transfer_of_gates
#print axioms Front.gateDepth_bound
#print axioms Front.gateCells_bound
#print axioms Front.gateWord_bound
#print axioms Front.gateCells_ge
#print axioms Front.GateSize.budget
#print axioms Front.repeatCode_time
#print axioms Front.repeatLayer_length
#print axioms Front.RowSize.repeatCode_size
#print axioms Front.repeatLayer_get
#print axioms Front.Wired.repeat_eval
#print axioms Front.RowAgreement.gates
#print axioms Front.transfer_of_rows

#print Front.RowWidth
#print Front.Network.Implements
#check Front.GroupOrder.readAt_window
#check Front.GroupOrder.code_eval
#check Front.leafRows_eval
#check Front.leafProgram_time
#check Front.leafProgram_eval
#print Front.leafData
#check Front.tabulateLeaf_time
#check Front.leafData_order
#check Front.buildLeaf_time
#check Front.buildLeaf_spec
#print Front.CompilerSpec
#check Front.transfer_of_compiler
#print axioms Front.indexLayer_length
#print axioms Front.indexLayer_valid
#print axioms Front.Wired.prepend
#print axioms Front.Wired.append
#print axioms Front.evalRow_append
#print axioms Front.indexLayer_eval
#print axioms Front.indexCode_length
#print axioms Front.indexCode_width
#print axioms Front.indexCode_wired
#print axioms Front.indexCode_eval
#print axioms Front.GroupOrder.readAt_window
#print axioms Front.GroupOrder.code_eval
#print axioms Front.RowWidth.append
#print axioms Front.indexCode_bound
#print axioms Front.GroupOrder.code_wired
#print axioms Front.GroupOrder.code_length
#print axioms Front.GroupOrder.code_width
#print axioms Front.leafRows_wired
#print axioms Front.leafRows_length
#print axioms Front.leafRows_width
#print axioms Front.visibleGate_eval
#print axioms Front.subsetGate_eval
#print axioms Front.idxOf_position
#print axioms Front.bySubset_valid
#print axioms Front.bySubset_small
#print axioms Front.bySubset_sum
#print axioms Front.leafRows_eval
#print axioms Front.numbered_time
#print axioms Front.listed_time
#print axioms Front.removeLabel_time
#print axioms Front.subTerm_time
#print axioms Front.addSubset_time
#print axioms Front.memberTerms_time
#print axioms Front.inj_idxOf
#print axioms Front.groupByKey_addAt
#print axioms Front.groupByKey_first
#print axioms Front.mem_labelSet
#print axioms Front.labelSet_injective
#print axioms Front.addSubset_label
#print axioms Front.labelTerm_injective
#print axioms Front.subTerm_label
#print axioms Front.serial_length
#print axioms Front.serial_keys
#print axioms Front.serial_onto
#print axioms Front.serial_nodup
#print axioms Front.serial_idx
#print axioms Front.numbered_eq
#print axioms Front.listed_eq
#print axioms Front.addAt_time
#print axioms Front.first_time
#print axioms Front.listTotals_eq
#print axioms Front.singletonRow_time
#print axioms Front.appendRows_time
#print axioms Front.listTotals_time
#print axioms Front.leafProgram_time
#print axioms Front.leafProgram_eq
#print axioms Front.leafProgram_eval
#print axioms Front.Network.base_implements
#print axioms Front.subsetTable_time
#print axioms Front.visiblePair_time
#print axioms Front.termTable_time
#print axioms Front.tabulateLeaf_time
#print axioms Front.serial_exists
#print axioms Front.leafOutputEquiv
#print axioms Front.termList_nodup
#print axioms Front.termList_mem
#print axioms Front.subsetTable_serial
#print axioms Front.leafData_order
#print axioms Front.leafData_count
#print axioms Front.buildLeaf_time
#print axioms Front.buildLeaf_spec
#print axioms Front.validWidth_iff
#print axioms Front.validWidth_time
#print axioms Front.onValid_time
#print axioms Front.transfer_of_compiler

#print Front.rankDepth
#check Front.rankCharge_sum
#check Front.rankSequence_value
#check Front.rankRows_eval
#check Front.buildRanks_time
#check Front.buildRanks_spec
#check Front.packRanks_time
#check Front.packRanks_spec
#check Front.Wired.repeated_eval
#print Front.Routing.mergeTables
#print Front.Routing.combineRead
#check Front.combineRows_time
#check Front.Routing.combine_spec
#check Front.transfer_of_compiler
#print axioms Front.rankPart_sum
#print axioms Front.rankCharge_sum
#print axioms Front.pairGates_length
#print axioms Front.sweepFile_append
#print axioms Front.sweepFile_keep
#print axioms Front.sweepFile_left
#print axioms Front.sweepFile_right
#print axioms Front.pairProduct_value
#print axioms Front.pairProduct_keep
#print axioms Front.applyPair_eq
#print axioms Front.applyPair_total
#print axioms Front.applyPair_keep
#print axioms Front.allPairs_total
#print axioms Front.allPairs_keep
#print axioms Front.rankSequence_eval
#print axioms Front.rankSequence_value
#print axioms Front.rankRows_eval
#print axioms Front.bankOrder_index
#print axioms Front.rankKeys_serial
#print axioms Front.rankKeys_time
#print axioms Front.rankPairs_time
#print axioms Front.slotLabel_injective
#print axioms Front.labelSet_length
#print axioms Front.init_label
#print axioms Front.accumulate_label
#print axioms Front.sweep_label
#print axioms Front.multiply_label
#print axioms Front.rankPairs_length
#print axioms Front.rankSequence_length
#print axioms Front.rankRows_length
#print axioms Front.rankRows_wired
#print axioms Front.rankRows_width
#print axioms Front.rankInit_time
#print axioms Front.rankAccumulate_time
#print axioms Front.rankMultiply_time
#print axioms Front.resetRank_time
#print axioms Front.finishRank_time
#print axioms Front.sweepKey_time
#print axioms Front.pairProgram_eq
#print axioms Front.rankProgram_eq
#print axioms Front.pairProgram_time
#print axioms Front.rankProgram_time
#print axioms Front.buildRanks_time
#print axioms Front.buildRanks_spec
#print axioms Front.repeatLayer_time
#print axioms Front.repeatRows_length
#print axioms Front.repeatRows_time
#print axioms Front.Wired.repeated
#print axioms Front.RowWidth.repeated
#print axioms Front.Wired.repeated_eval
#print axioms Front.slot_count
#print axioms Front.Routing.order_length
#print axioms Front.Routing.rank_out
#print axioms Front.Routing.rank_width
#print axioms Front.tripleOrder_left
#print axioms Front.tripleOrder_right
#print axioms Front.tripleOrder_last
#print axioms Front.rowInputs_serial
#print axioms Front.sourceLabel_injective
#print axioms Front.fillGate_eq
#print axioms Front.packRanks_time
#print axioms Front.packRanks_eq
#print axioms Front.packed_width
#print axioms Front.packed_wired
#print axioms Front.packed_eval
#print axioms Front.packRanks_spec
#print axioms Front.blockOrder_index
#print axioms Front.Routing.combineOrder_index
#print axioms Front.Routing.combine_count
#print axioms Front.Routing.combine_input
#print axioms Front.combineRows_time
#print axioms Front.Routing.combine_eval
#print axioms Front.Routing.combine_spec

#check Front.Wired.beside_eval
#check Front.shuffleRows_acts
#check Front.joinRows_time
#check Front.groupRows_spec
#check Front.Network.join_spec
#print Front.widthFactor
#print Front.depthLimit
#print Front.Network.BoundedRows
#print Front.Network.HasRows
#check Front.Schedule.hasRows
#check Front.core_rows_poly
#print Front.CompilesAt
#print Front.Compiles
#check Front.compilesAt_exists
#check Front.compilerSpec_exists
#check Front.transfer_of_compiles
#print axioms Front.serialSum
#print axioms Front.frameLayer_length
#print axioms Front.frameRows_length
#print axioms Front.Wired.frame
#print axioms Front.RowWidth.frame
#print axioms Front.RowWidth.mono
#print axioms Front.frameStep_left
#print axioms Front.frameStep_right
#print axioms Front.frameStep_mid
#print axioms Front.Wired.frame_eval
#print axioms Front.frameRows_time
#print axioms Front.beside_length
#print axioms Front.Wired.beside
#print axioms Front.RowWidth.beside
#print axioms Front.Wired.beside_eval
#print axioms Front.beside_time
#print axioms Front.serial_joined
#print axioms Front.serial_block
#print axioms Front.Acts.split
#print axioms Front.Acts.blocks
#print axioms Front.Acts.thenRun
#print axioms Front.copy_acts
#print axioms Front.branch_acts
#print axioms Front.branchRows_length
#print axioms Front.branchRows_width
#print axioms Front.shuffle_width
#print axioms Front.branchRows_time
#print axioms Front.fromRows_eq
#print axioms Front.toRows_eq
#print axioms Front.readBranch_surjective
#print axioms Front.label_read
#print axioms Front.branchLabel_injective
#print axioms Front.shuffleRows_eq
#print axioms Front.shuffleRows_acts
#print axioms Front.pairs_time
#print axioms Front.shuffleRows_time
#print axioms Front.siblingRows_time
#print axioms Front.groupRows_time
#print axioms Front.joinRows_time
#print axioms Front.siblingRows_eq
#print axioms Front.localRows_size
#print axioms Front.localRows_length
#print axioms Front.groupWidth_bound
#print axioms Front.rankDepth_mono
#print axioms Front.FitsRows.mono
#print axioms Front.FitsRows.repeated
#print axioms Front.groupRows_eq
#print axioms Front.localRows_acts
#print axioms Front.groupRows_spec
#print axioms Front.Routing.parentOrder_assemble
#print axioms Front.Network.join_acts
#print axioms Front.widthFactor_step
#print axioms Front.depthLimit_step
#print axioms Front.Routing.tree_card
#print axioms Front.Routing.child_le
#print axioms Front.Routing.prefix_le
#print axioms Front.Network.base_rows
#print axioms Front.core_rows_poly
#print axioms Front.Network.join_spec
#print axioms Front.Network.join_rows
#print axioms Front.Schedule.hasRows
#print axioms Front.compilesAt_exists
#print axioms Front.Compiles.spec
#print axioms Front.compilerSpec_exists
#print axioms Front.transfer_of_compiles

#check Front.greedy_views
#check Front.scanWords_spec
#check Front.buildMasks_spec
#check Front.buildSelectors_spec
#check Front.buildOrientations_spec
#print Front.Routing.Generated
#check Front.buildRoute_time
#check Front.buildRoute_spec
#check Front.transfer_of_compiles
#print axioms Front.greedy_enough
#print axioms Front.greedy_views
#print axioms Front.eraseDups_map
#print axioms Front.different_time
#print axioms Front.nearOn_time
#print axioms Front.chooseViews_time
#print axioms Front.mem_viewLabel
#print axioms Front.differing_count
#print axioms Front.clashes_eq
#print axioms Front.chooseViews_eq
#print axioms Front.coordList
#print axioms Front.allWords
#print axioms Front.scanWords_spec
#print axioms Front.takeLabels_time
#print axioms Front.maskList_time
#print axioms Front.scanWords_time
#print axioms Front.validSelectors_time
#print axioms Front.univ_projection
#print axioms Front.maskList_mem
#print axioms Front.slotIndex_val
#print axioms Front.slotIndex_order
#print axioms Front.rangeBinary_time
#print axioms Front.buildMasks_time
#print axioms Front.buildSelectors_time
#print axioms Front.joint_lower
#print axioms Front.testSelector_eq
#print axioms Front.pick_serial
#print axioms Front.buildMasks_spec
#print axioms Front.buildSelectors_spec
#print axioms Front.buildOrientations_spec
#print axioms Front.buildRoute_time
#print axioms Front.buildRoute_spec

#check Front.splitNode_spec
#check Front.splitNode_time
#check Front.nodeLeaf_rows
#print Front.Traversal.Rules
#print Front.OutputBound
#check Front.Traversal.run_time
#check Front.Traversal.eval_sound
#check Front.Traversal.root_sound
#check Front.transfer_of_traversal
#print axioms Front.childIndex_val
#print axioms Front.childIndex_shift
#print axioms Front.childIndex_test
#print axioms Front.serial_coords
#print axioms Front.taggedViews_serial
#print axioms Front.suffixEntry_spec
#print axioms Front.sideEntry_time
#print axioms Front.jointEntry_time
#print axioms Front.suffixTable_time
#print axioms Front.taggedViews_time
#print axioms Front.ordered_univ
#print axioms Front.sideEntry_spec
#print axioms Front.sideEntry_full
#print axioms Front.jointEntry_spec
#print axioms Front.sideTable_time
#print axioms Front.jointTable_time
#print axioms Front.serial_cast
#print axioms Front.serial_map
#print axioms Front.suffixTable_spec
#print axioms Front.suffixLabels_eq
#print axioms Front.Routing.Generated.side
#print axioms Front.Routing.Generated.joint
#print axioms Front.splitNode_time
#print axioms Front.splitNode_spec
#print axioms Front.root_room
#print axioms Front.rootNode_spec
#print axioms Front.nodeLeaf_spec
#print axioms Front.nodeLeaf_rows
#print axioms Front.pairAt_val
#print axioms Front.cutAt_right
#print axioms Front.cutAt_left
#print axioms Front.nodeInput_cast
#print axioms Front.rootNode_time
#print axioms Front.nodeLeaf_time
#print axioms Front.nodeDepth_time
#print axioms Front.Traversal.finish_time
#print axioms Front.Traversal.visitCount_time
#print axioms Front.pushIfFits_time
#print axioms Front.Traversal.enter_time
#print axioms Front.Traversal.visit_size
#print axioms Front.Traversal.steps_bound
#print axioms Front.Traversal.within_enter
#print axioms Front.Traversal.visit_run
#print axioms Front.Traversal.step_time
#print axioms Front.Traversal.run_eq
#print axioms Front.Traversal.run_time
#print axioms Front.visitLimit_time
#print axioms Front.visitLimit_bound
#print axioms Front.rowCode_bound
#print axioms Front.node_size
#print axioms Front.valid_split
#print axioms Front.Traversal.eval_sound
#print axioms Front.Traversal.root_sound
#print axioms Front.transfer_of_traversal

#check Front.childMerge_spec
#check Front.compilerTraversal_rules
#check Front.finishResult_eq
#print Delay.NSUBEXP
#print Complexity.NC
#check Front.nsubexp_not_subset_nc1
example : ∃ L ∈ Delay.NSUBEXP, L ∉ Complexity.NC 1 :=
  Front.nsubexp_not_subset_nc1
#print axioms Front.sideAccept_spec
#print axioms Front.jointAccept_spec
#print axioms Front.sideAccept_time
#print axioms Front.jointAccept_time
#print axioms Front.branchStep_side
#print axioms Front.branchStep_joint
#print axioms Front.branchStep_time
#print axioms Front.points_count
#print axioms Front.ChildCorrect.reindex
#print axioms Front.childLeaf_spec
#print axioms Front.childLimit_bound
#print axioms Front.childMerge_spec
#print axioms Front.childLeaf_time
#print axioms Front.childMerge_time
#print axioms Front.decode_label
#print axioms Front.decodedLabel_time
#print axioms Front.takeIDs
#print axioms Front.serial_indices
#print axioms Front.decodedRows_spec
#print axioms Front.groupIDs_time
#print axioms Front.decodedRows_time
#print axioms Front.compilerTraversal_time
#print axioms Front.copyIndex_ne_zero
#print axioms Front.groupOrder_test
#print axioms Front.serial_getD
#print axioms Front.unpackOrder
#print axioms Front.stepValid_of_generated
#print axioms Front.liftSlot_eq
#print axioms Front.resultLimit_time
#print axioms Front.selectorAt_time
#print axioms Front.maskAt_time
#print axioms Front.viewAt_time
#print axioms Front.liftSlot_time
#print axioms Front.mergeFacts
#print axioms Front.metaIDs_time
#print axioms Front.metaPlayers_time
#print axioms Front.metaDims_time
#print axioms Front.metaGroups_time
#print axioms Front.metaMasks_time
#print axioms Front.outputKeys_time
#print axioms Front.outputBits_time
#print axioms Front.outputKeys_eq
#print axioms Front.outputBits_eq
#print axioms Front.outputSources_time
#print axioms Front.outputSources_eq
#print axioms Front.outputInstruction_eq
#print axioms Front.outputEntry_eq
#print axioms Front.outputTemplate_eq
#print axioms Front.finishResult_eq
#print axioms Front.outputInstruction_time
#print axioms Front.outputEntry_time
#print axioms Front.outputTemplate_time
#print axioms Front.finishResult_time
#print axioms Front.pointLabel_mem
#print axioms Front.pointLabel_injective
#print axioms Front.pointLabel_eq
#print axioms Front.pointLabel_leaf
#print axioms Front.pointLabel_size
#print axioms Front.decodedBit_time
#print axioms Front.rawMerge_spec
#print axioms Front.serial_flat
#print axioms Front.rawBranch_spec
#print axioms Front.rawLimit_bound
#print axioms Front.rawLeaf_time
#print axioms Front.rawFlatten_time
#print axioms Front.rawExpand_time
#print axioms Front.rawExpand_eq
#print axioms Front.result_leaf
#print axioms Front.ReadProduct.substReads_masked
#print axioms Front.ReadProduct.substReads_reads
#print axioms Front.ReadProduct.substReads_singleton
#print axioms Front.ReadProduct.substReads_mul
#print axioms Front.Schedule.requests_subst
#print axioms Front.compilationLimit_time
#print axioms Front.result_bound
#print axioms Front.compilerTraversal_rules
#print axioms Front.nsubexp_not_subset_nc1
