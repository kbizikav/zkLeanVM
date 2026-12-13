module

import ZkEvm.Field
import ZkEvm.Challenger
import ZkEvm.Transcript
import ZkEvm.Stream
import ZkEvm.Array
import ZkEvm.Reader
import ZkEvm.Observe
import ZkEvm.Extension
import ZkEvm.Eq
import ZkEvm.Merkle
import ZkEvm.Path
import ZkEvm.Sorted
import ZkEvm.Walk3
import ZkEvm.Util
import ZkEvm.Pow
import ZkEvm.Fold
import ZkEvm.Dot
import ZkEvm.Leaf
import ZkEvm.Stir
import ZkEvm.Sumcheck
import ZkEvm.Table
import ZkEvm.Parts
import ZkEvm.Quintic
import ZkEvm.Statement
import ZkEvm.Selector
import ZkEvm.Shared
import ZkEvm.Alloc
import ZkEvm.Fractions
import ZkEvm.Abi
import ZkEvm.Evaluate
import ZkEvm.Air

/-!
# The axioms the theorems of the contracts depend on

Each theorem below depends on Lean's standard axioms and nothing else: the build fails otherwise.
-/

/-- info: 'ZkEvm.mulW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.mulW_packed

/-- info: 'ZkEvm.addW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.addW_packed

/-- info: 'ZkEvm.subW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.subW_packed

/-- info: 'ZkEvm.fun_mulPacked_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_mulPacked_spec

/-- info: 'ZkEvm.usr_addLanes_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_addLanes_spec

/-- info: 'ZkEvm.usr_subLanes_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_subLanes_spec

/-- info: 'ZkEvm.usr_addLanes_47876_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_addLanes_47876_spec

/-- info: 'ZkEvm.usr_addLanes_53450_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_addLanes_53450_spec

/-- info: 'ZkEvm.usr_addLanes_40873_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_addLanes_40873_spec

/-- info: 'ZkEvm.usr_subLanes_48210_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_subLanes_48210_spec

/-- info: 'ZkEvm.usr_subLanes_54318_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_subLanes_54318_spec

/-- info: 'ZkEvm.usr_subLanes_47875_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_subLanes_47875_spec

/-- info: 'ZkEvm.scalarW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.scalarW_packed

/-- info: 'ZkEvm.fun_mulBase_53359_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_mulBase_53359_spec

/-- info: 'ZkEvm.fun_mulBase_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_mulBase_spec

/-- info: 'ZkEvm.fun_mulBase_53363_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_mulBase_53363_spec

/-- info: 'ZkEvm.fun_mulBase_53366_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_mulBase_53366_spec

/-- info: 'ZkEvm.fun_mulBase_53419_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_mulBase_53419_spec

/-- info: 'ZkEvm.fun_mulBase_53421_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_mulBase_53421_spec

/-- info: 'ZkEvm.fun_mulBase_53489_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_mulBase_53489_spec

/-- info: 'ZkEvm.fun_fromBase_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_fromBase_spec

/-- info: 'ZkEvm.fromBase_packed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fromBase_packed

/-- info: 'ZkEvm.fun_validatePacked_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_validatePacked_spec

/-- info: 'ZkEvm.validW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.validW_packed

/-- info: 'ZkEvm.squareW_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.squareW_eq

/-- info: 'ZkEvm.squareW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.squareW_packed

/-- info: 'ZkEvm.fun_squarePacked_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_squarePacked_spec

/--
info: 'ZkLeanVM.Evm.byteAt_writeBytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Evm.byteAt_writeBytes

/--
info: 'ZkLeanVM.Evm.Machine.load_store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Evm.Machine.load_store

/--
info: 'ZkEvm.fun_ensureCapacity_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_ensureCapacity_spec

/--
info: 'ZkEvm.fun_sampleUint32_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sampleUint32_spec

/--
info: 'ZkEvm.sampleUint32_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.sampleUint32_run

/--
info: 'ZkEvm.fun_sampleBitsUnchecked_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sampleBitsUnchecked_spec

/--
info: 'ZkEvm.fun_sampleBase_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sampleBase_spec

/--
info: 'ZkEvm.fun_observeBase_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_observeBase_spec

/--
info: 'ZkEvm.fun_sample_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sample_spec

/--
info: 'ZkEvm.fun_duplex_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_duplex_spec

/--
info: 'ZkEvm.fun_sampleBase_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sampleBase_b_spec

/--
info: 'ZkEvm.fun_sample_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sample_b_spec

/--
info: 'ZkEvm.fun_duplex_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_duplex_b_spec

/--
info: 'ZkEvm.allocate_zero_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_zero_spec

/--
info: 'ZkEvm.fun_sampleMany_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sampleMany_spec

/--
info: 'ZkEvm.readBaseCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.readBaseCode_spec

/--
info: 'ZkEvm.fun_readBase_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_readBase_spec

/--
info: 'ZkEvm.fun_readBase_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_readBase_b_spec

/--
info: 'ZkEvm.fun_sampleBits_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sampleBits_spec

/--
info: 'ZkEvm.fun_checkPow_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_checkPow_spec

/--
info: 'ZkEvm.fun_observeBytesCalldata_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_observeBytesCalldata_spec

/--
info: 'ZkEvm.fun_observeBytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_observeBytes_spec

/--
info: 'ZkEvm.fun_observeDigest_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_observeDigest_spec

/--
info: 'ZkEvm.fun_observe_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_observe_spec

/--
info: 'ZkEvm.fun_readExtension_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_readExtension_spec

/--
info: 'ZkEvm.fun_eq_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_eq_spec

/--
info: 'ZkEvm.eqW_packed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.eqW_packed

/--
info: 'ZkEvm.levels_opens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.levels_opens

/--
info: 'ZkEvm.usr_walk_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.usr_walk_spec

/--
info: 'ZkEvm.usr_hashRows_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.usr_hashRows_spec

/--
info: 'ZkEvm.usr_hashRows_41053_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.usr_hashRows_41053_spec

/--
info: 'ZkEvm.runK_verifyPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.runK_verifyPath

/--
info: 'ZkEvm.rowOk_scalars' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.rowOk_scalars

/--
info: 'ZkEvm.fun_sortedUnique_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sortedUnique_spec

/--
info: 'ZkEvm.levels3_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.levels3_proj

/--
info: 'ZkEvm.usr_walk3_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.usr_walk3_spec

/--
info: 'ZkEvm.checked_sub_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.checked_sub_spec

/--
info: 'ZkEvm.checked_mul_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.checked_mul_spec

/--
info: 'ZkEvm.allocate_memory_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_memory_spec

/--
info: 'ZkEvm.memory_array_index_access_uint256_dyn_54313_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.memory_array_index_access_uint256_dyn_54313_spec

/--
info: 'ZkEvm.fun_log2_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_log2_spec

/--
info: 'ZkEvm.fun_powBaseMany_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_powBaseMany_spec

/--
info: 'ZkEvm.fun_computeDim4EqWeights_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_computeDim4EqWeights_spec

/--
info: 'ZkEvm.fun_prepareRowWeights_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_prepareRowWeights_spec

/--
info: 'ZkEvm.fun_prepareBaseRadix80_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_prepareBaseRadix80_spec

/--
info: 'ZkEvm.fun_fold16_base_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_fold16_base_spec

/--
info: 'ZkEvm.baseOut_packed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.baseOut_packed

/--
info: 'ZkEvm.fun_fold16_ext_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_fold16_ext_spec

/--
info: 'ZkEvm.acc_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.acc_digits

/--
info: 'ZkEvm.extOut_packed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.extOut_packed

/--
info: 'ZkEvm.fold16_ext_packed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fold16_ext_packed

/--
info: 'ZkEvm.dim4W_packed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.dim4W_packed

/--
info: 'ZkEvm.eval_append' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.eval_append

/--
info: 'ZkEvm.fold16_base_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fold16_base_eval

/--
info: 'ZkEvm.fold16_ext_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fold16_ext_eval

/--
info: 'ZkEvm.fun_foldLeaf_base16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_base16

/--
info: 'ZkEvm.fun_foldLeaf_ext16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_ext16

/--
info: 'ZkEvm.fun_foldLeaf_base32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_base32

/--
info: 'ZkEvm.fun_foldLeaf_ext32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_ext32

/--
info: 'ZkEvm.fun_foldLeaf_40869_base16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_40869_base16

/--
info: 'ZkEvm.fun_foldLeaf_40869_base32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_40869_base32

/--
info: 'ZkEvm.eval_foldTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.eval_foldTop

/--
info: 'ZkEvm.fun_foldLeaf_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_base

/--
info: 'ZkEvm.fun_foldLeaf_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_ext

/--
info: 'ZkEvm.fun_foldLeaf_40869_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_40869_base

/--
info: 'ZkEvm.rowW_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.rowW_of

/--
info: 'ZkEvm.radW_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.radW_of

/--
info: 'ZkEvm.fun_foldLeaf_ext_any' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_ext_any

/--
info: 'ZkEvm.allocate_Queries_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_Queries_spec

/--
info: 'ZkEvm.allocate_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_bytes_spec

/--
info: 'ZkLeanVM.Evm.SExecs.append' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Evm.SExecs.append

/--
info: 'ZkEvm.stir_folds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.stir_folds

/--
info: 'ZkEvm.stir_points' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.stir_points

/--
info: 'ZkEvm.stir_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.stir_indices

/--
info: 'ZkEvm.fun_hornerFrom_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_hornerFrom_b_spec

/--
info: 'ZkEvm.fun_hornerFrom_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_hornerFrom_spec

/--
info: 'ZkEvm.fun_sumcheck_40851_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sumcheck_40851_spec

/--
info: 'ZkEvm.fun_sumcheck_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sumcheck_b_spec

/--
info: 'ZkEvm.fun_sumcheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sumcheck_spec

/--
info: 'ZkEvm.fun_eqTable_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_eqTable_spec

/--
info: 'ZkEvm.fun_evaluateBaseHypercube_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_evaluateBaseHypercube_spec

/--
info: 'ZkEvm.fun_groups_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_groups_spec

/--
info: 'ZkEvm.fun_columns_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_columns_spec

/--
info: 'ZkEvm.fun_storeForm_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_storeForm_spec

/--
info: 'ZkEvm.fun_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_finish_spec

/--
info: 'ZkEvm.fun_zero_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_zero_spec

/--
info: 'ZkEvm.fun_fingerprint_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_fingerprint_spec

/--
info: 'ZkEvm.fun_bus_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_bus_spec

/--
info: 'ZkEvm.fun_digest_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_digest_spec

/--
info: 'ZkEvm.allocate_zero_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_zero_b_spec

/--
info: 'ZkEvm.fun_consecutive_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_consecutive_spec

/--
info: 'ZkEvm.fun_single_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_single_spec

/--
info: 'ZkEvm.fun_slice_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_slice_spec

/--
info: 'ZkEvm.fun_slice_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_slice_b_spec

/--
info: 'ZkEvm.fun_appendExtension_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_appendExtension_spec

/--
info: 'ZkEvm.fun_appendExtension_30537_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_appendExtension_30537_spec

/--
info: 'ZkEvm.fun_matchPublicMemoryExtension_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_matchPublicMemoryExtension_spec

/--
info: 'ZkEvm.fun_flattenClaim_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_flattenClaim_spec

/--
info: 'ZkEvm.fun_consecutive_47835_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_consecutive_47835_spec

/--
info: 'ZkEvm.quintic_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.quintic_eq

/--
info: 'ZkEvm.fun_quinticProduct_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_quinticProduct_spec

/--
info: 'ZkEvm.nextAt_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.nextAt_full

/--
info: 'ZkEvm.fun_statementCommon_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_statementCommon_spec

/--
info: 'ZkEvm.allocate_Statement_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_Statement_spec

/--
info: 'ZkEvm.fun_dense_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_dense_spec

/--
info: 'ZkEvm.fun_validInitialStatements_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_validInitialStatements_spec

/--
info: 'ZkEvm.fun_interleavedSelectors_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_interleavedSelectors_spec

/--
info: 'ZkEvm.eqAtIndex_succ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.eqAtIndex_succ

/--
info: 'ZkEvm.SelCache.store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.SelCache.store

/--
info: 'ZkEvm.fun_selector_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_selector_spec

/--
info: 'ZkEvm.Shared.upd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.Shared.upd

/--
info: 'ZkEvm.fun_sharedCommon_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_sharedCommon_spec

/--
info: 'ZkEvm.allocate_Cache_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_Cache_spec

/--
info: 'ZkEvm.allocate_Constraints_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_Constraints_spec

/--
info: 'ZkEvm.allocate_Commitment_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_Commitment_spec

/--
info: 'ZkEvm.allocate_Reduced_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_Reduced_spec

/--
info: 'ZkEvm.allocate_TwoCommitmentInitial_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_TwoCommitmentInitial_spec

/--
info: 'ZkEvm.allocate_Statement_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.allocate_Statement_b_spec

/--
info: 'ZkEvm.Arr.set' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.Arr.set

/--
info: 'ZkEvm.fractions_pre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fractions_pre

/--
info: 'ZkEvm.fun_fractions_low_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_fractions_low_spec

/--
info: 'ZkEvm.fractions_bus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fractions_bus

/--
info: 'ZkEvm.lookup_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.lookup_tree

/--
info: 'ZkEvm.lookup_instr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.lookup_instr

/--
info: 'ZkEvm.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.lookup_mem

/--
info: 'ZkEvm.lookup_store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.lookup_store

/--
info: 'ZkEvm.lookup_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.lookup_turn

/--
info: 'ZkEvm.fractions_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fractions_tail

/--
info: 'ZkEvm.fun_fractions_high_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.fun_fractions_high_spec

/--
info: 'ZkEvm.cdArr_length' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZkEvm.cdArr_length

/--
info: 'ZkEvm.array_allocation_size_array_struct_Round_dyn_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.array_allocation_size_array_struct_Round_dyn_spec

/--
info: 'ZkEvm.abi_decode_available_length_array_uint256_dyn_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.abi_decode_available_length_array_uint256_dyn_spec

/--
info: 'ZkEvm.abi_decode_array_uint256_dyn_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.abi_decode_array_uint256_dyn_spec

/--
info: 'ZkEvm.abi_decode_t_array_t_uint256_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.abi_decode_t_array_t_uint256_spec

/--
info: 'ZkEvm.abi_decode_array_uint256_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.abi_decode_array_uint256_spec

/--
info: 'ZkEvm.abi_decode_available_length_array_uint256_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.abi_decode_available_length_array_uint256_spec

/--
info: 'ZkEvm.abi_decode_available_length_array_uint256_dyn_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.abi_decode_available_length_array_uint256_dyn_b_spec

/--
info: 'ZkEvm.abi_decode_array_uint256_dyn_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.abi_decode_array_uint256_dyn_b_spec

/--
info: 'ZkEvm.abi_decode_array_array_uint256_dyn_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.abi_decode_array_array_uint256_dyn_spec

/--
info: 'ZkEvm.abi_decode_struct_Round_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.abi_decode_struct_Round_spec

/--
info: 'ZkEvm.Within.mono' does not depend on any axioms
-/
#guard_msgs in #print axioms ZkEvm.Within.mono

/--
info: 'ZkEvm.Fixed.kept' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.Fixed.kept

/--
info: 'ZkEvm.Dyn.kept' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.Dyn.kept

/--
info: 'ZkEvm.words_kept' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.words_kept

/--
info: 'ZkEvm.addLit_succ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.addLit_succ

/--
info: 'ZkEvm.load64_eq' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZkEvm.load64_eq

/--
info: 'ZkEvm.ConsLay.same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.ConsLay.same

/--
info: 'ZkEvm.cons_pre_lay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.cons_pre_lay

/--
info: 'ZkEvm.cons_pre_cl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.cons_pre_cl

/--
info: 'ZkEvm.ConsCl.same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.ConsCl.same

/--
info: 'ZkEvm.cons_pre_ch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.cons_pre_ch

/--
info: 'ZkEvm.cons_pre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.cons_pre

/--
info: 'ZkEvm.STurns.unroll' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.STurns.unroll

/--
info: 'ZkEvm.add_lit_lit' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZkEvm.add_lit_lit

/--
info: 'ZkEvm.scalarW2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.scalarW2

/--
info: 'ZkEvm.scalarW4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.scalarW4

/--
info: 'ZkEvm.scalarWh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.scalarWh

/--
info: 'ZkEvm.oneSubW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.oneSubW

/--
info: 'ZkEvm.subOneW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.subOneW

/--
info: 'ZkEvm.addOneW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.addOneW

/--
info: 'ZkEvm.Evl.kept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.Evl.kept

/--
info: 'ZkEvm.AirSt.frame' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.AirSt.frame

/--
info: 'ZkEvm.AirSt.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.AirSt.zero

/--
info: 'ZkEvm.AirSt.bus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.AirSt.bus

/--
info: 'ZkEvm.AirSt.finish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.AirSt.finish

/--
info: 'ZkEvm.AirSt.locAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.AirSt.locAt

/--
info: 'ZkEvm.AirSt.store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.AirSt.store

/--
info: 'ZkEvm.AirSt.inAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.AirSt.inAt

/--
info: 'ZkEvm.AirSt.slot' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.AirSt.slot

/--
info: 'ZkEvm.SExecs.withMem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.SExecs.withMem

/--
info: 'ZkEvm.SExecs.mstore'' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.SExecs.mstore'

/--
info: 'ZkEvm.Stored.intro' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.Stored.intro

/--
info: 'ZkEvm.AirSt.stored' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.AirSt.stored

/--
info: 'ZkEvm.SExecs.one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.SExecs.one

/--
info: 'ZkEvm.Evl.arr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.Evl.arr

/--
info: 'ZkEvm.getLastD16' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZkEvm.getLastD16

/--
info: 'ZkEvm.list_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.list_eq_range

/--
info: 'ZkEvm.vars493' does not depend on any axioms
-/
#guard_msgs in #print axioms ZkEvm.vars493

/--
info: 'ZkEvm.air_exec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkEvm.air_exec
