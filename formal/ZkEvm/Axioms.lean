module

import ZkEvm.Field
import ZkEvm.MulAdd
import ZkEvm.Eq
import ZkEvm.Air
import ZkEvm.Scalar
import ZkEvm.FromBase
import ZkEvm.Challenger
import ZkEvm.Transcript
import ZkEvm.Stream
import ZkEvm.SampleLanes
import ZkEvm.Sampling
import ZkEvm.Solidity
import ZkEvm.Array
import ZkEvm.Reader
import ZkEvm.ObservationLanes
import ZkEvm.ObservationBytes
import ZkEvm.ObservationMemory
import ZkEvm.ObservationArray
import ZkEvm.Observe
import ZkEvm.ExtensionCodec
import ZkEvm.ExtensionChecks
import ZkEvm.ExtensionResult
import ZkEvm.ExtensionLoop
import ZkEvm.Extension
import ZkEvm.ExtensionThree
import ZkEvm.Merkle
import ZkEvm.MerkleKeys
import ZkEvm.MerkleRows
import ZkEvm.Sorted
import ZkEvm.Walk
import ZkEvm.Walk3
import ZkEvm.Path
import ZkEvm.MerkleFront
import ZkEvm.MerkleCalls
import ZkEvm.Util
import ZkEvm.Pow
import ZkEvm.Fold
import ZkEvm.DotLanes
import ZkEvm.Radix
import ZkEvm.Table
import ZkEvm.TableDot
import ZkEvm.DotField
import ZkEvm.BaseLeaf
import ZkEvm.LeafTable
import ZkEvm.Dot
import ZkEvm.InputReady
import ZkEvm.FractionHigh
import ZkEvm.FractionLow
import ZkEvm.QuinticProduct
import ZkEvm.Selector
import ZkEvm.Validation
import ZkEvm.Interleaved
import ZkEvm.SharedCommon
import ZkEvm.PublicMemory
import ZkEvm.Consecutive
import ZkEvm.FlattenClaim
import ZkEvm.Cube
import ZkEvm.StirPoints
import ZkEvm.StirFolds
import ZkEvm.SumTwelve
import ZkEvm.Abi
import ZkEvm.Parts
import ZkEvm.Single
import ZkEvm.Execution

/-!
# The axioms the theorems of the contracts depend on

Each theorem below depends on Lean's standard axioms and nothing else: the build fails otherwise.
-/

/-! ## Packed field operations -/

/-- info: 'ZkEvm.ProductLanes.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.ProductLanes.read

/-- info: 'ZkEvm.mulW_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.mulW_toNat

/-- info: 'ZkEvm.mulW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.mulW_packed

/-- info: 'ZkEvm.addW_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.addW_toNat

/-- info: 'ZkEvm.subW_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.subW_toNat

/-- info: 'ZkEvm.addW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.addW_packed

/-- info: 'ZkEvm.subW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.subW_packed

/-- info: 'ZkEvm.fun_mulPacked_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_mulPacked_spec

/-- info: 'ZkEvm.fun_add_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_add_spec

/-- info: 'ZkEvm.fun_sub_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sub_spec

/-- info: 'ZkEvm.fun_add_b_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_add_b_spec

/-- info: 'ZkEvm.fun_sub_d_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sub_d_spec

/-- info: 'ZkEvm.fun_sub_b_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sub_b_spec

/-- info: 'ZkEvm.fun_sub_e_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sub_e_spec

/-- info: 'ZkEvm.fun_add_c_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_add_c_spec

/-- info: 'ZkEvm.fun_sub_c_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sub_c_spec

/-- info: 'ZkEvm.usr_addLanes_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_addLanes_c_spec

/-- info: 'ZkEvm.usr_subLanes_d_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_subLanes_d_spec

/-- info: 'ZkEvm.usr_addLanes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_addLanes_spec

/-- info: 'ZkEvm.usr_addLanes_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_addLanes_b_spec

/-- info: 'ZkEvm.usr_subLanes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_subLanes_spec

/-- info: 'ZkEvm.usr_subLanes_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_subLanes_b_spec

/-- info: 'ZkEvm.usr_subLanes_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_subLanes_c_spec

/-- info: 'ZkEvm.scalarW_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.scalarW_toNat

/-- info: 'ZkEvm.scalarW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.scalarW_packed

/-- info: 'ZkEvm.fromBase_packed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fromBase_packed

/-- info: 'ZkEvm.fun_validatePacked_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_validatePacked_spec

/-- info: 'ZkEvm.validW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.validW_packed

/-- info: 'ZkEvm.squareW_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.squareW_eq

/-- info: 'ZkEvm.squareW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.squareW_packed

/-- info: 'ZkEvm.fun_squarePacked_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_squarePacked_spec

/-- info: 'ZkEvm.mulAddW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.mulAddW_packed

/-- info: 'ZkEvm.fun_mulAdd_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_mulAdd_spec

/-- info: 'ZkEvm.fun_mulAdd_b_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_mulAdd_b_spec

/-- info: 'ZkEvm.fun_eq_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_eq_spec

/-- info: 'ZkEvm.eqW_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.eqW_toNat

/-- info: 'ZkEvm.eqW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.eqW_packed

/-- info: 'ZkEvm.quinticDomain_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.quinticDomain_packed

/-- info: 'ZkEvm.quinticDomain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.quinticDomain_spec

/-- info: 'ZkEvm.flagAddW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.flagAddW_packed

/-- info: 'ZkEvm.flagDerefW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.flagDerefW_packed

/-- info: 'ZkEvm.flagPrecompileW_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.flagPrecompileW_packed

/-- info: 'ZkEvm.executionFlags_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.executionFlags_spec

/-- info: 'ZkEvm.fun_zero_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_zero_spec

/-- info: 'ZkEvm.derefAddress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.derefAddress_spec

/-- info: 'ZkEvm.derefValue_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.derefValue_spec

/-- info: 'ZkEvm.checked_fromBase_packed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.checked_fromBase_packed

/-- info: 'ZkEvm.fun_single_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_single_spec

/-- info: 'ZkEvm.boundary_fromBase_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.boundary_fromBase_spec

/-- info: 'ZkEvm.row_fromBase_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.row_fromBase_spec

/-- info: 'ZkEvm.constant_fromBase_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.constant_fromBase_spec

/-- info: 'ZkEvm.hypercube_fromBase_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.hypercube_fromBase_spec

/-! ## Memory -/

/-- info: 'ZkLeanVM.Evm.byteAt_writeBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Evm.byteAt_writeBytes

/-- info: 'ZkLeanVM.Evm.Machine.load_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Evm.Machine.load_store

/-! ## Transcript and proof reads -/

/-- info: 'ZkEvm.fun_ensureCapacity_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_ensureCapacity_wide_spec

/-- info: 'ZkEvm.fun_ensureCapacity_b_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_ensureCapacity_b_wide_spec

/-- info: 'ZkEvm.fun_ensureCapacity_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_ensureCapacity_b_spec

/-- info: 'ZkEvm.fun_ensureCapacity_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_ensureCapacity_spec

/-- info: 'ZkEvm.allocate_memory_g_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.allocate_memory_g_spec

/-- info: 'ZkEvm.sampleUint32Block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.sampleUint32Block_spec

/-- info: 'ZkEvm.fun_sampleBitsUnchecked_u32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sampleBitsUnchecked_u32_spec

/-- info: 'ZkEvm.sampleUint32Block_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.sampleUint32Block_run

/-- info: 'ZkEvm.fun_sampleBitsUnchecked_u32_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sampleBitsUnchecked_u32_run

/-- info: 'ZkEvm.fun_sampleBitsUnchecked_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sampleBitsUnchecked_spec

/-- info: 'ZkEvm.fun_duplex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_duplex_spec

/-- info: 'ZkEvm.fun_appendWord8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_appendWord8_spec

/-- info: 'ZkEvm.reverseLanes_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.reverseLanes_packed

/-- info: 'ZkEvm.unpack_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.unpack_valid

/-- info: 'ZkEvm.digest_matches_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.digest_matches_source

/-- info: 'ZkEvm.sampler_matches_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.sampler_matches_source

/-- info: 'ZkEvm.sampleSuffix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.sampleSuffix_spec

/-- info: 'ZkEvm.fun_sampleExt5Packed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sampleExt5Packed_spec

/-- info: 'ZkEvm.fun_sampleExt5Packed_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sampleExt5Packed_b_spec

/-- info: 'ZkEvm.fun_sampleExt5Packed_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sampleExt5Packed_c_spec

/-- info: 'ZkEvm.scalarSuffix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.scalarSuffix_spec

/-- info: 'ZkEvm.sampleExt5Packed_scalarSuffix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.sampleExt5Packed_scalarSuffix_spec

/-- info: 'ZkEvm.sampleExt5Packed_b_scalarSuffix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.sampleExt5Packed_b_scalarSuffix_spec

/-- info: 'ZkEvm.sampleExt5Packed_c_scalarSuffix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.sampleExt5Packed_c_scalarSuffix_spec

/-- info: 'ZkEvm.array_allocation_size_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.array_allocation_size_spec

/-- info: 'ZkEvm.index_dyn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.index_dyn_spec

/-- info: 'ZkEvm.allocate_zero_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.allocate_zero_spec

/-- info: 'ZkEvm.allocate_zero_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.allocate_zero_b_spec

/-- info: 'ZkEvm.allocate_zero_d_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.allocate_zero_d_spec

/-- info: 'ZkEvm.fun_sampleMany_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sampleMany_spec

/-- info: 'ZkEvm.fun_readBase_eq' does not depend on any axioms -/
#guard_msgs in #print axioms ZkEvm.fun_readBase_eq

/-- info: 'ZkEvm.checkPow_readBase_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZkEvm.checkPow_readBase_eq

/-- info: 'ZkEvm.readBaseCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.readBaseCode_spec

/-- info: 'ZkEvm.fun_readBase_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_readBase_spec

/-- info: 'ZkEvm.checkPow_readBase_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.checkPow_readBase_spec

/-- info: 'ZkEvm.fun_sampleBits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sampleBits_spec

/-- info: 'ZkEvm.runK_checkPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.runK_checkPow

/-- info: 'ZkEvm.fun_checkPow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_checkPow_spec

/-- info: 'ZkEvm.usr_bswapLanes_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_bswapLanes_spec

/-- info: 'ZkEvm.observeBytesCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.observeBytesCode_spec

/-- info: 'ZkEvm.observeCalldataCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.observeCalldataCode_spec

/-- info: 'ZkEvm.observeCalldata_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.observeCalldata_large

/-- info: 'ZkEvm.Observed.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.Observed.finish

/-- info: 'ZkEvm.observeFullCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.observeFullCode_spec

/-- info: 'ZkEvm.observePartialCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.observePartialCode_spec

/-- info: 'ZkEvm.observeCommit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.observeCommit_spec

/-- info: 'ZkEvm.observeRemainder_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.observeRemainder_spec

/-- info: 'ZkEvm.observeAfterGrowth_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.observeAfterGrowth_spec

/-- info: 'ZkEvm.appendDigest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.appendDigest_spec

/-- info: 'ZkEvm.fun_observeBases8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_observeBases8_spec

/-- info: 'ZkEvm.fun_observe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_observe_spec

/-- info: 'ZkEvm.fun_observe_singleton_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_observe_singleton_spec

/-- info: 'ZkEvm.usr_decode_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_decode_spec

/-- info: 'ZkEvm.swap_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.swap_valid

/-- info: 'ZkEvm.rejectExtensions_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.rejectExtensions_spec

/-- info: 'ZkEvm.rejectExtensions_three_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.rejectExtensions_three_spec

/-- info: 'ZkEvm.extElement_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.extElement_canonical

/-- info: 'ZkEvm.ExtensionPlan.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.ExtensionPlan.run

/-- info: 'ZkEvm.ExtensionProgress.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.ExtensionProgress.finish

/-- info: 'ZkEvm.pairReadCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.pairReadCode_spec

/-- info: 'ZkEvm.oddReadCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.oddReadCode_spec

/-- info: 'ZkEvm.extensionValidationCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.extensionValidationCode_spec

/-- info: 'ZkEvm.extensionAbsorbCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.extensionAbsorbCode_spec

/-- info: 'ZkEvm.fun_readExtension_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_readExtension_b_spec

/-- info: 'ZkEvm.pairThreeCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.pairThreeCode_spec

/-- info: 'ZkEvm.thirdReadCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.thirdReadCode_spec

/-- info: 'ZkEvm.threeAbsorbCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.threeAbsorbCode_spec

/-- info: 'ZkEvm.fun_readExtension_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_readExtension_spec

/-! ## Merkle openings -/

/-- info: 'ZkEvm.levels_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.levels_opens

/-- info: 'ZkEvm.usr_sortKeys_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_sortKeys_spec

/-- info: 'ZkEvm.usr_hashRows_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_hashRows_b_spec

/-- info: 'ZkEvm.usr_hashRows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_hashRows_spec

/-- info: 'ZkEvm.usr_writeUnique_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_writeUnique_spec

/-- info: 'ZkEvm.usr_writeUnique_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_writeUnique_b_spec

/-- info: 'ZkEvm.stir_sortedUnique_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.stir_sortedUnique_spec

/-- info: 'ZkEvm.SortedRows.ordinal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.SortedRows.ordinal

/-- info: 'ZkEvm.rounds_sortedUnique_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.rounds_sortedUnique_spec

/-- info: 'ZkEvm.usr_walk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_walk_spec

/-- info: 'ZkEvm.levels3_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.levels3_proj

/-- info: 'ZkEvm.usr_walk3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_walk3_spec

/-- info: 'ZkEvm.runK_verifyPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.runK_verifyPath

/-- info: 'ZkEvm.rowOk_scalars' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.rowOk_scalars

/-- info: 'ZkEvm.SortedRows.entrySpace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.SortedRows.entrySpace

/-- info: 'ZkEvm.EntrySpace.column' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.EntrySpace.column

/-- info: 'ZkEvm.EntrySpace.hashOne_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.EntrySpace.hashOne_spec

/-- info: 'ZkEvm.EntrySpace.hashThree_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.EntrySpace.hashThree_spec

/-- info: 'ZkEvm.EntrySpace.front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.EntrySpace.front

/-- info: 'ZkEvm.EntrySpace.front3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.EntrySpace.front3

/-- info: 'ZkEvm.levels3_root_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.levels3_root_proj

/-- info: 'ZkEvm.SortedRows.queryPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.SortedRows.queryPath

/-- info: 'ZkEvm.stir_walk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.stir_walk_spec

/-- info: 'ZkEvm.rounds_walk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.rounds_walk_spec

/-! ## Bounds and indexing -/

/-- info: 'ZkEvm.memory_array_index_access_uint256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.memory_array_index_access_uint256_spec

/-- info: 'ZkEvm.checked_sub_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.checked_sub_spec

/-- info: 'ZkEvm.checked_mul_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.checked_mul_spec

/-- info: 'ZkEvm.index_const_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.index_const_spec

/-- info: 'ZkEvm.fun_inBounds_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_inBounds_spec

/-! ## Grouped lookups and AIR constraints -/

/-- info: 'ZkEvm.fractions_bounds_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fractions_bounds_spec

/-- info: 'ZkEvm.fractions_beta_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fractions_beta_spec

/-- info: 'ZkEvm.execution_bounds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.execution_bounds_spec

/-- info: 'ZkEvm.quintic_bounds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.quintic_bounds_spec

/-- info: 'ZkEvm.hash_bounds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.hash_bounds_spec

/-- info: 'ZkEvm.copyHashState_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.copyHashState_spec

/-- info: 'ZkEvm.reduceQuintic_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.reduceQuintic_spec

/-- info: 'ZkEvm.hashAir_prepareRadix80_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.hashAir_prepareRadix80_spec

/-- info: 'ZkEvm.radix80Out_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.radix80Out_packed

/-! ## Powers and WHIR leaf evaluation -/

/-- info: 'ZkEvm.fun_log2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_log2_spec

/-- info: 'ZkEvm.fun_powBaseMany_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_powBaseMany_spec

/-- info: 'ZkEvm.fun_computeDim4EqWeights_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_computeDim4EqWeights_spec

/-- info: 'ZkEvm.fun_prepareRowWeights_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_prepareRowWeights_spec

/-- info: 'ZkEvm.prepareTable16_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.prepareTable16_spec

/-- info: 'ZkEvm.prepareTable32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.prepareTable32_spec

/-- info: 'ZkEvm.fun_foldLeaf_base16_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_base16_spec

/-- info: 'ZkEvm.fun_foldLeaf_base32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_base32_spec

/-- info: 'ZkEvm.tableOut_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.tableOut_packed

/-- info: 'ZkEvm.fun_foldLeaf_base16_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_base16_packed

/-- info: 'ZkEvm.fun_foldLeaf_base32_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_base32_packed

/-- info: 'ZkEvm.dim4W_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.dim4W_packed

/-- info: 'ZkEvm.baseDot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.baseDot_eq

/-- info: 'ZkEvm.eqWeight_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.eqWeight_cons

/-- info: 'ZkEvm.fun_foldLeaf_base_mle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_base_mle

/-- info: 'ZkEvm.prepareLeaf16_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.prepareLeaf16_spec

/-- info: 'ZkEvm.prepareLeaf32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.prepareLeaf32_spec

/-- info: 'ZkEvm.usr_accumulate_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.usr_accumulate_spec

/-- info: 'ZkEvm.fun_evaluateFinalRow16_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_evaluateFinalRow16_spec

/-- info: 'ZkEvm.fun_foldLeaf_ext16_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_ext16_spec

/-- info: 'ZkEvm.fun_foldLeaf_ext32_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_ext32_spec

/-! ## Extension leaves and STIR -/

/-- info: 'ZkEvm.fold16_ext_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fold16_ext_packed

/-- info: 'ZkEvm.fun_foldLeaf_ext16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_ext16

/-- info: 'ZkEvm.fun_foldLeaf_ext32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_ext32

/-- info: 'ZkEvm.fun_foldLeaf_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_ext

/-- info: 'ZkEvm.fun_foldLeaf_ext_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_foldLeaf_ext_any

/-- info: 'ZkEvm.stir_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.stir_indices

/-- info: 'ZkEvm.stir_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.stir_points

/-- info: 'ZkEvm.stir_prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.stir_prepare

/-- info: 'ZkEvm.stir_folds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.stir_folds

/-! ## Sumcheck and the base hypercube -/

/-- info: 'ZkEvm.fun_hornerFrom_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_hornerFrom_spec

/-- info: 'ZkEvm.fun_sumcheck_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sumcheck_b_spec

/-- info: 'ZkEvm.fun_sumcheck_c_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sumcheck_c_spec

/-- info: 'ZkEvm.fun_sumcheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sumcheck_spec

/-- info: 'ZkEvm.fun_eqTable_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_eqTable_spec

/-- info: 'ZkEvm.fun_evaluateBaseHypercube_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_evaluateBaseHypercube_spec

/-! ## Statements and public memory -/

/-- info: 'ZkEvm.fun_statementCommon_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_statementCommon_spec

/-- info: 'ZkEvm.fun_dense_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_dense_spec

/-- info: 'ZkEvm.fun_statementAt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_statementAt_spec

/-- info: 'ZkEvm.fun_validInitialStatements_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_validInitialStatements_spec

/-- info: 'ZkEvm.fun_interleavedSelectors_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_interleavedSelectors_spec

/-- info: 'ZkEvm.fun_selector_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_selector_spec

/-- info: 'ZkEvm.fun_sharedCommon_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_sharedCommon_spec

/-- info: 'ZkEvm.fun_single_array_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_single_array_spec

/-- info: 'ZkEvm.fun_single_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_single_b_spec

/-- info: 'ZkEvm.fun_consecutive_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_consecutive_b_spec

/-- info: 'ZkEvm.fun_consecutive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_consecutive_spec

/-- info: 'ZkEvm.fun_appendExtension_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_appendExtension_b_spec

/-- info: 'ZkEvm.fun_appendExtension_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_appendExtension_spec

/-- info: 'ZkEvm.fun_matchPublicMemoryExtension_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_matchPublicMemoryExtension_spec

/-- info: 'ZkEvm.fun_flattenClaim_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_flattenClaim_spec

/-! ## Decoding, constraints and grouped lookups -/

/-- info: 'ZkEvm.abi_decode_array_uint256_dyn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.abi_decode_array_uint256_dyn_spec

/-- info: 'ZkEvm.abi_decode_array_uint256_dyn_b_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.abi_decode_array_uint256_dyn_b_spec

/-- info: 'ZkEvm.abi_decode_t_array_t_uint256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.abi_decode_t_array_t_uint256_spec

/-- info: 'ZkEvm.abi_decode_array_uint256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.abi_decode_array_uint256_spec

/-- info: 'ZkEvm.abi_decode_struct_Round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.abi_decode_struct_Round_spec

/-- info: 'ZkEvm.cons_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.cons_pre

/-- info: 'ZkEvm.fun_groups_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_groups_spec

/-- info: 'ZkEvm.fun_columns_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_columns_spec

/-- info: 'ZkEvm.fun_slice_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_slice_spec

/-- info: 'ZkEvm.fun_digest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_digest_spec

/-- info: 'ZkEvm.fun_storeForm_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_storeForm_spec

/-- info: 'ZkEvm.fun_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_finish_spec

/-- info: 'ZkEvm.fun_bus_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_bus_spec

/-- info: 'ZkEvm.fun_karatsuba3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_karatsuba3_spec

/-- info: 'ZkEvm.fun_quinticProduct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_quinticProduct_spec

/-- info: 'ZkEvm.fun_firstUnencodable_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_firstUnencodable_spec

/-- info: 'ZkEvm.fun_fractions_low_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_fractions_low_spec

/-- info: 'ZkEvm.fun_fractions_high_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.fun_fractions_high_spec

/-- info: 'ZkEvm.air_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkEvm.air_exec
