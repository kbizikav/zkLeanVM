module

import ZkGuest.Node.Main
import ZkGuest.Node.Reduction
import ZkGuest.Node.Recovery
import ZkGuest.Node.Cost
import ZkGuest.Programs
import ZkGuest.Fixture
import ZkGuest.Replay
import ZkGuest.ReaderFinish
import ZkGuest.Composition
import ZkGuest.Barrier
import ZkGuest.Node.GenSumcheck
import ZkGuest.Node.GenCommit
import ZkGuest.Node.GenPowers
import ZkGuest.Node.GenExpand
import ZkGuest.Node.GenLog2
import ZkGuest.Node.GenEqMle
import ZkGuest.Node.GenNextMle
import ZkGuest.Node.GenEq
import ZkGuest.Node.GenHashing
import ZkGuest.Lift.GenHashing
import ZkGuest.Step0.GenHashing
import ZkGuest.Step1.GenHashing
import ZkGuest.Node.GenMerkle
import ZkGuest.Lift.GenMerkle
import ZkGuest.Step0.GenMerkle
import ZkGuest.Step1.GenMerkle
import ZkGuest.Node.GenDot
import ZkGuest.Lift.GenDot
import ZkGuest.Step0.GenDot
import ZkGuest.Step1.GenDot
import ZkGuest.Node.GenStir
import ZkGuest.Lift.GenStir
import ZkGuest.Step0.GenStir
import ZkGuest.Step1.GenStir
import ZkGuest.Node.GenSumloop
import ZkGuest.Lift.GenSumloop
import ZkGuest.Step0.GenSumloop
import ZkGuest.Step1.GenSumloop
import ZkGuest.Node.GenWhir
import ZkGuest.Lift.GenWhir
import ZkGuest.Step0.GenWhir
import ZkGuest.Step1.GenWhir
import ZkGuest.Node.GenParams
import ZkGuest.Lift.GenParams
import ZkGuest.Step0.GenParams
import ZkGuest.Step1.GenParams
import ZkGuest.Node.GenReceiveEf
import ZkGuest.Lift.GenReceiveEf
import ZkGuest.Step0.GenReceiveEf
import ZkGuest.Step1.GenReceiveEf
import ZkGuest.Node.GenFinal
import ZkGuest.Node.GenGkr
import ZkGuest.Node.GenPiop
import ZkGuest.Node.GenAir
import ZkGuest.Node.GenReduce
import ZkGuest.Node.GenZk
import ZkGuest.Node.GenRecursion
import ZkGuest.Lift.GenFinal
import ZkGuest.Lift.GenGkr
import ZkGuest.Lift.GenPiop
import ZkGuest.Lift.GenAir
import ZkGuest.Lift.GenReduce
import ZkGuest.Lift.GenZk
import ZkGuest.Lift.GenRecursion
import ZkGuest.Step0.GenFinal
import ZkGuest.Step0.GenGkr
import ZkGuest.Step0.GenPiop
import ZkGuest.Step0.GenAir
import ZkGuest.Step0.GenReduce
import ZkGuest.Step0.GenZk
import ZkGuest.Step0.GenRecursion
import ZkGuest.Step1.GenFinal
import ZkGuest.Step1.GenGkr
import ZkGuest.Step1.GenPiop
import ZkGuest.Step1.GenAir
import ZkGuest.Step1.GenReduce
import ZkGuest.Step1.GenZk
import ZkGuest.Step1.GenRecursion
import ZkGuest.Node.GenOpen
import ZkGuest.Lift.GenOpen
import ZkGuest.Step0.GenOpen
import ZkGuest.Step1.GenOpen
import ZkGuest.Node.GenGrinding
import ZkGuest.Node.GenSample
import ZkGuest.Lift.GenGrinding
import ZkGuest.Lift.GenSample
import ZkGuest.Step0.GenGrinding
import ZkGuest.Step0.GenSample
import ZkGuest.Step1.GenGrinding
import ZkGuest.Step1.GenSample

/-! What the theorems about the guest programs depend on. -/

/--
info: 'ZkGuest.Node.start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.start

/--
info: 'ZkGuest.Node.node_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.node_spec

/--
info: 'ZkGuest.Lift.lift_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.lift_spec

/--
info: 'ZkGuest.Step0.step_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.step_spec

/--
info: 'ZkGuest.Step1.step_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.step_spec

/--
info: 'ZkGuest.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.spec

/--
info: 'ZkGuest.info_in_memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.info_in_memory

/--
info: 'ZkGuest.readsInfo_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.readsInfo_congr

/--
info: 'ZkGuest.terminal_chain_programs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.terminal_chain_programs

/--
info: 'ZkGuest.Reader.AtOpening.verify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.AtOpening.verify

/--
info: 'ZkGuest.Recursion.verify_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Recursion.verify_lift

/--
info: 'ZkGuest.Reader.lift_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.lift_complete

/--
info: 'ZkGuest.Reader.lift_log_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.lift_log_error

/--
info: 'ZkGuest.Node.extractOneLevel_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.extractOneLevel_valid

/--
info: 'ZkGuest.Node.readClaims_iff' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZkGuest.Node.readClaims_iff

/--
info: 'ZkGuest.Node.accepted_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.accepted_iff

/--
info: 'ZkGuest.Node.public_region' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.public_region

/--
info: 'ZkGuest.Node.extractParent_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.extractParent_valid

/--
info: 'ZkGuest.Node.extractOneLevel_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.extractOneLevel_source

/--
info: 'ZkGuest.Node.OneLevel.FromLogs.coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.OneLevel.FromLogs.coverage

/--
info: 'ZkGuest.Node.decodeParent_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.decodeParent_eq

/--
info: 'ZkGuest.Node.decodeLift_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.decodeLift_eq

/--
info: 'ZkGuest.Node.OneLevel.Valid.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.OneLevel.Valid.endpoints

/--
info: 'ZkGuest.Node.OneLevel.Valid.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.OneLevel.Valid.distinct

/--
info: 'ZkGuest.Node.checkClaims_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.checkClaims_iff

/--
info: 'ZkGuest.Node.attach_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.attach_iff

/--
info: 'ZkGuest.Node.produceOneLevel_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.produceOneLevel_sound

/--
info: 'ZkGuest.Node.recover_one_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.recover_one_level

/--
info: 'ZkGuest.Node.failure_without_local_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.failure_without_local_calls

/--
info: 'ZkGuest.Node.index_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.index_bounds

/--
info: 'ZkGuest.Node.parent_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.parent_bounds

/--
info: 'ZkGuest.Node.child_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.child_bounds

/--
info: 'ZkGuest.Node.replay_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.replay_budget

/--
info: 'ZkGuest.Node.lookup_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.lookup_budget

/--
info: 'ZkGuest.Node.claim_checks_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.claim_checks_budget

/--
info: 'ZkGuest.Node.proof_checks_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.proof_checks_budget

/--
info: 'ZkGuest.Node.produceOneLevel_straight_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.produceOneLevel_straight_line

/--
info: 'ZkGuest.Node.produceOneLevel_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.produceOneLevel_cost

/--
info: 'ZkGuest.Node.public_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.public_marginal

/--
info: 'ZkGuest.Node.parent_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.parent_error

/--
info: 'ZkGuest.Node.parent_verifies_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.parent_verifies_both

/--
info: 'ZkGuest.Node.recover_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.recover_both

/--
info: 'ZkGuest.Node.supporting_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.supporting_log

/--
info: 'ZkGuest.Node.ideal_reader_extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.ideal_reader_extraction

/--
info: 'ZkGuest.Node.local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.local_bound

/--
info: 'ZkGuest.Node.one_level_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.one_level_failure

/--
info: 'ZkGuest.Node.one_level_knowledge_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.one_level_knowledge_soundness

/--
info: 'ZkGuest.Node.one_level_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.one_level_40

/--
info: 'ZkGuest.Node.reader_pair_knowledge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.reader_pair_knowledge

/--
info: 'ZkGuest.Node.reader_pair_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.reader_pair_40

/--
info: 'ZkGuest.Node.fixed_outputs_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.fixed_outputs_eq

/--
info: 'ZkGuest.Node.joint_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.joint_soundness

/--
info: 'ZkGuest.Node.Proposal.simulate_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Proposal.simulate_cost

/--
info: 'ZkGuest.Node.ReductionProof.consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.ReductionProof.consistent

/--
info: 'ZkGuest.Node.batch_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.batch_soundness

/--
info: 'ZkGuest.Node.batch_error_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.batch_error_40

/--
info: 'ZkGuest.Node.collisionTest_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.collisionTest_fixed

/--
info: 'ZkGuest.Node.record_collision_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.record_collision_bound

/--
info: 'ZkGuest.Node.collision_error_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.collision_error_40

/--
info: 'ZkGuest.Node.joint_error_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.joint_error_40

/--
info: 'ZkGuest.Node.fixed_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.fixed_local_bound

/--
info: 'ZkGuest.Node.ReductionProof.verify_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.ReductionProof.verify_read

/--
info: 'ZkGuest.Node.claims_of_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.claims_of_consistent

/--
info: 'ZkGuest.Node.reduction_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.reduction_cost

/--
info: 'ZkGuest.Node.one_level_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.one_level_reduction

/--
info: 'ZkGuest.Node.one_level_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.one_level_budget

/--
info: 'ZkGuest.Node.one_level_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.one_level_fixed

/--
info: 'ZkGuest.Node.one_level_reduction_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.one_level_reduction_40

/--
info: 'ZkGuest.Node.public_prover_without_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.public_prover_without_trace

/--
info: 'ZkGuest.Node.localGap_without_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.localGap_without_trace

/--
info: 'ZkGuest.Node.Witness.claims_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Witness.claims_eq

/--
info: 'ZkGuest.Node.Witness.read_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Witness.read_region

/--
info: 'ZkGuest.Logged.info' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Logged.info

/--
info: 'ZkGuest.Summed.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Summed.checked

/--
info: 'ZkGuest.ClaimReduction.domains_ne' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ClaimReduction.domains_ne

/--
info: 'ZkGuest.ClaimReduction.first_input_ne' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ClaimReduction.first_input_ne

/--
info: 'ZkGuest.ClaimReduction.public_block' does not depend on any axioms
-/
#guard_msgs in #print axioms ZkGuest.ClaimReduction.public_block

/--
info: 'ZkGuest.ClaimReduction.step_block' does not depend on any axioms
-/
#guard_msgs in #print axioms ZkGuest.ClaimReduction.step_block

/--
info: 'ZkGuest.ClaimReduction.Computed.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ClaimReduction.Computed.checked

/--
info: 'ZkGuest.ReductionSite.computed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ReductionSite.computed

/--
info: 'ZkGuest.reduction_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.reduction_bad

/--
info: 'ZkGuest.Fixture.derivable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.derivable_iff

/--
info: 'ZkGuest.Fixture.pr_not_derived' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.pr_not_derived

/--
info: 'ZkGuest.ExecutionTree.derived' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ExecutionTree.derived

/--
info: 'ZkGuest.Recursion.LoggedCalls.tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Recursion.LoggedCalls.tree

/--
info: 'ZkGuest.Recursion.tree_or_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Recursion.tree_or_obstruction

/--
info: 'ZkGuest.Node.fixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.fixed_bound

/--
info: 'ZkGuest.Node.recursion_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.recursion_bounds

/--
info: 'ZkGuest.Node.replay_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.replay_40

/--
info: 'ZkGuest.Node.fixed_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.fixed_40

/--
info: 'ZkGuest.Recursion.descent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Recursion.descent

/--
info: 'ZkGuest.Recursion.Obstruction.isolate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Recursion.Obstruction.isolate

/--
info: 'ZkGuest.Node.recording_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.recording_exists

/--
info: 'ZkGuest.Node.unresolved_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.unresolved_impossible

/--
info: 'ZkGuest.Node.pr_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.pr_unresolved

/--
info: 'ZkGuest.Node.delta_le_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.delta_le_bias

/--
info: 'ZkGuest.Fixture.residual_eq_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.residual_eq_drift

/--
info: 'ZkGuest.Node.delta_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.delta_le

/--
info: 'ZkGuest.Node.Recording.display' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recording.display

/--
info: 'ZkGuest.Recursion.Fault.breach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Recursion.Fault.breach

/--
info: 'ZkGuest.Node.delta_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.delta_recorded

/--
info: 'ZkGuest.Node.ideal_cycle_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.ideal_cycle_40

/--
info: 'ZkGuest.Node.ideal_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.ideal_40

/--
info: 'ZkGuest.Node.delta_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.delta_40

/--
info: 'ZkGuest.Node.delta_36' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.delta_36

/--
info: 'ZkGuest.Node.delta_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.delta_compact

/--
info: 'ZkGuest.Fixture.Base.leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.Base.leaf

/--
info: 'ZkGuest.Fixture.ledger_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.ledger_exists

/--
info: 'ZkGuest.Fixture.tree_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.tree_40

/--
info: 'ZkGuest.Fixture.delta_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.delta_split

/--
info: 'ZkGuest.Fixture.majority' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.majority

/--
info: 'ZkGuest.Fixture.uniform_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.uniform_delta

/--
info: 'ZkGuest.Fixture.point_delta_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.point_delta_40

/--
info: 'ZkGuest.Fixture.completeness_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.completeness_barrier

/--
info: 'ZkGuest.Fixture.success_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.success_40

/--
info: 'ZkGuest.Node.checked_replay_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.checked_replay_40

/--
info: 'ZkGuest.Reader.Read.verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Read.verifier

/--
info: 'ZkGuest.Reader.Read.first_commit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Read.first_commit

/--
info: 'ZkGuest.Reader.Header.verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Header.verifier

/--
info: 'ZkGuest.Reader.capacityFor_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.capacityFor_eq

/--
info: 'ZkGuest.Reader.continuation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.continuation

/--
info: 'ZkGuest.Reader.Header.resume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Header.resume

/--
info: 'ZkGuest.Reader.Header.read_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Header.read_slice

/--
info: 'ZkGuest.verified_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.verified_prefix

/--
info: 'ZkGuest.verified_resume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.verified_resume

/--
info: 'ZkGuest.Reader.plain_draws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.plain_draws

/--
info: 'ZkGuest.Reader.Draws.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Draws.run

/--
info: 'ZkGuest.Reader.Header.at_logup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Header.at_logup

/--
info: 'ZkGuest.Reader.AtLogUp.stalled_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.AtLogUp.stalled_iff

/--
info: 'ZkGuest.Reader.Span.bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Span.bind

/--
info: 'ZkGuest.Reader.receive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.receive

/--
info: 'ZkGuest.Reader.sumcheck_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.sumcheck_span

/--
info: 'ZkGuest.Reader.layer_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.layer_span

/--
info: 'ZkGuest.Reader.quotient_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.quotient_span

/--
info: 'ZkGuest.Reader.plain_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.plain_quotient

/--
info: 'ZkGuest.Reader.returned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.returned

/--
info: 'ZkGuest.Reader.iota_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.iota_eval

/--
info: 'ZkGuest.Reader.code_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.code_binding

/--
info: 'ZkGuest.Reader.prefix_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.prefix_slice

/--
info: 'ZkGuest.Reader.Header.buses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Header.buses

/--
info: 'ZkGuest.Reader.Started.buses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Started.buses

/--
info: 'ZkGuest.Reader.consume_claims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.consume_claims

/--
info: 'ZkGuest.Reader.column_feed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.column_feed

/--
info: 'ZkGuest.Reader.expected_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.expected_values

/--
info: 'ZkGuest.Reader.ClaimValues.unique' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZkGuest.Reader.ClaimValues.unique

/--
info: 'ZkGuest.Reader.column_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.column_span

/--
info: 'ZkGuest.Reader.Buses.columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Buses.columns

/--
info: 'ZkGuest.Reader.Columns.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Columns.gap

/--
info: 'ZkGuest.Reader.prefix_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.prefix_eval

/--
info: 'ZkGuest.Reader.initial_tally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.initial_tally

/--
info: 'ZkGuest.Reader.subtotal_eq' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZkGuest.Reader.subtotal_eq

/--
info: 'ZkGuest.Reader.execution_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.execution_entries

/--
info: 'ZkGuest.Reader.extension_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.extension_entries

/--
info: 'ZkGuest.Reader.poseidon_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.poseidon_entries

/--
info: 'ZkGuest.Reader.zeros_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.zeros_eval

/--
info: 'ZkGuest.Reader.reported_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.reported_eq

/--
info: 'ZkGuest.Reader.compared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.compared

/--
info: 'ZkGuest.Reader.air_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.air_target

/--
info: 'ZkGuest.Reader.air_rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.air_rounds

/--
info: 'ZkGuest.Reader.air_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.air_values

/--
info: 'ZkGuest.Reader.coefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.coefficient_eq

/--
info: 'ZkGuest.Reader.air_final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.air_final

/--
info: 'ZkGuest.Reader.air_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.air_read

/--
info: 'ZkGuest.Reader.Columns.opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Columns.opening

/--
info: 'ZkGuest.Reader.AtOpening.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.AtOpening.gap

/--
info: 'ZkGuest.Reader.batch_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.batch_values

/--
info: 'ZkGuest.Reader.register_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.register_sum

/--
info: 'ZkGuest.Reader.first_batch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.first_batch

/--
info: 'ZkGuest.Reader.work_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.work_span

/--
info: 'ZkGuest.Reader.folding_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.folding_span

/--
info: 'ZkGuest.Reader.leaf_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.leaf_hash

/--
info: 'ZkGuest.Reader.merkle_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.merkle_path

/--
info: 'ZkGuest.Reader.query_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.query_read

/--
info: 'ZkGuest.Reader.queries_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.queries_span

/--
info: 'ZkGuest.Reader.whir_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.whir_eq

/--
info: 'ZkGuest.Reader.turn_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.turn_reads

/--
info: 'ZkGuest.Reader.AtRound.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.AtRound.run

/--
info: 'ZkGuest.Reader.opening_rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.opening_rounds

/--
info: 'ZkGuest.Reader.final_queries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.final_queries

/--
info: 'ZkGuest.Reader.coeff_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.coeff_value

/--
info: 'ZkGuest.Reader.full_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.full_point

/--
info: 'ZkGuest.Reader.carry_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.carry_step

/--
info: 'ZkGuest.Reader.checked_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.checked_output

/--
info: 'ZkGuest.Reader.whir_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.whir_read

/--
info: 'ZkGuest.Reader.AtOpening.accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.AtOpening.accepts

/--
info: 'ZkGuest.Reader.column_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.column_range

/--
info: 'ZkGuest.Reader.stack_terms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.stack_terms

/--
info: 'ZkGuest.Reader.sparse_exec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.sparse_exec

/--
info: 'ZkGuest.Reader.sparse_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.sparse_ext

/--
info: 'ZkGuest.Reader.sparse_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.sparse_perm

/--
info: 'ZkGuest.Reader.execution_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.execution_weights

/--
info: 'ZkGuest.Reader.extension_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.extension_weights

/--
info: 'ZkGuest.Reader.poseidon_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.poseidon_weights

/--
info: 'ZkGuest.Reader.global_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.global_sum

/--
info: 'ZkGuest.Reader.caller_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.caller_sum

/--
info: 'ZkGuest.Reader.final_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.final_equation

/--
info: 'ZkGuest.Reader.lift_heights' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.lift_heights

/--
info: 'ZkGuest.Reader.AtOpening.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.AtOpening.complete

/--
info: 'ZkGuest.Reader.Masked.sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.sumcheck

/--
info: 'ZkGuest.Reader.Masked.quotient_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.quotient_span

/--
info: 'ZkGuest.Reader.Masked.buses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.buses

/--
info: 'ZkGuest.Reader.Masked.AtBuses.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.AtBuses.gap

/--
info: 'ZkGuest.Reader.Masked.computed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.computed

/--
info: 'ZkGuest.Reader.Masked.sealed_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.sealed_span

/--
info: 'ZkGuest.Reader.Masked.Blocks.sums' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.Blocks.sums

/--
info: 'ZkGuest.Reader.Masked.compared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.compared

/--
info: 'ZkGuest.Reader.Masked.AtBuses.columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.AtBuses.columns

/--
info: 'ZkGuest.Reader.Masked.AtAir.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.AtAir.gap

/--
info: 'ZkGuest.Reader.Masked.initial_stored' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.initial_stored

/--
info: 'ZkGuest.Reader.Masked.local_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.local_comparisons

/--
info: 'ZkGuest.Reader.Masked.air_final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.air_final

/--
info: 'ZkGuest.Reader.Masked.final_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.final_relation

/--
info: 'ZkGuest.Reader.Masked.LedgerAt.finish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.LedgerAt.finish

/--
info: 'ZkGuest.Reader.Masked.air_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.air_span

/--
info: 'ZkGuest.Reader.Masked.AtAir.opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.AtAir.opening

/--
info: 'ZkGuest.ProofSite.masked_opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ProofSite.masked_opening

/--
info: 'ZkGuest.ProofSite.masked_rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ProofSite.masked_rounds

/--
info: 'ZkGuest.ProofSite.masked_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ProofSite.masked_base

/--
info: 'ZkGuest.ProofSite.step_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ProofSite.step_proof

/--
info: 'ZkGuest.ProofSite.masked_air' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ProofSite.masked_air

/--
info: 'ZkGuest.Recursion.proof_evidence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Recursion.proof_evidence

/--
info: 'ZkGuest.Recursion.lift_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Recursion.lift_proof

/--
info: 'ZkGuest.Recursion.MissingLift.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Recursion.MissingLift.impossible

/--
info: 'ZkGuest.Node.compact_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.compact_error

/--
info: 'ZkGuest.Fixture.log_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Fixture.log_error

/--
info: 'ZkGuest.ProofSite.draws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ProofSite.draws

/--
info: 'ZkGuest.Reader.Masked.LineAt.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Masked.LineAt.run

/--
info: 'ZkGuest.Reader.Header.line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.Header.line

/--
info: 'ZkGuest.Reader.AtLine.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.AtLine.gap

/--
info: 'ZkGuest.ProofSite.masked_buses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ProofSite.masked_buses

/--
info: 'ZkGuest.ProofSite.at_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.ProofSite.at_line

/--
info: 'ZkGuest.verified_logup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.verified_logup

/--
info: 'ZkGuest.Reader.liftLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.liftLayer

/--
info: 'ZkGuest.Reader.stepLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Reader.stepLayer

/--
info: 'ZkGuest.reader_target_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.reader_target_wellFormed

/--
info: 'ZkGuest.node_recursion_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.node_recursion_returns

/--
info: 'ZkGuest.node_reductions_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.node_reductions_return

/--
info: 'ZkGuest.Node.Reduce.reduce_bytecode_claims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Reduce.reduce_bytecode_claims

/--
info: 'ZkGuest.Node.Reduce.reduce_original_bytecode_claims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Reduce.reduce_original_bytecode_claims

/--
info: 'ZkGuest.lift_reduction_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.lift_reduction_returns

/--
info: 'ZkGuest.step0_reduction_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.step0_reduction_returns

/--
info: 'ZkGuest.step1_reduction_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.step1_reduction_returns

/--
info: 'ZkGuest.lift_recursion_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.lift_recursion_returns

/--
info: 'ZkGuest.step0_recursion_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.step0_recursion_returns

/--
info: 'ZkGuest.step1_recursion_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.step1_recursion_returns

/--
info: 'ZkGuest.Lift.Zk.zk_recursion_n_pads_1768' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Zk.zk_recursion_n_pads_1768

/--
info: 'ZkGuest.Step0.Zk.zk_recursion_n_pads_1768' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Zk.zk_recursion_n_pads_1768

/--
info: 'ZkGuest.Step1.Zk.zk_recursion_n_pads_1768' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Zk.zk_recursion_n_pads_1768

/--
info: 'ZkGuest.chunks_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.chunks_const

/--
info: 'ZkGuest.Lift.Reduce.reduce_bytecode_claims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Reduce.reduce_bytecode_claims

/--
info: 'ZkGuest.Step0.Reduce.reduce_bytecode_claims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Reduce.reduce_bytecode_claims

/--
info: 'ZkGuest.Step1.Reduce.reduce_bytecode_claims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Reduce.reduce_bytecode_claims

/--
info: 'ZkGuest.Node.Sample.sample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Sample.sample

/--
info: 'ZkGuest.Node.Grinding.grinding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Grinding.grinding

/--
info: 'ZkGuest.Lift.Sample.sample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Sample.sample

/--
info: 'ZkGuest.Lift.Grinding.grinding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Grinding.grinding

/--
info: 'ZkGuest.Step0.Sample.sample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Sample.sample

/--
info: 'ZkGuest.Step0.Grinding.grinding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Grinding.grinding

/--
info: 'ZkGuest.Step1.Sample.sample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Sample.sample

/--
info: 'ZkGuest.Step1.Grinding.grinding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Grinding.grinding

/--
info: 'ZkGuest.Node.Sumcheck.rounds_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Sumcheck.rounds_3

/--
info: 'ZkGuest.Node.Sumcheck.rounds_11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Sumcheck.rounds_11

/--
info: 'ZkGuest.Node.Commit.commit_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Commit.commit_4

/--
info: 'ZkGuest.Node.Powers.powers_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Powers.powers_8

/--
info: 'ZkGuest.Node.Expand.expand_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Expand.expand_ext

/--
info: 'ZkGuest.Node.Log2.log2_ceil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Log2.log2_ceil

/--
info: 'ZkGuest.Node.EqMle.eq_mle_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.EqMle.eq_mle_3

/--
info: 'ZkGuest.Node.NextMle.next_mle_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.NextMle.next_mle_3

/--
info: 'ZkGuest.Node.NextMle.next_mle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.NextMle.next_mle

/--
info: 'ZkGuest.Node.EqMle.eq_mle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.EqMle.eq_mle

/--
info: 'ZkGuest.Node.Eq.product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Eq.product

/--
info: 'ZkGuest.Node.Eq.eq_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Eq.eq_base

/--
info: 'ZkGuest.Node.Eq.eq_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Eq.eq_ext

/--
info: 'ZkGuest.Node.Absorb.absorb_63' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Absorb.absorb_63

/--
info: 'ZkGuest.Node.Hashing.slice_hash_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Hashing.slice_hash_range

/--
info: 'ZkGuest.Node.Hashing.slice_hash_runtime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Hashing.slice_hash_runtime

/--
info: 'ZkGuest.Lift.Hashing.slice_hash_runtime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Hashing.slice_hash_runtime

/--
info: 'ZkGuest.Step0.Hashing.slice_hash_runtime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Hashing.slice_hash_runtime

/--
info: 'ZkGuest.Step1.Hashing.slice_hash_runtime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Hashing.slice_hash_runtime

/--
info: 'ZkGuest.Node.Merkle.height_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Merkle.height_20

/--
info: 'ZkGuest.Node.Merkle.batch_23_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Merkle.batch_23_4

/--
info: 'ZkGuest.Lift.Merkle.batch_14_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Merkle.batch_14_17

/--
info: 'ZkGuest.Lift.Merkle.height_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Merkle.height_17

/--
info: 'ZkGuest.Step0.Merkle.batch_14_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Merkle.batch_14_17

/--
info: 'ZkGuest.Step1.Merkle.batch_14_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Merkle.batch_14_17

/--
info: 'ZkGuest.Node.Dot.dot_ee' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Dot.dot_ee

/--
info: 'ZkGuest.Node.Dot.fold_ee' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Dot.fold_ee

/--
info: 'ZkGuest.Node.Dot.fold_be' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Dot.fold_be

/--
info: 'ZkGuest.Lift.Dot.fold_ee' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Dot.fold_ee

/--
info: 'ZkGuest.Lift.Dot.fold_be' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Dot.fold_be

/--
info: 'ZkGuest.Step0.Dot.fold_be' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Dot.fold_be

/--
info: 'ZkGuest.Step1.Dot.fold_be' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Dot.fold_be

/--
info: 'ZkGuest.Node.Stir.stir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Stir.stir

/--
info: 'ZkGuest.Lift.Stir.stir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Stir.stir

/--
info: 'ZkGuest.Step0.Stir.stir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Stir.stir

/--
info: 'ZkGuest.Step1.Stir.stir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Stir.stir

/--
info: 'ZkGuest.Node.Sumloop.ground' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Sumloop.ground

/--
info: 'ZkGuest.Node.Sumloop.sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Sumloop.sumcheck

/--
info: 'ZkGuest.Lift.Sumloop.ground' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Sumloop.ground

/--
info: 'ZkGuest.Lift.Sumloop.sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Sumloop.sumcheck

/--
info: 'ZkGuest.Step0.Sumloop.ground' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Sumloop.ground

/--
info: 'ZkGuest.Step0.Sumloop.sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Sumloop.sumcheck

/--
info: 'ZkGuest.Step1.Sumloop.ground' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Sumloop.ground

/--
info: 'ZkGuest.Step1.Sumloop.sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Sumloop.sumcheck

/--
info: 'ZkGuest.Node.Commit.parse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Commit.parse

/--
info: 'ZkGuest.Node.Whir.round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Whir.round

/--
info: 'ZkGuest.Lift.Commit.parse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Commit.parse

/--
info: 'ZkGuest.Lift.Whir.round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Whir.round

/--
info: 'ZkGuest.Step0.Commit.parse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Commit.parse

/--
info: 'ZkGuest.Step0.Whir.round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Whir.round

/--
info: 'ZkGuest.Step1.Commit.parse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Commit.parse

/--
info: 'ZkGuest.Step1.Whir.round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Whir.round

/--
info: 'ZkGuest.Node.Params.div_ceil_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Params.div_ceil_4

/--
info: 'ZkGuest.Node.Params.oods_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Params.oods_of

/--
info: 'ZkGuest.Node.Open.rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Open.rounds

/--
info: 'ZkGuest.Node.ReceiveEf.receive_ef_log_3_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.ReceiveEf.receive_ef_log_3_4

/--
info: 'ZkGuest.Node.Final.uni_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Final.uni_3

/--
info: 'ZkGuest.Node.Final.coeffs_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Final.coeffs_3

/--
info: 'ZkGuest.Node.Open.fill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Open.fill

/--
info: 'ZkGuest.Node.Open.finals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Open.finals

/--
info: 'ZkGuest.Node.Open.concat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Open.concat

/--
info: 'ZkGuest.Node.Open.last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Open.last

/--
info: 'ZkGuest.Node.Open.oods' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Open.oods

/--
info: 'ZkGuest.Node.Open.carry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Open.carry

/--
info: 'ZkGuest.Node.Open.whir_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Open.whir_open

/--
info: 'ZkGuest.Node.Gkr.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Gkr.step

/--
info: 'ZkGuest.Node.Gkr.layers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Gkr.layers

/--
info: 'ZkGuest.Node.Gkr.gkr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Gkr.gkr

/--
info: 'ZkGuest.Node.Piop.observe_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.observe_8

/--
info: 'ZkGuest.Node.Piop.bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.bits

/--
info: 'ZkGuest.Node.Piop.zeros_turns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.zeros_turns

/--
info: 'ZkGuest.Node.Piop.zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.zeros

/--
info: 'ZkGuest.Node.Piop.pow2_turns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.pow2_turns

/--
info: 'ZkGuest.Node.Piop.zeros_pow2_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.zeros_pow2_17

/--
info: 'ZkGuest.Node.Piop.location_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.location_prefix

/--
info: 'ZkGuest.Node.Piop.fingerprint_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.fingerprint_2

/--
info: 'ZkGuest.Node.Piop.columns_110' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.columns_110

/--
info: 'ZkGuest.Node.Piop.columns_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.columns_20

/--
info: 'ZkGuest.Node.Piop.columns_29' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.columns_29

/--
info: 'ZkGuest.Node.Piop.mle_iota' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.mle_iota

/--
info: 'ZkGuest.Node.Piop.sumcheck_11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Piop.sumcheck_11

/--
info: 'ZkGuest.Node.Recursion.part1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part1

/--
info: 'ZkGuest.Node.Recursion.part2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part2

/--
info: 'ZkGuest.Node.Recursion.part3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part3

/--
info: 'ZkGuest.Node.Recursion.part4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part4

/--
info: 'ZkGuest.Node.Recursion.part5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part5

/--
info: 'ZkGuest.Node.Recursion.part6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part6

/--
info: 'ZkGuest.Node.Recursion.part7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part7

/--
info: 'ZkGuest.Node.Recursion.part8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part8

/--
info: 'ZkGuest.Node.Recursion.part9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part9

/--
info: 'ZkGuest.Node.Recursion.part10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part10

/--
info: 'ZkGuest.Node.Recursion.part11' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part11

/--
info: 'ZkGuest.Node.Recursion.part12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part12

/--
info: 'ZkGuest.Node.Recursion.part13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part13

/--
info: 'ZkGuest.Node.Recursion.part14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part14

/--
info: 'ZkGuest.Node.Recursion.part15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part15

/--
info: 'ZkGuest.Node.Recursion.part16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part16

/--
info: 'ZkGuest.Node.Recursion.part17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part17

/--
info: 'ZkGuest.Node.Recursion.part18' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part18

/--
info: 'ZkGuest.Node.Recursion.part19' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part19

/--
info: 'ZkGuest.Node.Recursion.part20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part20

/--
info: 'ZkGuest.Node.Recursion.part21' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.part21

/--
info: 'ZkGuest.Node.Recursion.recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Recursion.recursion

/--
info: 'ZkGuest.Node.Air.table_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Air.table_0

/--
info: 'ZkGuest.Node.Air.table_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Air.table_1

/--
info: 'ZkGuest.Node.Air.table_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Air.table_2

/--
info: 'ZkGuest.Node.Air.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.Air.evaluate

/--
info: 'ZkGuest.Lift.Air.table_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Air.table_0

/--
info: 'ZkGuest.Lift.Air.table_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Air.table_1

/--
info: 'ZkGuest.Lift.Air.table_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Air.table_2

/--
info: 'ZkGuest.Lift.Air.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Air.evaluate

/--
info: 'ZkGuest.Step0.Air.table_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Air.table_0

/--
info: 'ZkGuest.Step0.Air.table_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Air.table_1

/--
info: 'ZkGuest.Step0.Air.table_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Air.table_2

/--
info: 'ZkGuest.Step0.Air.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Air.evaluate

/--
info: 'ZkGuest.Step1.Air.table_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Air.table_0

/--
info: 'ZkGuest.Step1.Air.table_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Air.table_1

/--
info: 'ZkGuest.Step1.Air.table_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Air.table_2

/--
info: 'ZkGuest.Step1.Air.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Air.evaluate

/--
info: 'ZkGuest.Lift.Params.div_ceil_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Params.div_ceil_4

/--
info: 'ZkGuest.Lift.Params.oods_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Params.oods_of

/--
info: 'ZkGuest.Lift.Open.rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Open.rounds

/--
info: 'ZkGuest.Lift.ReceiveEf.receive_ef_log_3_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.ReceiveEf.receive_ef_log_3_4

/--
info: 'ZkGuest.Lift.Final.uni_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Final.uni_3

/--
info: 'ZkGuest.Lift.Final.coeffs_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Final.coeffs_3

/--
info: 'ZkGuest.Lift.Open.fill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Open.fill

/--
info: 'ZkGuest.Lift.Open.finals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Open.finals

/--
info: 'ZkGuest.Lift.Open.concat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Open.concat

/--
info: 'ZkGuest.Lift.Open.last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Open.last

/--
info: 'ZkGuest.Lift.Open.oods' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Open.oods

/--
info: 'ZkGuest.Lift.Open.carry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Open.carry

/--
info: 'ZkGuest.Lift.Open.whir_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Open.whir_open

/--
info: 'ZkGuest.Lift.Piop.observe_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.observe_8

/--
info: 'ZkGuest.Lift.Piop.bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.bits

/--
info: 'ZkGuest.Lift.Piop.zeros_turns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.zeros_turns

/--
info: 'ZkGuest.Lift.Piop.zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.zeros

/--
info: 'ZkGuest.Lift.Piop.pow2_turns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.pow2_turns

/--
info: 'ZkGuest.Lift.Piop.zeros_pow2_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.zeros_pow2_17

/--
info: 'ZkGuest.Lift.Piop.location_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.location_prefix

/--
info: 'ZkGuest.Lift.Piop.fingerprint_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.fingerprint_2

/--
info: 'ZkGuest.Lift.Piop.columns_110' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.columns_110

/--
info: 'ZkGuest.Lift.Piop.columns_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.columns_20

/--
info: 'ZkGuest.Lift.Piop.columns_29' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.columns_29

/--
info: 'ZkGuest.Lift.Piop.mle_iota' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Lift.Piop.mle_iota

/--
info: 'ZkGuest.Step0.Params.div_ceil_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Params.div_ceil_4

/--
info: 'ZkGuest.Step0.Params.oods_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Params.oods_of

/--
info: 'ZkGuest.Step0.Open.rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Open.rounds

/--
info: 'ZkGuest.Step0.ReceiveEf.receive_ef_log_3_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.ReceiveEf.receive_ef_log_3_4

/--
info: 'ZkGuest.Step0.Final.uni_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Final.uni_3

/--
info: 'ZkGuest.Step0.Final.coeffs_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Final.coeffs_3

/--
info: 'ZkGuest.Step0.Open.fill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Open.fill

/--
info: 'ZkGuest.Step0.Open.finals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Open.finals

/--
info: 'ZkGuest.Step0.Open.concat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Open.concat

/--
info: 'ZkGuest.Step0.Open.last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Open.last

/--
info: 'ZkGuest.Step0.Open.oods' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Open.oods

/--
info: 'ZkGuest.Step0.Open.carry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Open.carry

/--
info: 'ZkGuest.Step0.Open.whir_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Open.whir_open

/--
info: 'ZkGuest.Step0.Piop.observe_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.observe_8

/--
info: 'ZkGuest.Step0.Piop.bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.bits

/--
info: 'ZkGuest.Step0.Piop.zeros_turns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.zeros_turns

/--
info: 'ZkGuest.Step0.Piop.zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.zeros

/--
info: 'ZkGuest.Step0.Piop.pow2_turns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.pow2_turns

/--
info: 'ZkGuest.Step0.Piop.zeros_pow2_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.zeros_pow2_17

/--
info: 'ZkGuest.Step0.Piop.location_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.location_prefix

/--
info: 'ZkGuest.Step0.Piop.fingerprint_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.fingerprint_2

/--
info: 'ZkGuest.Step0.Piop.columns_110' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.columns_110

/--
info: 'ZkGuest.Step0.Piop.columns_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.columns_20

/--
info: 'ZkGuest.Step0.Piop.columns_29' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.columns_29

/--
info: 'ZkGuest.Step0.Piop.mle_iota' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step0.Piop.mle_iota

/--
info: 'ZkGuest.Step1.Params.div_ceil_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Params.div_ceil_4

/--
info: 'ZkGuest.Step1.Params.oods_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Params.oods_of

/--
info: 'ZkGuest.Step1.Open.rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Open.rounds

/--
info: 'ZkGuest.Step1.ReceiveEf.receive_ef_log_3_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.ReceiveEf.receive_ef_log_3_4

/--
info: 'ZkGuest.Step1.Final.uni_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Final.uni_3

/--
info: 'ZkGuest.Step1.Final.coeffs_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Final.coeffs_3

/--
info: 'ZkGuest.Step1.Open.fill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Open.fill

/--
info: 'ZkGuest.Step1.Open.finals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Open.finals

/--
info: 'ZkGuest.Step1.Open.concat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Open.concat

/--
info: 'ZkGuest.Step1.Open.last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Open.last

/--
info: 'ZkGuest.Step1.Open.oods' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Open.oods

/--
info: 'ZkGuest.Step1.Open.carry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Open.carry

/--
info: 'ZkGuest.Step1.Open.whir_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Open.whir_open

/--
info: 'ZkGuest.Step1.Piop.observe_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.observe_8

/--
info: 'ZkGuest.Step1.Piop.bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.bits

/--
info: 'ZkGuest.Step1.Piop.zeros_turns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.zeros_turns

/--
info: 'ZkGuest.Step1.Piop.zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.zeros

/--
info: 'ZkGuest.Step1.Piop.pow2_turns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.pow2_turns

/--
info: 'ZkGuest.Step1.Piop.zeros_pow2_17' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.zeros_pow2_17

/--
info: 'ZkGuest.Step1.Piop.location_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.location_prefix

/--
info: 'ZkGuest.Step1.Piop.fingerprint_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.fingerprint_2

/--
info: 'ZkGuest.Step1.Piop.columns_110' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.columns_110

/--
info: 'ZkGuest.Step1.Piop.columns_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.columns_20

/--
info: 'ZkGuest.Step1.Piop.columns_29' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.columns_29

/--
info: 'ZkGuest.Step1.Piop.mle_iota' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Step1.Piop.mle_iota
