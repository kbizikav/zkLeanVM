module

import ZkLeanVM.Run
import ZkLeanVM.Logup.Bus
import ZkLeanVM.Logup.Verify
import ZkLeanVM.Piop
import ZkLeanVM.PiopZk
import ZkLeanVM.Stacked
import ZkLeanVM.Tables
import ZkLeanVM.Vm.Link
import ZkLeanVM.Sound
import ZkLeanVM.Fs.Experiment
import ZkLeanVM.Fs.Verify
import ZkLeanVM.Fs.Plain
import ZkLeanVM.Fs.Zk
import ZkLeanVM.Fs.Size
import ZkLeanVM.Extract.Reduction
import ZkLeanVM.Extract.Reference
import ZkLeanVM.Extract.Coverage
import ZkLeanVM.Extract.Recovery
import ZkLeanVM.Extract.Observe
import ZkLeanVM.Weights
import ZkLeanVM.Whir.Open
import ZkLeanVM.Whir.ZkOpen
import ZkLeanVM.Guest.Tiny.Sound
import ZkLeanVM.Terminal.Sound
import ZkLeanVM.Terminal.Batch
import ZkLeanVM.Terminal.Experiment
import ZkLeanVM.Terminal.Reify
import ZkLeanVM.Terminal.Draws
import ZkLeanVM.Terminal.Opening
import ZkLeanVM.Terminal.Root
import ZkLeanVM.Terminal.Final
import ZkLeanVM.Terminal.Params
import ZkLeanVM.Chain.Claims
import ZkLeanVM.Chain.Tree
import ZkLeanVM.Chain.Node
import ZkLeanVM.Chain.Commit
import ZkLeanVM.Chain.Tables
import ZkLeanVM.Chain.Size
import ZkLeanVM.Chain.Table
import ZkLeanVM.Chain.Bounds
import ZkLeanVM.Chain.SelectionBound
import ZkLeanVM.Chain.Average
import ZkLeanVM.Chain.Online
import ZkLeanVM.Chain.Window
import ZkLeanVM.Chain.Simulate
import ZkLeanVM.Guest.Chunks
import ZkLeanVM.Guest.Precompile

/-!
# The axioms the theorems depend on

Each theorem below depends on Lean's three standard axioms and nothing else: the build fails
otherwise.
-/

/-- info: 'ZkLeanVM.card_EF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.card_EF

/-- info: 'ZkLeanVM.EF_inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.EF_inv_eq

/-- info: 'ZkLeanVM.evalML_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.evalML_ne

/--
info: 'ZkLeanVM.card_sumcheckBad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.card_sumcheckBad_le

/-- info: 'ZkLeanVM.sumcheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.sumcheck_sound

/-- info: 'ZkLeanVM.gkr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.gkr_sound

/--
info: 'ZkLeanVM.Logup.numerator_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Logup.numerator_eq_zero_iff

/--
info: 'ZkLeanVM.ret_verifySumcheck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.ret_verifySumcheck

/--
info: 'ZkLeanVM.verifyGkrQuotient_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.verifyGkrQuotient_sound

/--
info: 'ZkLeanVM.Logup.bus_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Logup.bus_balanced

/--
info: 'ZkLeanVM.Logup.card_busGammaBad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Logup.card_busGammaBad_le

/--
info: 'ZkLeanVM.Logup.card_busBetaBad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Logup.card_busBetaBad_le

/--
info: 'ZkLeanVM.Logup.ret_logupClaims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Logup.ret_logupClaims

/--
info: 'ZkLeanVM.Logup.claims_eq_fractions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Logup.claims_eq_fractions

/-- info: 'ZkLeanVM.Logup.layoutOk_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Logup.layoutOk_of

/--
info: 'ZkLeanVM.Logup.verifyLogup_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Logup.verifyLogup_sound

/--
info: 'ZkLeanVM.Logup.ret_verifyLogup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Logup.ret_verifyLogup

/--
info: 'ZkLeanVM.Logup.fractions_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Logup.fractions_sound

/-- info: 'ZkLeanVM.drawAvoids_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.drawAvoids_ne

/-- info: 'ZkLeanVM.card_drawBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.card_drawBad_le

/-- info: 'ZkLeanVM.Air.air_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Air.air_sound

/--
info: 'ZkLeanVM.Air.constraint_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Air.constraint_rows

/--
info: 'ZkLeanVM.Logup.fractions_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Logup.fractions_balanced

/-- info: 'ZkLeanVM.piop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.piop_sound

/-- info: 'ZkLeanVM.tables_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.tables_shape

/-- info: 'ZkLeanVM.tables_airDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.tables_airDeg

/-- info: 'ZkLeanVM.tables_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.tables_tuple

/-- info: 'ZkLeanVM.statements_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.statements_sound

/-- info: 'ZkLeanVM.stacked_witnessOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.stacked_witnessOk

/--
info: 'ZkLeanVM.piop_sound_stacked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.piop_sound_stacked

/-- info: 'ZkLeanVM.finish_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.finish_sound

/-- info: 'ZkLeanVM.card_lineBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.card_lineBad_le

/-- info: 'ZkLeanVM.padEval_maskSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.padEval_maskSum

/-- info: 'ZkLeanVM.zk_sumcheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.zk_sumcheck_sound

/-- info: 'ZkLeanVM.retZ_zkSumcheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.retZ_zkSumcheck

/-- info: 'ZkLeanVM.retZ_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.retZ_line

/-- info: 'ZkLeanVM.retZ_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.retZ_finish

/-- info: 'ZkLeanVM.topNumerator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.topNumerator_eq

/-- info: 'ZkLeanVM.numer_eq_busSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.numer_eq_busSum

/--
info: 'ZkLeanVM.zk_gkr_layer_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.zk_gkr_layer_sound

/-- info: 'ZkLeanVM.zk_gkr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.zk_gkr_sound

/--
info: 'ZkLeanVM.retZ_verifyGkrQuotientZk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.retZ_verifyGkrQuotientZk

/-- info: 'ZkLeanVM.keeps_logupClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.keeps_logupClaims

/--
info: 'ZkLeanVM.retZ_verifyLogupZk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.retZ_verifyLogupZk

/-- info: 'ZkLeanVM.claimsTrue_of_air' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.claimsTrue_of_air

/-- info: 'ZkLeanVM.air_sound_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.air_sound_zk

/--
info: 'ZkLeanVM.Logup.fractions_balanced_of_numer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Logup.fractions_balanced_of_numer

/-- info: 'ZkLeanVM.piop_sound_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.piop_sound_zk

/--
info: 'ZkLeanVM.polyDeg_airFinalValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.polyDeg_airFinalValue

/--
info: 'ZkLeanVM.card_layerLineBad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.card_layerLineBad_le

/--
info: 'ZkLeanVM.card_topLineBad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.card_topLineBad_le

/--
info: 'ZkLeanVM.card_airLineBad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.card_airLineBad_le

/--
info: 'ZkLeanVM.globalStatements_sem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.globalStatements_sem

/--
info: 'ZkLeanVM.stacked_witnessOk_sem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.stacked_witnessOk_sem

/--
info: 'ZkLeanVM.piop_sound_stacked_zk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.piop_sound_stacked_zk

/-- info: 'ZkLeanVM.Vm.bus_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.bus_count

/-- info: 'ZkLeanVM.Vm.vm_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.vm_count

/-- info: 'ZkLeanVM.Vm.Trace.Ok.legit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.Trace.Ok.legit

/-- info: 'ZkLeanVM.Vm.RowOk.step_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.RowOk.step_add

/-- info: 'ZkLeanVM.Vm.RowOk.step_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.RowOk.step_mul

/--
info: 'ZkLeanVM.Vm.RowOk.step_deref' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Vm.RowOk.step_deref

/--
info: 'ZkLeanVM.Vm.RowOk.step_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Vm.RowOk.step_jump

/--
info: 'ZkLeanVM.Vm.Trace.Ok.match_poseidon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Vm.Trace.Ok.match_poseidon

/--
info: 'ZkLeanVM.Vm.Trace.Ok.match_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Vm.Trace.Ok.match_ext

/-- info: 'ZkLeanVM.Vm.poseidon_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.poseidon_step

/-- info: 'ZkLeanVM.Vm.ext_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.ext_step

/-- info: 'ZkLeanVM.Vm.Trace.Ok.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.Trace.Ok.valid

/-- info: 'ZkLeanVM.Vm.traceOf_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.traceOf_ok

/--
info: 'ZkLeanVM.Vm.tableOffset_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Vm.tableOffset_dvd

/-- info: 'ZkLeanVM.Vm.stacked_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.stacked_valid

/-- info: 'ZkLeanVM.Vm.PSym.check_init' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.PSym.check_init

/--
info: 'ZkLeanVM.Vm.Pos.constraints_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Vm.Pos.constraints_eq

/-- info: 'ZkLeanVM.Vm.Pos.sp_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.Pos.sp_head

/-- info: 'ZkLeanVM.Vm.Pos.sp_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Vm.Pos.sp_last

/--
info: 'ZkLeanVM.Vm.poseidonAirComputes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Vm.poseidonAirComputes

/-- info: 'ZkLeanVM.run_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.run_valid

/--
info: 'ZkLeanVM.ret_verifyExecution_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.ret_verifyExecution_plain

/-- info: 'ZkLeanVM.plainTail_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.plainTail_valid

/-- info: 'ZkLeanVM.verifier_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.verifier_valid

/-- info: 'ZkLeanVM.run_valid_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.run_valid_zk

/--
info: 'ZkLeanVM.ret_verifyExecution_zk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.ret_verifyExecution_zk

/-- info: 'ZkLeanVM.zkTail_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.zkTail_valid

/-- info: 'ZkLeanVM.verifier_valid_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.verifier_valid_zk

/--
info: 'ZkLeanVM.Fs.pr_le_of_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.pr_le_of_potential

/-- info: 'ZkLeanVM.Fs.pathIn_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.pathIn_unique

/-- info: 'ZkLeanVM.Fs.role_unique'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.role_unique'

/-- info: 'ZkLeanVM.Fs.fs_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.fs_bound

/-- info: 'ZkLeanVM.Fs.fs_bound_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.fs_bound_two

/--
info: 'ZkLeanVM.Fs.ret_merkleVerifyPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.ret_merkleVerifyPath

/-- info: 'ZkLeanVM.Fs.accepts_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.accepts_of_run

/-- info: 'ZkLeanVM.Fs.seed_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.seed_sep

/-- info: 'ZkLeanVM.Fs.ks_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.ks_of_family

/-- info: 'ZkLeanVM.Fs.Reified.plainBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.Reified.plainBody

/-- info: 'ZkLeanVM.Fs.ret_seed_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.ret_seed_plain

/-- info: 'ZkLeanVM.Fs.verifier_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.verifier_plain

/-- info: 'ZkLeanVM.Fs.plainProg_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.plainProg_opens

/-- info: 'ZkLeanVM.Fs.esc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.esc_eq

/-- info: 'ZkLeanVM.Fs.E_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.E_bind

/-- info: 'ZkLeanVM.Fs.E_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.E_quiet

/-- info: 'ZkLeanVM.Fs.Eavg_sampleEFsP_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.Eavg_sampleEFsP_seq

/-- info: 'ZkLeanVM.Fs.E_verifySumcheckP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.E_verifySumcheckP

/-- info: 'ZkLeanVM.Fs.E_verifyGkrQuotientP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.E_verifyGkrQuotientP

/-- info: 'ZkLeanVM.Fs.E_verifyLogupP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.E_verifyLogupP

/-- info: 'ZkLeanVM.Fs.gkrKept_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.gkrKept_layer

/-- info: 'ZkLeanVM.Fs.good_of_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.good_of_kept

/-- info: 'ZkLeanVM.Fs.E_plainTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.E_plainTail

/-- info: 'ZkLeanVM.Fs.plain_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.plain_root

/-- info: 'ZkLeanVM.run_valid_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.run_valid_for

/-- info: 'ZkLeanVM.Fs.ks_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.ks_plain

/-- info: 'ZkLeanVM.Fs.verifier_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.verifier_zk

/--
info: 'ZkLeanVM.Fs.E_verifyLogupZkP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.E_verifyLogupZkP

/-- info: 'ZkLeanVM.Fs.gkrKeptZ_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.gkrKeptZ_layer

/--
info: 'ZkLeanVM.Fs.good_of_kept_zk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.good_of_kept_zk

/-- info: 'ZkLeanVM.run_valid_zk_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.run_valid_zk_for

/--
info: 'ZkLeanVM.Fs.finish_sound_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.finish_sound_local

/--
info: 'ZkLeanVM.Fs.holds_of_zkHoldsW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.holds_of_zkHoldsW

/-- info: 'ZkLeanVM.Fs.E_zkTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.E_zkTail

/-- info: 'ZkLeanVM.Fs.zk_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.zk_root

/-- info: 'ZkLeanVM.Fs.ks_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Fs.ks_zk

/--
info: 'ZkLeanVM.Fs.ks_plain_hiding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.ks_plain_hiding

/--
info: 'ZkLeanVM.Fs.knowledge_soundness_of_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.knowledge_soundness_of_size

/--
info: 'ZkLeanVM.Fs.verifier_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.verifier_size

/--
info: 'ZkLeanVM.Fs.verifier_size_for' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.verifier_size_for

/--
info: 'ZkLeanVM.Fs.verifier_path_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.verifier_path_size

/--
info: 'ZkLeanVM.Fs.knowledge_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.knowledge_soundness

/-- info: 'ZkLeanVM.holdsW_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.holdsW_iff

/--
info: 'ZkLeanVM.globalStatements_inRange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.globalStatements_inRange

/--
info: 'ZkLeanVM.holdsW_iff_of_inRange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.holdsW_iff_of_inRange

/--
info: 'ZkLeanVM.Whir.opening_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Whir.opening_sound

/--
info: 'ZkLeanVM.Whir.roundCode_domPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Whir.roundCode_domPt

/-- info: 'ZkLeanVM.Whir.whirSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Whir.whirSound

/--
info: 'ZkLeanVM.Whir.ks_plain_params' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Whir.ks_plain_params

/--
info: 'ZkLeanVM.Whir.colCode_domPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Whir.colCode_domPt

/--
info: 'ZkLeanVM.Whir.zk_opening_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Whir.zk_opening_sound

/-- info: 'ZkLeanVM.Whir.zkWhirSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Whir.zkWhirSound

/--
info: 'ZkLeanVM.Whir.knowledge_soundness_params' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Whir.knowledge_soundness_params

/-- info: 'ZkLeanVM.Guest.sem_of_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Guest.sem_of_after

/-- info: 'ZkLeanVM.Guest.Tiny.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Guest.Tiny.sound

/--
info: 'ZkLeanVM.Terminal.grouped_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.grouped_sound

/-- info: 'ZkLeanVM.Terminal.tables_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.tables_deg

/--
info: 'ZkLeanVM.Terminal.grouped_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.grouped_balanced

/-- info: 'ZkLeanVM.Terminal.grouped_air' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.grouped_air

/--
info: 'ZkLeanVM.Terminal.terminal_valid_for' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.terminal_valid_for

/-- info: 'ZkLeanVM.Terminal.terminal_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.terminal_valid

/-- info: 'ZkLeanVM.Terminal.batch_johnson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.batch_johnson

/-- info: 'ZkLeanVM.Terminal.batch_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.batch_theta

/-- info: 'ZkLeanVM.Terminal.ex_not_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.ex_not_fresh

/-- info: 'ZkLeanVM.Terminal.opens_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.opens_unique

/-- info: 'ZkLeanVM.Terminal.krole_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.krole_unique

/-- info: 'ZkLeanVM.Terminal.kfs_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.kfs_bound

/-- info: 'ZkLeanVM.Terminal.kfs_bound_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.kfs_bound_two

/-- info: 'ZkLeanVM.Terminal.ret_verifyPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.ret_verifyPath

/-- info: 'ZkLeanVM.Terminal.kaccepts_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.kaccepts_of_run

/-- info: 'ZkLeanVM.Terminal.ks_of_kfamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.ks_of_kfamily

/-- info: 'ZkLeanVM.Terminal.kdoomed_iff_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.kdoomed_iff_mean

/-- info: 'ZkLeanVM.Terminal.KReified.terminalBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.KReified.terminalBody

/-- info: 'ZkLeanVM.Terminal.mE_drawEFsP_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.mE_drawEFsP_le

/-- info: 'ZkLeanVM.Terminal.mE_drawIndicesP_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.mE_drawIndicesP_le

/-- info: 'ZkLeanVM.Terminal.mE_checkPowP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Terminal.mE_checkPowP

/--
info: 'ZkLeanVM.Terminal.mE_sumcheckP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.mE_sumcheckP

/--
info: 'ZkLeanVM.Terminal.mE_queryIndicesP_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.mE_queryIndicesP_le

/--
info: 'ZkLeanVM.Terminal.opening_many_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.opening_many_sound

/--
info: 'ZkLeanVM.Terminal.goodT_of_kept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.goodT_of_kept

/--
info: 'ZkLeanVM.Terminal.mE_tOpenP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.mE_tOpenP

/--
info: 'ZkLeanVM.Terminal.mE_tMidP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.mE_tMidP

/--
info: 'ZkLeanVM.Terminal.terminal_root_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.terminal_root_of

/--
info: 'ZkLeanVM.Terminal.tSeed_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.tSeed_inj

/--
info: 'ZkLeanVM.Terminal.feed_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.feed_head

/--
info: 'ZkLeanVM.Terminal.tVerify_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.tVerify_run

/--
info: 'ZkLeanVM.Terminal.grouped_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.grouped_values

/--
info: 'ZkLeanVM.Terminal.batch_domPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.batch_domPt

/--
info: 'ZkLeanVM.Terminal.terminal_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.terminal_sound

/--
info: 'ZkLeanVM.Terminal.terminal_extract_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.terminal_extract_fixed

/--
info: 'ZkLeanVM.Terminal.terminal_sound_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.terminal_sound_fixed

/--
info: 'ZkLeanVM.Chain.claims_reduce_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.claims_reduce_out

/--
info: 'ZkLeanVM.Chain.chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.chain_sound

/--
info: 'ZkLeanVM.Chain.derived_of_covered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.derived_of_covered

/--
info: 'ZkLeanVM.Chain.pr_not_derived' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.pr_not_derived

/--
info: 'ZkLeanVM.Chain.nodeStatements_hold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.nodeStatements_hold

/--
info: 'ZkLeanVM.Chain.terminal_chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.terminal_chain_sound

/--
info: 'ZkLeanVM.Chain.terminal_chain_committed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.terminal_chain_committed

/--
info: 'ZkLeanVM.Chain.half_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.half_true

/--
info: 'ZkLeanVM.Chain.terminal_chain_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.terminal_chain_tables

/--
info: 'ZkLeanVM.Terminal.krun_costs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.krun_costs

/--
info: 'ZkLeanVM.Terminal.terminal_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.terminal_size

/--
info: 'ZkLeanVM.Chain.node_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.node_size

/--
info: 'ZkLeanVM.Chain.terminal_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.terminal_chain

/--
info: 'ZkLeanVM.Terminal.MParams.ofOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Terminal.MParams.ofOk

/--
info: 'ZkLeanVM.Chain.nodeEntries_ok' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.nodeEntries_ok

/--
info: 'ZkLeanVM.Chain.terminal_chain_node' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.terminal_chain_node

/--
info: 'ZkLeanVM.Fs.pr_not_reliable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Fs.pr_not_reliable

/--
info: 'ZkLeanVM.Chain.Layer.extract_before' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Layer.extract_before

/--
info: 'ZkLeanVM.Chain.Reduction.Key.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Reduction.Key.sound

/--
info: 'ZkLeanVM.Chain.Protocol.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.covered

/--
info: 'ZkLeanVM.Chain.Protocol.pr_not_derived_of_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.pr_not_derived_of_replay

/--
info: 'ZkLeanVM.Chain.setup_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.setup_budget

/--
info: 'ZkLeanVM.Chain.setupCost_node' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.setupCost_node

/--
info: 'ZkLeanVM.Chain.nodeError_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.nodeError_40

/--
info: 'ZkLeanVM.Chain.Protocol.fixed_replay_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.fixed_replay_40

/--
info: 'ZkLeanVM.Chain.Protocol.missing_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.missing_40

/--
info: 'ZkLeanVM.Chain.Reduction.pr_not_timely' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Reduction.pr_not_timely

/--
info: 'ZkLeanVM.Chain.Reduction.prediction_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Reduction.prediction_40

/--
info: 'ZkLeanVM.Chain.Reduction.Key.Checked.rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Reduction.Key.Checked.rank_lt

/--
info: 'ZkLeanVM.Chain.Protocol.pr_breach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.pr_breach

/--
info: 'ZkLeanVM.Chain.Protocol.order_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.order_witness

/--
info: 'ZkLeanVM.Chain.Protocol.Ordered.sublist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.Ordered.sublist

/--
info: 'ZkLeanVM.Chain.Protocol.Breach.of_sublist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.Breach.of_sublist

/--
info: 'ZkLeanVM.Chain.Protocol.pr_sublist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.pr_sublist

/--
info: 'ZkLeanVM.Chain.Permutation.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Permutation.injective

/--
info: 'ZkStatement.Verifier.chunks8_eq_chunks8TR' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkStatement.Verifier.chunks8_eq_chunks8TR

/--
info: 'ZkStatement.Verifier.foldPairs_eq_foldPairsTR' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkStatement.Verifier.foldPairs_eq_foldPairsTR

/--
info: 'ZkLeanVM.Chain.uniqueCalls_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.uniqueCalls_eq

/--
info: 'ZkLeanVM.Chain.Fixed.verifier_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Fixed.verifier_log

/--
info: 'ZkLeanVM.Chain.Fixed.verifier_log_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Fixed.verifier_log_empty

/--
info: 'ZkLeanVM.Chain.Fixed.verifier_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Fixed.verifier_path

/--
info: 'ZkLeanVM.Chain.Fixed.verifier_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Fixed.verifier_run

/--
info: 'ZkLeanVM.Chain.Trace.pr_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Trace.pr_le

/--
info: 'ZkLeanVM.Chain.Trace.average_coin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Trace.average_coin

/--
info: 'ZkLeanVM.Chain.Protocol.score_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.score_range

/--
info: 'ZkLeanVM.Chain.Protocol.score_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.score_hit

/--
info: 'ZkLeanVM.Chain.Protocol.pr_breach_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.pr_breach_on

/--
info: 'ZkLeanVM.Chain.Protocol.pr_breach_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.pr_breach_average

/--
info: 'ZkLeanVM.Chain.Trace.difference_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Trace.difference_zero

/--
info: 'ZkLeanVM.Chain.Trace.average_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Trace.average_zero

/--
info: 'ZkLeanVM.Chain.Trace.joint_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Trace.joint_zero

/--
info: 'ZkLeanVM.Chain.Protocol.Selection.derived' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.Selection.derived

/--
info: 'ZkLeanVM.Chain.Protocol.pr_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.pr_selection

/--
info: 'ZkLeanVM.Chain.Protocol.pr_selection_36' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.pr_selection_36

/--
info: 'ZkLeanVM.Chain.Protocol.pr_recorded_36' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.pr_recorded_36

/--
info: 'ZkLeanVM.Guest.ofChunks_get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Guest.ofChunks_get

/--
info: 'ZkLeanVM.Guest.holds_poseidon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Guest.holds_poseidon

/--
info: 'ZkLeanVM.Guest.holds_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Guest.holds_ext

/--
info: 'ZkLeanVM.Guest.sliceHash_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Guest.sliceHash_pos

/--
info: 'ZkLeanVM.Extract.direct_knowledge_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.direct_knowledge_soundness

/--
info: 'ZkLeanVM.Extract.failure_at_2_pow_40' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.failure_at_2_pow_40

/--
info: 'ZkLeanVM.Extract.error_with_verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.error_with_verifier

/--
info: 'ZkLeanVM.Extract.error_lt_per_query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.error_lt_per_query

/--
info: 'ZkLeanVM.Extract.profile_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.profile_complete

/--
info: 'ZkLeanVM.Extract.extract_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.extract_valid


/--
info: 'ZkLeanVM.Extract.extract_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.extract_source

/--
info: 'ZkLeanVM.Extract.HashLog.word_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.HashLog.word_eq

/--
info: 'ZkLeanVM.Extract.HashLog.lookups' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.HashLog.lookups

/--
info: 'ZkLeanVM.Extract.HashLog.read_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.HashLog.read_eq

/--
info: 'ZkLeanVM.Extract.terminalCandidates_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.terminalCandidates_eq

/--
info: 'ZkLeanVM.Extract.Plain.committed_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.Plain.committed_coverage

/--
info: 'ZkLeanVM.Extract.executionCandidates_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.executionCandidates_eq

/--
info: 'ZkLeanVM.Extract.direct_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.direct_coverage

/--
info: 'ZkLeanVM.Extract.direct_recovery_rate' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.direct_recovery_rate

/--
info: 'ZkLeanVM.Extract.recover_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.recover_direct

/--
info: 'ZkLeanVM.Extract.recover_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.recover_plain

/--
info: 'ZkLeanVM.Extract.Plain.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.Plain.complete

/--
info: 'ZkLeanVM.Extract.plainExecutions_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.plainExecutions_source

/--
info: 'ZkLeanVM.Extract.terminalExecution_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.terminalExecution_complete

/--
info: 'ZkLeanVM.Extract.recorded_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.recorded_size

/--
info: 'ZkLeanVM.Extract.withHashes_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.withHashes_marginal

/--
info: 'ZkLeanVM.Extract.nonrecursive_knowledge_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.nonrecursive_knowledge_soundness

/--
info: 'ZkLeanVM.Extract.witness_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.witness_reduction

/--
info: 'ZkLeanVM.Extract.produceWitness_straight_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.produceWitness_straight_line

/--
info: 'ZkLeanVM.Extract.produceWitness_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.produceWitness_sound

/--
info: 'ZkLeanVM.Extract.produceWitness_query_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.produceWitness_query_bound

/--
info: 'ZkLeanVM.Extract.paid_log_length_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.paid_log_length_le

/--
info: 'ZkLeanVM.Extract.index_size_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.index_size_le

/-- info: 'ZkLeanVM.Extract.merkle_lookups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Extract.merkle_lookups

/--
info: 'ZkLeanVM.Extract.decoding_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.decoding_cost

/--
info: 'ZkLeanVM.Extract.decoded_table_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.decoded_table_size

/--
info: 'ZkLeanVM.Extract.candidate_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.candidate_bounds

/--
info: 'ZkLeanVM.Extract.replay_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.replay_size

/--
info: 'ZkLeanVM.Extract.replay_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.replay_cost

/--
info: 'ZkLeanVM.Extract.Transform.tryTable_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.Transform.tryTable_eq

/--
info: 'ZkLeanVM.Extract.Reference.dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.Reference.dimensions

/--
info: 'ZkLeanVM.Extract.Reference.workspace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.Reference.workspace

/--
info: 'ZkLeanVM.Extract.Reference.search' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.Reference.search

/--
info: 'ZkLeanVM.Extract.Reference.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.Reference.residual

/--
info: 'ZkLeanVM.Extract.Reference.candidate_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkLeanVM.Extract.Reference.candidate_count
