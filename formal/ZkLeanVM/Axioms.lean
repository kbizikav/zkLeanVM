module

import ZkLeanVM.Run
import ZkLeanVM.Logup.Bus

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
