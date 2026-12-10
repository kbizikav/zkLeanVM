module

import ZkGuest.Node.Main
import ZkGuest.Programs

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
info: 'ZkGuest.terminal_chain_programs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.terminal_chain_programs
