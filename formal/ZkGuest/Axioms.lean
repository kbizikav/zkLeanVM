module

import ZkGuest.Node.Main
import ZkGuest.Lift.Main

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
