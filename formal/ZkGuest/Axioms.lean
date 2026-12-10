module

import ZkGuest.Node.Start

/-! What the theorems about the guest programs depend on. -/

/--
info: 'ZkGuest.Node.start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZkGuest.Node.start
