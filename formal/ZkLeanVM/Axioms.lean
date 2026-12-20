module

import ZkLeanVM.Chain.Table
import ZkLeanVM.Chain.FixedLog

/-!
# The axioms the default target's main lemmas depend on

`Results/Axioms.lean` checks the main theorems, which need the guest proofs.
These are the lemmas they rest on that build without them.
-/

/-- info: 'ZkLeanVM.Chain.terminal_chain_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Chain.terminal_chain_node

/-- info: 'ZkLeanVM.Chain.chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Chain.chain_sound

/-- info: 'ZkLeanVM.Chain.Protocol.ideal_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.ideal_of_safe

/-- info: 'ZkLeanVM.Chain.Protocol.pr_local_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkLeanVM.Chain.Protocol.pr_local_fault
