module

import LeanVM.Chain.Table
import LeanVM.Chain.FixedLog

/-!
# The axioms the default target's main lemmas depend on

`Results/Axioms.lean` checks the main theorems, which need the guest proofs.
These are the lemmas they rest on that build without them.
-/

/-- info: 'LeanVM.Chain.terminal_chain_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanVM.Chain.terminal_chain_node

/-- info: 'LeanVM.Chain.chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanVM.Chain.chain_sound

/-- info: 'LeanVM.Chain.Protocol.ideal_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanVM.Chain.Protocol.ideal_of_safe

/-- info: 'LeanVM.Chain.Protocol.pr_local_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanVM.Chain.Protocol.pr_local_fault
