module

import LeanVM.Chain.Table
import LeanVM.Chain.FixedLog
import LeanVM.ZeroKnowledge.Sampler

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

/-- info: 'LeanVM.ZeroKnowledge.algebraic_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanVM.ZeroKnowledge.algebraic_zk

/-- info: 'LeanVM.ZeroKnowledge.sample_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanVM.ZeroKnowledge.sample_zk

/-- info: 'LeanVM.ZeroKnowledge.Piop.stack_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanVM.ZeroKnowledge.Piop.stack_pad

/-- info: 'LeanVM.ZeroKnowledge.Batch.total_eq_maskSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanVM.ZeroKnowledge.Batch.total_eq_maskSum

/-- info: 'LeanVM.ZeroKnowledge.Batch.replay_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanVM.ZeroKnowledge.Batch.replay_checked

/-- info: 'LeanVM.ZeroKnowledge.Opening.eval_finalMessage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanVM.ZeroKnowledge.Opening.eval_finalMessage

/-- info: 'LeanVM.ZeroKnowledge.Opening.final_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanVM.ZeroKnowledge.Opening.final_replay
