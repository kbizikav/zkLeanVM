module

import Results.Solidity
import Results.Terminal
import Results.Recursion
import Results.Application
import Results.ZeroKnowledge
import Results.ProofZk

/-!
# The axioms the main theorems depend on

Each depends on Lean's three standard axioms and nothing else: the build
fails otherwise. Axioms are inherited, so this covers every lemma they use.
-/

/-- info: 'Results.returned_implies_verifyTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Results.returned_implies_verifyTerminal

/-- info: 'Results.terminal_knowledge_soundness_40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Results.terminal_knowledge_soundness_40

/-- info: 'Results.execution_trees_40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Results.execution_trees_40

/-- info: 'Results.pr_not_coversAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Results.pr_not_coversAll

/-- info: 'Guest.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Guest.spec

/-- info: 'Results.step_algebraic_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Results.step_algebraic_zk

/-- info: 'Results.step_sample_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Results.step_sample_zk

/-- info: 'Results.step_proof_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Results.step_proof_zk
