module

import ZkSolidity.Interchange
import ZkSolidity.Node

/-! # Dependencies of the acceptance and independent representation theorems -/

/-- info: 'ZkSolidity.Calldata.returned_implies_verifyTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkSolidity.Calldata.returned_implies_verifyTerminal

/-- info: 'ZkSolidity.Node.returned_implies_verifyTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkSolidity.Node.returned_implies_verifyTerminal

/-- info: 'ZkSolidity.Wire.evaluation_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkSolidity.Wire.evaluation_round_trip

/-- info: 'ZkSolidity.Wire.claim_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkSolidity.Wire.claim_round_trip

/-- info: 'ZkSolidity.Merkle.record_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZkSolidity.Merkle.record_total
