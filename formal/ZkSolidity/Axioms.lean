module

import Lean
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

/- A future call to the reference verifier from the return flag would make the
implication circular. Check both the excluded calls and the modeled path. -/
open Lean ZkLeanVM.Terminal

run_cmd do
  let env ← getEnv
  let mut pending := [``ZkSolidity.Calldata.returned]
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if let some c := env.find? name then
      for ref in c.getUsedConstantsAsSet do
        pending := ref :: pending
  for ref in [``verifyTerminal, ``verifyTerminalM, ``terminalBody, ``finalEvaluation,
      ``groupedStatements, ``verifyWhirMany, ``verifyPath] do
    if seen.contains ref then throwError "source acceptance depends on {ref}"
  for ref in [``ZkSolidity.claim, ``ZkSolidity.Grouped.evaluate, ``ZkSolidity.Whir.threeCommitmentRounds,
      ``ZkSolidity.Merkle.rooted, ``ZkSolidity.Mds.pair] do
    unless seen.contains ref do throwError "missing source operation {ref}"
