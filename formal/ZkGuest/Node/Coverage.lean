module

public import ZkGuest.Node.Game
public import ZkGuest.LiftExtraction
public import ZkGuest.Lift.Main
public import ZkLeanVM.Extract.Coverage

@[expose] public section

/-! Both compiled programs initialize the extension field unit at address 32.
This excludes the zero table, even when the public input is zero. -/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Fs ZkLeanVM.Extract ZkLeanVM.Terminal ZkLeanVM.Whir ZkLeanVM.Guest

def nodeMultiplicity : ℕ := 99

theorem node_checks :
    Plain.checks vectorConfig (certA (nodeCert vectorConfig) 0) nodeMultiplicity = true := by
  decide +kernel

private theorem cell_nonzero {m : Memory} (one : ef m 32 = 1) : m.cell 32 ≠ 0 := by
  have first : m.cell 32 = 1 := congrArg EF.c0 one
  rw [first]
  exact one_ne_zero

variable {x : List F} {e : Execution} {t : Array F} {get : List F → Word}

theorem parent_rows (valid : e.Valid Poseidon.permute program x)
    (src : Committed vectorConfig (certA (nodeCert vectorConfig) 0) 17 t get e) :
    1844334 ≤ (Plain.nonzeroRows (get (firstRoot t)) 24 5).card := by
  have count := Plain.committed_coverage node_checks src
    (cell_nonzero (start _ valid).2.2.2.1)
  change 2106477 ≤ (Plain.nonzeroRows (get (firstRoot t)) 24 5).card + 262143 at count
  omega

theorem child_rows (valid : e.Valid Poseidon.permute Lift.program x)
    (src : Committed Reader.liftConfig Reader.liftAgreement 17 t get e) :
    1639795 ≤ (Plain.nonzeroRows (get (firstRoot t)) 23 5).card := by
  have count := Plain.committed_coverage Reader.lift_checks src
    (cell_nonzero (Lift.start _ valid).2.2.1)
  change 2164082 ≤ (Plain.nonzeroRows (get (firstRoot t)) 23 5).card + 524287 at count
  omega

private theorem parent_root {b : TInput} {hashes : HLog}
    (hit : terminalExecution Decoder.reference vectorConfig nodeMultiplicity 17 program b hashes =
      some e) :
    ((HashLog.index hashes)[firstRoot b.proof.transcript]?).isSome = true := by
  have mem := List.mem_of_find?_eq_some hit
  rw [terminalCandidates_eq] at mem
  have count := parent_rows (terminalExecution_valid Decoder.reference hit).1
    (plainExecutions_source Decoder.reference node_checks mem)
  obtain ⟨j, read⟩ := Plain.read_of_positive (lt_of_lt_of_le (by decide) count)
  refine Option.isSome_iff_ne_none.mpr fun miss => ?_
  rw [HashLog.word, HashLog.word.descend, miss] at read
  exact Bool.noConfusion (show false = true from read)

private theorem child_root {idx : IndexData}
    (hit : Reader.extractLift idx Lift.program x t = some e) :
    (idx.get .dig (firstRoot t)).isSome = true := by
  have count := child_rows (Reader.extractLift_valid hit)
    (plainExecutions_source Decoder.reference Reader.lift_checks (List.mem_of_find?_eq_some hit))
  obtain ⟨j, read⟩ := Plain.read_of_positive (lt_of_lt_of_le (by decide) count)
  refine Option.isSome_iff_ne_none.mpr fun miss => ?_
  change ((Merkle.walk idx.get 27 (Merkle.plan true j.val 23).reverse .dig
    (firstRoot t)).2.bind Merkle.finish).isSome = true at read
  rw [Merkle.walk, miss] at read
  exact Bool.noConfusion (show false = true from read)

/-- The same index serves the root check and all leaf lookups. -/
def decodeParent (b : TInput) (hashes : HLog) : Option Execution :=
  let m := HashLog.index hashes
  if (m[firstRoot b.proof.transcript]?).isSome then
    (terminalCandidates Decoder.reference vectorConfig nodeMultiplicity 17 b m).find?
      (checkRegion program b)
  else none

theorem decodeParent_eq (b : TInput) (hashes : HLog) :
    decodeParent b hashes =
      terminalExecution Decoder.reference vectorConfig nodeMultiplicity 17 program b hashes := by
  simp only [decodeParent]
  split
  · rfl
  next miss =>
    symm
    cases h : terminalExecution Decoder.reference vectorConfig nodeMultiplicity 17 program b hashes with
    | none => rfl
    | some => exact (miss (parent_root h)).elim

def decodeLift (idx : IndexData) (x : List F) (t : Array F) : Option Execution :=
  if (idx.get .dig (firstRoot t)).isSome then Reader.extractLift idx Lift.program x t else none

theorem decodeLift_eq (idx : IndexData) (x : List F) (t : Array F) :
    decodeLift idx x t = Reader.extractLift idx Lift.program x t := by
  unfold decodeLift
  split
  · rfl
  next miss =>
    symm
    cases h : Reader.extractLift idx Lift.program x t with
    | none => rfl
    | some => exact (miss (child_root h)).elim

end ZkGuest.Node
