module

public import ZkGuest.Node.Coverage

@[expose] public section

/-!
# One node and its two Lift executions

The child keys come from the selected parent's reader frames. The same
index is used for both children even if some of their paths coincide.
-/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Extract ZkLeanVM.Terminal ZkGuest.Recursion

def extractParent (b : TInput) (hashes : HLog) : Option Execution :=
  if b.publicInput.length == publicInputLen && (readClaims b).isSome then
    decodeParent b hashes
  else none

private theorem parent_hit {b : TInput} {hashes : HLog} {e : Execution}
    (hit : extractParent b hashes = some e) :
    terminalExecution Decoder.reference vectorConfig nodeMultiplicity 17 program b hashes = some e := by
  simp only [extractParent, decodeParent_eq] at hit
  split at hit
  · exact hit
  · contradiction

theorem extractParent_valid {b : TInput} {hashes : HLog} {e : Execution}
    (hit : extractParent b hashes = some e) : RegionRun b.publicInput b.region program e :=
  terminalExecution_valid Decoder.reference (parent_hit hit)

def extractChild (idx : IndexData) (parent : Execution) (j : Fin 2) : Option Execution :=
  decodeLift idx (liftInput parent j) (liftPrefix parent j)

structure OneLevel where
  parent : Execution
  children : Fin 2 → Execution

def OneLevel.Valid (b : TInput) (w : OneLevel) : Prop :=
  RegionRun b.publicInput b.region program w.parent ∧
  ∀ j, (w.children j).Valid Poseidon.permute Lift.program (liftInput w.parent j) ∧
    Lift.leaf (w.children j) = leaves w.parent j

def sameRecord (a b : StepInfo BClaim) : Bool :=
  decide (a.claim = b.claim ∧ a.cap = b.cap ∧ a.statement = b.statement)

private theorem sameRecord_iff (a b : StepInfo BClaim) : sameRecord a b = true ↔ a = b := by
  cases a
  cases b
  simp [sameRecord]

/-- Reject a different preimage even if both hashes are equal. -/
def extractOneLevel (b : TInput) (hashes : HLog) (prior : Edges) : Option OneLevel :=
  -- Both Lift decoders require a recorded root. Avoid building the terminal index without one.
  if prior.isEmpty then none else do
    let parent ← extractParent b hashes
    let idx := indexEdges prior.reverse
    let left ← extractChild idx parent 0
    let right ← extractChild idx parent 1
    if sameRecord (Lift.leaf left) (leaves parent 0) &&
        sameRecord (Lift.leaf right) (leaves parent 1) then
      some ⟨parent, ![left, right]⟩
    else none

variable {b : TInput} {hashes : HLog} {prior : Edges} {parent child : Execution} {j : Fin 2}

theorem extractChild_valid {idx : IndexData} (hit : extractChild idx parent j = some child) :
    child.Valid Poseidon.permute Lift.program (liftInput parent j) :=
  Reader.extractLift_valid (by simpa only [extractChild, decodeLift_eq] using hit)

theorem extractOneLevel_valid {w : OneLevel} (hit : extractOneLevel b hashes prior = some w) :
    w.Valid b ∧ extractParent b hashes = some w.parent ∧
      ∀ j, extractChild (indexEdges prior.reverse) w.parent j = some (w.children j) := by
  unfold extractOneLevel at hit
  split at hit
  · contradiction
  obtain ⟨root, hr, rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨left, hl, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨right, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i records
    obtain rfl := Option.some.inj rest
    obtain ⟨a, b'⟩ := Bool.and_eq_true _ _ |>.mp records
    refine ⟨⟨extractParent_valid hr, ?_⟩, hr, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨extractChild_valid hl, (sameRecord_iff _ _).mp a⟩
      · exact ⟨extractChild_valid ht, (sameRecord_iff _ _).mp b'⟩
    · intro i
      fin_cases i
      · exact hl
      · exact ht
  · contradiction

/-- Each execution is recovered from its own first commitment. The child
lookups share the same pre-verification index and use the returned parent. -/
def OneLevel.FromLogs (b : TInput) (hashes : HLog) (prior : Edges) (w : OneLevel) : Prop :=
  Committed vectorConfig (certA (nodeCert vectorConfig) 0) 17 b.proof.transcript
    (HashLog.word (HashLog.index hashes)) w.parent ∧
  ∀ j, Committed Reader.liftConfig Reader.liftAgreement 17 (liftPrefix w.parent j)
    (Reader.liftWord (indexEdges prior.reverse)) (w.children j)

theorem extractOneLevel_source {w : OneLevel} (hit : extractOneLevel b hashes prior = some w) :
    w.FromLogs b hashes prior := by
  obtain ⟨_, root, children⟩ := extractOneLevel_valid hit
  refine ⟨plainExecutions_source Decoder.reference node_checks ?_, fun j =>
    plainExecutions_source Decoder.reference Reader.lift_checks ?_⟩
  · have mem := List.mem_of_find?_eq_some (parent_hit root)
    rw [terminalCandidates_eq] at mem
    exact mem
  · have child := children j
    rw [extractChild, decodeLift_eq] at child
    exact List.mem_of_find?_eq_some child

theorem OneLevel.FromLogs.coverage {w : OneLevel} (src : w.FromLogs b hashes prior) (v : w.Valid b) :
    1844334 ≤ (Plain.nonzeroRows (HashLog.word (HashLog.index hashes)
      (firstRoot b.proof.transcript)) 24 5).card ∧
    ∀ j, 1639795 ≤ (Plain.nonzeroRows (Reader.liftWord (indexEdges prior.reverse)
      (firstRoot (liftPrefix w.parent j))) 23 5).card :=
  ⟨parent_rows v.1.1 src.1, fun j => child_rows (v.2 j).1 (src.2 j)⟩

theorem extractOneLevel_of_children (hr : extractParent b hashes = some parent)
    (hc : ∀ j, ∃ e, extractChild (indexEdges prior.reverse) parent j = some e ∧
      Lift.leaf e = leaves parent j) :
    ∃ w, extractOneLevel b hashes prior = some w ∧ w.parent = parent := by
  obtain ⟨left, hl, l⟩ := hc 0
  obtain ⟨right, ht, r⟩ := hc 1
  have nonempty : ¬ prior.isEmpty := by
    intro empty
    rw [List.isEmpty_iff.mp empty] at hl
    exact Option.some_ne_none _ hl.symm
  rw [extractOneLevel, ite_eq_right nonempty]
  refine ⟨⟨parent, ![left, right]⟩,
    Option.bind_eq_some_iff.mpr ⟨_, hr, Option.bind_eq_some_iff.mpr ⟨_, hl,
      Option.bind_eq_some_iff.mpr ⟨_, ht, ?_⟩⟩⟩, rfl⟩
  exact ite_eq_left (Bool.and_eq_true _ _ |>.mpr
    ⟨(sameRecord_iff _ _).mpr l, (sameRecord_iff _ _).mpr r⟩)

end ZkGuest.Node
