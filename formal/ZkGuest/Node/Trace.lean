module

public import ZkGuest.Node.Extract
public import ZkLeanVM.Chain.Permutation
public import ZkLeanVM.Chain.Binding

@[expose] public section

/-!
# Binding both Lift executions to the observed part of the log

The shared marker and the verifier calls extend the log only in the proof.
The extractor sees the prefix available before either child is checked.
-/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Fs ZkLeanVM.Extract ZkLeanVM.Guest ZkGuest.Recursion

variable {prior log : Edges} {root : Execution} {j : Fin 2}

/-- Calls identified by their input-output edges, newest first. Repeats are allowed. -/
structure Observed (q : ℕ) where
  edges : Edges
  fixed : Fixed edges
  bound : edges.length ≤ q

def ChildCalls (prior : Edges) (root : Execution) (j : Fin 2) (log : Edges) : Prop :=
  Reader.CheckedLift Lift.program (liftInput root j) (liftPrefix root j) log ∧
    ∀ e, extractChild (indexEdges prior.reverse) root j = some e →
      InfoHash log leafHead (Lift.leaf e) (liftInput root j) ∧
      InfoHash log leafHead (leaves root j) (liftInput root j)

theorem ChildCalls.recover (calls : ChildCalls prior root j log)
    (ok : Reliable Reader.liftFamily log) (wf : Lift.program.WellFormed)
    (len : Lift.program.bytecode.length = 2 ^ 21)
    (pinned : Reader.Pinned prior (firstRoot (liftPrefix root j)) log) :
    ∃ e, extractChild (indexEdges prior.reverse) root j = some e ∧
      Lift.leaf e = leaves root j := by
  obtain ⟨e, found⟩ := Reader.lift_complete ok wf len pinned calls.1
  rw [← decodeLift_eq] at found
  obtain ⟨a, b⟩ := calls.2 e found
  exact ⟨e, found, (InfoHash.inj ok.1 a b).2⟩

private theorem root_width (root : Execution) (j : Fin 2) :
    (firstRoot (liftPrefix root j)).length = 8 := by
  simp only [firstRoot, liftPrefix, Array.length_toList, Array.size_extract,
    List.size_toArray, length_cells]
  decide

def marker (root : Execution) : Edge :=
  permuteEdge (firstRoot (liftPrefix root 0) ++ firstRoot (liftPrefix root 1))

def pinnedLog (root : Execution) (prior log : Edges) : Edges :=
  uniqueCalls (log ++ marker root :: prior)

theorem pin_both (root : Execution) (queries : Fixed prior) (support : Fixed log) :
    let full := pinnedLog root prior log
    Fixed full ∧ full.Nodup ∧ full.length ≤ prior.length + log.length + 1 ∧
      log ⊆ full ∧ ∀ j, Reader.Pinned prior (firstRoot (liftPrefix root j)) full := by
  simp only [pinnedLog, uniqueCalls_eq]
  refine ⟨?_, List.nodup_dedup _, (List.dedup_sublist _).length_le.trans ?_, ?_, ?_⟩
  · intro e mem
    rcases List.mem_append.mp (List.mem_dedup.mp mem) with h | h
    · exact support _ h
    rcases List.mem_cons.mp h with rfl | h
    · exact permuteState_eq _
    · exact queries _ h
  · rw [List.length_append, List.length_cons]; omega
  · exact fun _ mem => List.mem_dedup.mpr (List.mem_append_left _ mem)
  · have pair : (marker root).1.toList = firstRoot (liftPrefix root 0) ++ firstRoot (liftPrefix root 1) := by
      exact permuteEdge_input (by simp [root_width])
    obtain ⟨a, b⟩ := capX_of_append pair (root_width root 0)
    intro i
    refine ⟨log, marker root, rfl, ?_⟩
    fin_cases i
    · exact .inl a.symm
    · exact .inr b.symm

end ZkGuest.Node
