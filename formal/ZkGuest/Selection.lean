module

public import ZkGuest.ReaderEvidence
public import ZkLeanVM.Chain.Drift

@[expose] public section

/-!
# Selecting witnesses in the sample

The sample's zero-child rule closes a step immediately. To exhibit a
tree we need both reductions at the node and one matching lift per
branch, with the intended table at each reduction. No quantification
over alternative step executions is necessary.
-/

namespace ZkGuest.Fixture

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Guest ZkLeanVM.Fs ZkGuest.Recursion Base

variable {root : Execution} {i : Fin 2} {E : Edges} {N : ℕ} {b : Terminal.TInput}

theorem stepTree {a : Record} (sz : Sized a) (cap : a.cap = programs.capOf (programs.step i))
    (truth : programs.TrueOf (programs.step i) a.claim) : StepTree i a := by
  obtain ⟨e, v, rfl, empty⟩ := leaf i sz
  exact .step e v cap truth (by simp [empty]) (by simp [empty])

/-- A chosen lift supplies a reduction or two records witnessing
a mismatch. An alternative execution is never required. -/
def Branch (e : Execution) (j : Fin 2) (E : Edges) : Prop :=
  ∃ l, Execution.Valid Poseidon.permute programs.lift (liftInput e j) l ∧
    ((Lift.leaf l = Node.leaves e j ∧
      (key (programs.step j) (Node.halfCap j) 21).Checked E
        [(Lift.child l).claim, Lift.childClaim l] (Lift.leaf l).claim) ∨
     (Lift.leaf l ≠ Node.leaves e j ∧ InfoHash E leafHead (Lift.leaf l) (liftInput e j) ∧
       InfoHash E leafHead (Node.leaves e j) (liftInput e j)))

/-- The checks needed from a single node witness. If an invalid lift
has a proof, that one verifier run already suffices. -/
def Examined (e : Execution) (E : Edges) : Prop :=
  (∃ j, programs.TrueOf programs.lift (Node.claims e j) ∧
    ¬ ValidExecution Poseidon.permute programs.lift (liftInput e j) ∧
    Reader.liftLayer.Checked E programs.lift (liftInput e j)) ∨
  ((key programs.lift Node.liftCap 21).Checked E
    [Node.claims e 0, Node.claims e 1] (Node.nodeLift e) ∧
   (key programs.pair Node.pairCap 22).Checked E
    [halfClaim 0 (Node.leaves e 0).claim, halfClaim 1 (Node.leaves e 1).claim] (Node.nodePair e) ∧
   ∀ j, programs.TrueOf programs.lift (Node.claims e j) → Branch e j E)

theorem Examined.tree (examined : Examined root E) (good : Reader.liftLayer.Checks keys E)
    (he : Node.Witness N b root) : ExecutionTree N b := by
  rcases examined with ⟨j, _, invalid, checked⟩ | ⟨lift, pair, branches⟩
  · obtain ⟨_, l, _, v⟩ := Reader.liftLayer.extract_before good.1.1 good.1.2 checked
    exact (invalid ⟨l, v⟩).elim
  have hl := Reduction.Key.sound (good.2 _ (.head _)) lift he.lift
  have hp := Reduction.Key.sound (good.2 _ (.tail _ (.head _))) pair he.pair
  refine ⟨root, he, fun j => ?_⟩
  obtain ⟨hc, ha⟩ := Node.child_claims hl hp j
  obtain ⟨l, v, branch⟩ := branches j hc
  rcases branch with ⟨same, log⟩ | ⟨ne, a, a'⟩
  · obtain ⟨_, _, read, cap, _⟩ := lift_calls v
    have inputs := Reduction.Key.sound (good.2 _ (step_key j).1) log (by rw [same]; exact ha)
    exact ⟨hc, ha, l, v, same, inputs _ (.tail _ (.head _)),
      stepTree (sized_of_read read.1) (by rw [cap, same, (node_calls he.valid j).1])
        (inputs _ (.head _))⟩
  · exact (ne (InfoHash.inj good.1.1 a a').2).elim

private theorem branch_evidence (he : Node.Witness N b root)
    (valid : programs.TrueOf programs.lift (Node.claims root i) →
      ValidExecution Poseidon.permute programs.lift (liftInput root i)) :
    Evidence reductionCalls (fun E => programs.TrueOf programs.lift (Node.claims root i) →
      Branch root i E) := by
  by_cases truth : programs.TrueOf programs.lift (Node.claims root i)
  · obtain ⟨cap, _, read, call⟩ := node_calls he.valid i
    by_cases matchable : ∃ l, Execution.Valid Poseidon.permute programs.lift (liftInput root i) l ∧
        Lift.leaf l = Node.leaves root i
    · obtain ⟨l, v, same⟩ := matchable
      let k := key (programs.step i) (Node.halfCap i) 21
      have ev := reduction_evidence (k := k) (.lift ⟨_, v⟩)
        (by rw [same, cap, capOf_step]; exact (step_key i).2) rfl (.inl rfl)
      exact ev.map le_rfl fun _ hc _ => ⟨l, v, .inl ⟨same, hc⟩⟩
    · obtain ⟨l, v⟩ := valid truth
      have rl := Reached.child (.node (root := root)) (.inl rfl) call truth v
      obtain ⟨hash, read', _⟩ := lift_calls v
      have a : RecordAt root leafHead (Lift.leaf l) := ⟨l, rl, .inr ⟨rfl, read'⟩⟩
      have b' : RecordAt root leafHead (Node.leaves root i) := ⟨root, .node, .inr ⟨rfl, read⟩⟩
      refine (a.evidence.both b'.evidence).map (by decide) ?_
      rintro _ ⟨h₁, h₂⟩ _
      exact ⟨l, v, .inr ⟨fun eq => matchable ⟨l, v, eq⟩, hash ▸ h₁, h₂⟩⟩
  · exact ⟨[], by simp [Fixed], Nat.zero_le _, fun _ _ h => (truth h).elim⟩

/-- Four reductions (or two record hashes in place of a lift reduction)
fit in 396 calls. This is a certificate size, excluding the cost of
finding the selected witnesses. -/
theorem reductions (he : Node.Witness N b root)
    (valid : ∀ j, programs.TrueOf programs.lift (Node.claims root j) →
      ValidExecution Poseidon.permute programs.lift (liftInput root j)) :
    Evidence (4 * reductionCalls) (Examined root) := by
  have run : RunsProgram root Node.program := ⟨_, he.valid⟩
  have l := reduction_evidence (k := key programs.lift Node.liftCap 21)
    (.nodeLift run) rfl rfl (.inl rfl)
  have p := reduction_evidence (k := key programs.pair Node.pairCap 22)
    (.nodePair run) rfl rfl (.inr rfl)
  have b₀ := branch_evidence he (valid 0)
  have b₁ := branch_evidence he (valid 1)
  refine ((b₀.both b₁).both (l.both p)).map le_rfl ?_
  rintro _ ⟨⟨h₀, h₁⟩, hl, hp⟩
  refine .inr ⟨hl, hp, fun j => ?_⟩
  fin_cases j
  · exact h₀
  · exact h₁

/-- When some required lift is invalid, it suffices to log one proof of
that lift. No choice among the alternative steps is ever logged. -/
theorem examine (he : Node.Witness N b root) (covered : ¬ MissingLift root) :
    Evidence liftCalls (Examined root) := by
  by_cases h : ∀ j, programs.TrueOf programs.lift (Node.claims root j) →
      ValidExecution Poseidon.permute programs.lift (liftInput root j)
  · exact (reductions he h).map (by decide +kernel) fun _ e => e
  push Not at h
  obtain ⟨j, truth, invalid⟩ := h
  have possible : ∃ proof, verifier (m := Id) Poseidon.permute (Reader.row Reader.liftConfig)
      (some Reader.liftProfile) programs.lift (liftInput root j) proof = true :=
    Classical.byContradiction fun hn => covered ⟨j, truth, invalid, hn⟩
  obtain ⟨proof, ok⟩ := possible
  have support := reader_support (proof := proof) ok
  exact support.map le_rfl fun _ checked => .inl ⟨j, truth, invalid, checked⟩

end ZkGuest.Fixture
