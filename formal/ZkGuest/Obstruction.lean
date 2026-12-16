module

public import ZkGuest.ExecutionTree

@[expose] public section

/-!
# What can prevent extraction for the fixed guest?

No auxiliary permutation is sampled here. Each edge starts at a call
made by a valid execution and follows a true reader claim. The child
is a possible valid execution for that input. There need not be a
unique such execution.
-/

namespace ZkGuest.Recursion

open ZkStatement ZkLeanVM ZkLeanVM.Chain

inductive Reached (root : Execution) : Execution → Prop
  | node : Reached root root
  | child {e p x c e'} : Reached root e → (p = programs.lift ∨ ∃ i, p = programs.step i) →
      programs.Verified e (programs.capOf p) x c → programs.TrueOf p c →
      Execution.Valid Poseidon.permute p x e' → Reached root e'

/-- The vertices of a cycle are complete step records. An edge is witnessed
by a valid step with the specified child and true claims on both ends. -/
def Child (root : Execution) (i : Fin 2) (a b : StepInfo BClaim) : Prop :=
  ∃ e, Reached root e ∧ Execution.Valid Poseidon.permute (programs.step i) (programs.hashStep a) e ∧
    Step.record e = a ∧ a.cap = programs.capOf (programs.step i) ∧
    programs.TrueOf (programs.step i) a.claim ∧ programs.TrueOf (programs.step i) b.claim ∧
    ∃ t ∈ Step.children e, t.1 = b ∧ programs.TrueOf (programs.step i) t.2

inductive Obstruction (root : Execution) : Prop
  | reader {e p x c} : Reached root e → (p = programs.lift ∨ ∃ i, p = programs.step i) →
      programs.Verified e (programs.capOf p) x c → programs.TrueOf p c →
      ¬ ValidExecution Poseidon.permute p x → Obstruction root
  | reduction {e p fs cap cs out} : Reached root e →
      (p = programs.lift ∨ p = programs.pair ∨ ∃ i, p = programs.step i) →
      ReductionSite e fs cap cs out → programs.TrueOf p out → (¬ ∀ c ∈ cs, programs.TrueOf p c) →
      ClaimReduction.BadChallenge e.memory fs p cs out → Obstruction root
  | stepHash {e e' a b} : Reached root e → Reached root e' →
      programs.Reads e a → programs.Reads e' b → programs.hashStep a = programs.hashStep b →
      a ≠ b → Obstruction root
  | leafHash {e e' a b} : Reached root e → Reached root e' →
      programs.ReadsLeaf e a → programs.ReadsLeaf e' b → programs.hashLeaf a = programs.hashLeaf b →
      a ≠ b → Obstruction root
  | cycle {i a} : Relation.TransGen (Child root i) a a → Obstruction root

variable {root e : Execution} {i : Fin 2} {a : StepInfo BClaim}

private theorem read_child (h : ¬ Obstruction root) {p x c} (r : Reached root e)
    (hp : p = programs.lift ∨ ∃ j, p = programs.step j)
    (call : programs.Verified e (programs.capOf p) x c) (ht : programs.TrueOf p c) :
    ∃ e', Reached root e' ∧ Execution.Valid Poseidon.permute p x e' := by
  have hv : ValidExecution Poseidon.permute p x := by
    by_contra hn
    exact h (.reader r hp call ht hn)
  obtain ⟨e', v⟩ := hv
  exact ⟨e', r.child hp call ht v, v⟩

private theorem correct (h : ¬ Obstruction root) {p fs cap cs out} (r : Reached root e)
    (hp : p = programs.lift ∨ p = programs.pair ∨ ∃ j, p = programs.step j)
    (s : ReductionSite e fs cap cs out) (ht : programs.TrueOf p out) :
    ∀ c ∈ cs, programs.TrueOf p c := by
  by_contra hw
  exact h (.reduction r hp s ht hw (s.computed.bad_of_false (p := p) ht hw))

private def Pending (root : Execution) (i : Fin 2) (a : StepInfo BClaim) : Prop :=
  a.cap = programs.capOf (programs.step i) ∧ programs.TrueOf (programs.step i) a.claim ∧
    ¬ StepTree i a ∧ ∃ e c, Reached root e ∧ programs.Reads e a ∧
      programs.Verified e a.cap (programs.hashStep a) c ∧ programs.TrueOf (programs.step i) c

/-- A true step with no finite execution tree must pass that problem on
to a child, unless one of the local checks already fails. -/
private theorem successor (h : ¬ Obstruction root) (p : Pending root i a) :
    ∃ b, Pending root i b ∧ Child root i a b := by
  obtain ⟨cap, ha, hn, parent, c, r, read, call, hc⟩ := p
  obtain ⟨child, r', v⟩ := read_child h r (.inr ⟨i, rfl⟩) (cap ▸ call) hc
  obtain ⟨hash, read', _, calls, _, run⟩ := step_calls i v
  obtain rfl : Step.record child = a := by
    by_contra ne
    exact h (.stepHash r' r read' read hash ne)
  have inputs : ∀ t ∈ Step.children child, programs.TrueOf (programs.step i) t.1.claim ∧
      programs.TrueOf (programs.step i) t.2 := by
    intro t ht
    have f := correct h r' (.inr (.inr ⟨i, rfl⟩)) (.step run (List.ne_nil_of_mem ht)) ha
    exact ⟨f _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
      f _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)⟩
  have bad : ¬ ∀ t ∈ Step.children child, StepTree i t.1 :=
    fun trees => hn (.step child v cap ha (fun t ht => (inputs t ht).2) trees)
  push Not at bad
  obtain ⟨t, ht, nt⟩ := bad
  obtain ⟨heq, rr, check⟩ := calls t ht
  obtain ⟨h₁, h₂⟩ := inputs t ht
  exact ⟨t.1, ⟨heq.trans cap, h₁, nt, child, t.2, r', rr, heq.symm ▸ check, h₂⟩,
    child, r', v, rfl, cap, ha, h₁, t, ht, rfl, h₂⟩

/-- The public inputs are eight field elements. An infinite sequence
therefore repeats a digest. Either the records collide or the segment
between the two copies is a nonempty closed walk. -/
private theorem no_pending (h : ¬ Obstruction root) (p : Pending root i a) : False := by
  let A := {b // Pending root i b}
  have step (x : A) : ∃ y : A, Child root i x.1 y.1 := by
    obtain ⟨b, hb, edge⟩ := successor h x.2
    exact ⟨⟨b, hb⟩, edge⟩
  choose next edge using step
  let path (n : ℕ) : A := next^[n] ⟨a, p⟩
  have follow (n : ℕ) : Child root i (path n).1 (path (n + 1)).1 := by
    rw [show path (n + 1) = next (path n) from Function.iterate_succ_apply' _ _ _]
    exact edge _
  let digest (n : ℕ) (j : Fin publicInputLen) := (programs.hashStep (path n).1).getD j.val 0
  have len (n : ℕ) : (programs.hashStep (path n).1).length = publicInputLen := by
    obtain ⟨_, _, v, _⟩ := follow n
    exact v.2.1
  obtain ⟨j, k, lt, eq⟩ : ∃ j k, j < k ∧ digest j = digest k := by
    obtain ⟨j, k, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite digest
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨j, k, lt, eq⟩
    · exact ⟨k, j, gt, eq.symm⟩
  have same : (path j).1 = (path k).1 := by
    obtain ⟨_, _, _, _, _, r₁, read₁, _⟩ := (path j).2
    obtain ⟨_, _, _, _, _, r₂, read₂, _⟩ := (path k).2
    by_contra ne
    refine h (.stepHash r₁ r₂ read₁ read₂ ?_ ne)
    apply List.ext_getElem ((len j).trans (len k).symm)
    intro t hj hk
    have he := congrFun eq ⟨t, hj.trans_eq (len j)⟩
    simpa [digest, List.getD_eq_getElem?_getD, hj, hk] using he
  have walk : Relation.TransGen (Child root i) (path j).1 (path k).1 := by
    clear eq same
    induction k, lt using Nat.le_induction with
    | base => exact .single (follow j)
    | succ k _ ih => exact ih.tail (follow k)
  rw [same] at walk
  exact h (.cycle walk)

/-- This alternative holds for every terminal witness individually.
It assumes neither an ideal family nor access to a permutation oracle. -/
theorem tree_or_obstruction {st : List F} (he : NodeEvidence programs root st) :
    ExecutionTree st ∨ Obstruction root := by
  by_cases h : Obstruction root
  · exact .inr h
  have r : Reached root root := .node
  have run : RunsProgram root Node.program := ⟨st, he.valid⟩
  have lifts := correct h r (.inl rfl) (.nodeLift run) he.lift
  have pair := correct h r (.inr (.inl rfl)) (.nodePair run) he.pair
  refine .inl ⟨root, he, fun i => ?_⟩
  obtain ⟨hc, ha⟩ := Node.child_claims lifts pair i
  obtain ⟨cap, _, read, call⟩ := node_calls he.valid i
  obtain ⟨l, rl, v⟩ := read_child h r (.inl rfl) call hc
  obtain ⟨hash, read', rr, heq, _, checked⟩ := lift_calls v
  have same : Lift.leaf l = Node.leaves root i := by
    by_contra ne
    exact h (.leafHash rl r read' read hash ne)
  have inputs := correct h rl (.inr (.inr ⟨i, rfl⟩)) (.lift ⟨_, v⟩)
    (by rw [same]; exact ha)
  have verified := inputs _ (.tail _ (.head _))
  refine ⟨hc, ha, l, v, same, verified, ?_⟩
  by_contra hn
  exact no_pending (a := Lift.child l) (i := i) h
    ⟨by rw [heq, same, cap], inputs _ (.head _), hn, l, _, rl, rr, heq.symm ▸ checked, verified⟩

/-- If no execution tree exists, *every* choice of terminal witness has
a reachable obstruction. Its probability is a separate obligation. -/
def Obstructed (st : List F) : Prop :=
  (∃ e, NodeEvidence programs e st) ∧ ∀ e, NodeEvidence programs e st → Obstruction e

end ZkGuest.Recursion
