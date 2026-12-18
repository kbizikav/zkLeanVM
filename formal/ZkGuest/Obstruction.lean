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

/-- A non-terminating path must repeat a value of any finite label. -/
theorem repeated {α β : Type} [Finite β] {R : α → α → Prop} (f : α → β)
    (P : α → Prop) (start : ∃ a, P a) (move : ∀ a, P a → ∃ b, P b ∧ R a b) :
    ∃ a b, P a ∧ P b ∧ Relation.TransGen R a b ∧ f a = f b := by
  obtain ⟨a, ha⟩ := start
  have step (x : {x // P x}) : ∃ y : {y // P y}, R x.val y.val := by
    obtain ⟨b, hb, edge⟩ := move _ x.property
    exact ⟨⟨b, hb⟩, edge⟩
  choose next edge using step
  let path (n : ℕ) := (next^[n] ⟨a, ha⟩).val
  have stay (n : ℕ) : P (path n) := (next^[n] ⟨a, ha⟩).property
  have follow (n : ℕ) : R (path n) (path (n + 1)) := by
    unfold path
    rw [Function.iterate_succ_apply']
    exact edge _
  have walk (j k : ℕ) (lt : j < k) : Relation.TransGen R (path j) (path k) := by
    induction k, lt using Nat.le_induction with
    | base => exact .single (follow j)
    | succ k _ ih => exact ih.tail (follow k)
  obtain ⟨j, k, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => f (path n))
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨_, _, stay j, stay k, walk j k lt, eq⟩
  · exact ⟨_, _, stay k, stay j, walk k j gt, eq.symm⟩

/-- The public inputs are eight field elements. An infinite sequence
therefore repeats a digest. Either the records collide or the segment
between the two copies is a nonempty closed walk. -/
private theorem no_pending (h : ¬ Obstruction root) (p : Pending root i a) : False := by
  let digest (b : StepInfo BClaim) (j : Fin publicInputLen) := (programs.hashStep b).getD j.val 0
  obtain ⟨u, v, pu, pv, walk, eq⟩ :=
    repeated digest (Pending root i) ⟨a, p⟩ (fun _ => successor h)
  have len {b} (hb : Pending root i b) : (programs.hashStep b).length = publicInputLen := by
    obtain ⟨_, _, _, _, valid, _⟩ := successor h hb
    exact valid.2.1
  have same : u = v := by
    have ⟨_, _, _, _, _, r₁, read₁, _⟩ := pu
    have ⟨_, _, _, _, _, r₂, read₂, _⟩ := pv
    by_contra ne
    refine h (.stepHash r₁ r₂ read₁ read₂ ?_ ne)
    apply List.ext_getElem ((len pu).trans (len pv).symm)
    intro t hj hk
    have he := congrFun eq ⟨t, hj.trans_eq (len pu)⟩
    simpa [digest, List.getD_eq_getElem?_getD, hj, hk] using he
  rw [same] at walk
  exact h (.cycle walk)

/-- In the absence of obstructions both lift executions are reachable
and their two step claims are true. -/
theorem clear_lift {N b} (he : Node.Witness N b root) (h : ¬ Obstruction root) (i : Fin 2) :
    programs.TrueOf programs.lift (Node.claims root i) ∧
    programs.TrueOf (programs.step i) (Node.leaves root i).claim ∧
    ∃ l, Reached root l ∧
      Execution.Valid Poseidon.permute programs.lift (programs.hashLeaf (Node.leaves root i)) l ∧
      Lift.leaf l = Node.leaves root i ∧
      programs.TrueOf (programs.step i) (Lift.child l).claim ∧
      programs.TrueOf (programs.step i) (Lift.childClaim l) := by
  have r : Reached root root := .node
  have run : RunsProgram root Node.program := ⟨b.publicInput, he.valid⟩
  have lifts := correct h r (.inl rfl) (.nodeLift run) he.lift
  have pair := correct h r (.inr (.inl rfl)) (.nodePair run) he.pair
  obtain ⟨hc, ha⟩ := Node.child_claims lifts pair i
  obtain ⟨_, _, read, call⟩ := node_calls he.valid i
  obtain ⟨l, rl, v⟩ := read_child h r (.inl rfl) call hc
  obtain ⟨hash, read', _⟩ := lift_calls v
  have same : Lift.leaf l = Node.leaves root i := by
    by_contra ne
    exact h (.leafHash rl r read' read hash ne)
  have inputs := correct h rl (.inr (.inr ⟨i, rfl⟩)) (.lift ⟨_, v⟩)
    (by rw [same]; exact ha)
  exact ⟨hc, ha, l, rl, v, same, inputs _ (.head _), inputs _ (.tail _ (.head _))⟩

/-- This alternative holds for every terminal witness individually.
It assumes neither an ideal family nor access to a permutation oracle. -/
theorem tree_or_obstruction {N b} (he : Node.Witness N b root) :
    ExecutionTree N b ∨ Obstruction root := by
  by_cases h : Obstruction root
  · exact .inr h
  refine .inl ⟨root, he, fun i => ?_⟩
  obtain ⟨hc, ha, l, rl, v, same, child, verified⟩ := clear_lift he h i
  have cap := (node_calls he.valid i).1
  obtain ⟨_, _, rr, heq, _, checked⟩ := lift_calls v
  refine ⟨hc, ha, l, v, same, verified, ?_⟩
  by_contra hn
  exact no_pending (a := Lift.child l) (i := i) h
    ⟨by rw [heq, same, cap], child, hn, l, _, rl, rr, heq.symm ▸ checked, verified⟩

/-- If no execution tree exists, *every* choice of terminal witness has
a reachable obstruction. Its probability is a separate obligation. -/
def Obstructed (N : ℕ) (b : Terminal.TInput) : Prop :=
  (∃ e, Node.Witness N b e) ∧ ∀ e, Node.Witness N b e → Obstruction e

end ZkGuest.Recursion
