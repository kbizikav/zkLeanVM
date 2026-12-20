module

public import ZkGuest.Programs
public import ZkLeanVM.Chain.FixedLog

@[expose] public section

/-!
# Execution trees for the compiled chain

A step in the tree has a valid execution of the step program. Its children
are exactly the records read by that execution. This is stronger than a
derivation for the sample rules, which only check a salt.
-/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Guest
open ZkLeanVM.Chain ZkLeanVM.Fs ZkLeanVM.Terminal

inductive StepTree (i : Fin 2) : StepInfo BClaim → Prop
  | step (e : Execution)
      (valid : e.Valid Poseidon.permute (programs.step i) (programs.hashStep (Step.record e)))
      (cap : (Step.record e).cap = programs.capOf (programs.step i))
      (claim : programs.TrueOf (programs.step i) (Step.record e).claim)
      (checks : ∀ c ∈ Step.children e, programs.TrueOf (programs.step i) c.2)
      (children : ∀ c ∈ Step.children e, StepTree i c.1) : StepTree i (Step.record e)

def ExecutionTree (N : ℕ) (b : TInput) : Prop :=
  ∃ e, Node.Witness N b e ∧ ∀ i,
    programs.TrueOf programs.lift (Node.claims e i) ∧
    programs.TrueOf (programs.step i) (Node.leaves e i).claim ∧
    ∃ l, Execution.Valid Poseidon.permute programs.lift (programs.hashLeaf (Node.leaves e i)) l ∧
      Lift.leaf l = Node.leaves e i ∧ programs.TrueOf (programs.step i) (Lift.childClaim l) ∧
      StepTree i (Lift.child l)

theorem StepTree.derived {i a} (t : StepTree i a) :
    Derivable (programs.rule i) (programs.maxChildren i) a.statement := by
  induction t with
  | step e valid _ _ _ _ ih =>
    obtain ⟨_, _, hn, _, hr, _⟩ := step_calls i valid
    refine .step (by rw [List.length_map]; exact hn) (fun s hs => ?_) hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    exact ih c hc

theorem ExecutionTree.derived {N b} (t : ExecutionTree N b) (i : Fin 2) :
    Derivable (programs.rule i) (programs.maxChildren i) b.publicInput := by
  obtain ⟨e, he, h⟩ := t
  obtain ⟨_, _, l, v, ha, _, tree⟩ := h i
  obtain ⟨_, _, _, _, hs, _⟩ := lift_calls v
  rw [← (node_calls he.valid i).2.1, ← ha, ← hs]
  exact tree.derived

theorem Node.child_claims {e : Execution}
    (lifts : ∀ c ∈ [Node.claims e 0, Node.claims e 1], programs.TrueOf programs.lift c)
    (pair : ∀ c ∈ [halfClaim 0 (Node.leaves e 0).claim, halfClaim 1 (Node.leaves e 1).claim],
      programs.TrueOf programs.pair c) (i : Fin 2) :
    programs.TrueOf programs.lift (Node.claims e i) ∧
      programs.TrueOf (programs.step i) (Node.leaves e i).claim := by
  refine ⟨lifts _ ?_, spec.half i _ (pair _ ?_)⟩
  all_goals
    fin_cases i
    · exact .head _
    · exact .tail _ (.head _)

namespace Recursion

def key (p : Program) (cap : List F) (n : ℕ) (masked : Bool := false) : Reduction.Key :=
  ⟨p, fun i => (ClaimReduction.ivFor masked cap).getD i.val 0, n⟩

/-- After matching the two copies of a record, its capacity is the
one passed down by the caller. No new key is needed at greater depth. -/
noncomputable def keys : List Reduction.Key :=
  [key programs.lift Node.liftCap 21, key programs.pair Node.pairCap 22,
    key (programs.step 0) (Node.halfCap 0) 21, key (programs.step 1) (Node.halfCap 1) 21,
    key (programs.step 0) (Node.halfCap 0) 21 true, key (programs.step 1) (Node.halfCap 1) 21 true]

/-- The remaining correspondence with the log. The reader must supply
a checked verifier transcript at the current cut. Hashing and reduction
only ask for the sponge calls of the guest at their actual sites. -/
structure LoggedCalls (D : Protocol) (E : Edges) (root : Execution) : Prop where
  verify : ∀ {cut e p x c}, D.Visit programs E root cut e →
    (p = programs.lift ∨ ∃ i, p = programs.step i) →
    programs.Verified e (programs.capOf p) x c → programs.TrueOf p c →
    let layer := D.layer programs p
    ∃ proof, MayIn cut (verifier oraclePermutation layer.configs layer.profile p x proof) true
  record : ∀ {e a}, D.seen programs E root e → programs.Reads e a →
    Logged Poseidon.permute E 17 [136, 0, 0, 0, 0, 0, 0, 0] (infoCells stepHead a)
  leaf : ∀ {e a}, D.seen programs E root e → programs.ReadsLeaf e a →
    Logged Poseidon.permute E 17 [136, 0, 0, 0, 0, 0, 0, 0] (infoCells leafHead a)
  reduce : ∀ {e fs cap cs out}, D.seen programs E root e → ReductionSite e fs cap cs out →
    Logged Poseidon.permute E ((cs.flatMap flatClaim).length / 8 + 1)
      cap.iv (cap.block cs.length ++ cs.flatMap flatClaim) ∧
    Logged Poseidon.permute E (2 * out.1.length) (cells e.memory fs 16)
      (cells e.memory (cell e.memory (fs + 16)) (16 * out.1.length))

variable {D : Protocol} {E cut : Edges} {root e : Execution}

theorem info {a : StepInfo BClaim} {tag : List F} (ht : tag.length = 8)
    (r : ReadsInfo e a)
    (h : Logged Poseidon.permute E 17 [136, 0, 0, 0, 0, 0, 0, 0] (infoCells tag a)) :
    InfoHash E tag a (hashInfo Poseidon.permute tag a) := by
  obtain ⟨_, _, rfl⟩ := r
  exact h.info ht (by simp [infoAt, claimAt, efs]) (length_cells _ _ _) (length_cells _ _ _)

private theorem LoggedCalls.next (log : LoggedCalls D E root) (safe : ¬ D.LocalFault programs E)
    {p : Program} {x : List F} {c : BClaim} (visit : D.Visit programs E root cut e)
    (hp : p = programs.lift ∨ ∃ i, p = programs.step i)
    (call : programs.Verified e (programs.capOf p) x c) (ht : programs.TrueOf p c) :
    cut.tail.length < cut.length ∧ ∃ e', D.Visit programs E root cut.tail e' ∧
      Execution.Valid Poseidon.permute p x e' := by
  have check : (D.layer programs p).Checked cut p x :=
    ⟨reader_target_wellFormed hp, log.verify visit hp call ht⟩
  obtain ⟨hlt, e', hc, hv⟩ := Protocol.next_of_safe (fun h => safe (.inl h)) visit.suffix hp check
  exact ⟨hlt, e', visit.child hp call ht check hc hv, hv⟩

private theorem LoggedCalls.reduce_true (log : LoggedCalls D E root)
    (safe : ¬ D.LocalFault programs E) (hk : D.keys = keys) {fs cap cs out} (seen : D.seen programs E root e)
    (s : ReductionSite e fs cap cs out) (k : Reduction.Key) (mem : k ∈ keys)
    (hi : cap.iv = List.ofFn k.iv) (hn : out.1.length = k.n)
    (ht : trueOf k.table out) : ∀ c ∈ cs, trueOf k.table c := by
  have hc := s.computed
  obtain ⟨start, rounds⟩ := log.reduce seen s
  rw [hn] at hc rounds
  exact Protocol.inputs_of_safe (fun h => safe (.inr (.inl h))) (hk.symm ▸ mem)
    (hc.checked _ _ hi start rounds) ht

theorem step_key (i : Fin 2) (masked : Bool := false) :
    key (programs.step i) (Node.halfCap i) 21 masked ∈ keys ∧
    ClaimReduction.ivFor masked (Node.halfCap i) =
      List.ofFn (key (programs.step i) (Node.halfCap i) 21 masked).iv := by
  cases masked <;> fin_cases i
  · exact ⟨.tail _ (.tail _ (.head _)), rfl⟩
  · exact ⟨.tail _ (.tail _ (.tail _ (.head _))), rfl⟩
  · exact ⟨.tail _ (.tail _ (.tail _ (.tail _ (.head _)))), rfl⟩
  · exact ⟨.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), rfl⟩

private theorem LoggedCalls.step_tree (log : LoggedCalls D E root)
    (safe : ¬ D.LocalFault programs E) (hk : D.keys = keys) (i : Fin 2) {a : StepInfo BClaim} {c : BClaim}
    (visit : D.Visit programs E root cut e) (read : programs.Reads e a)
    (cap : a.cap = programs.capOf (programs.step i))
    (call : programs.Verified e a.cap (programs.hashStep a) c)
    (hc : programs.TrueOf (programs.step i) c)
    (ha : programs.TrueOf (programs.step i) a.claim) : StepTree i a := by
  generalize hn : cut.length = n
  induction n using Nat.strong_induction_on generalizing cut e a c with
  | ind n ih =>
    obtain ⟨hlt, child, seen, valid⟩ := log.next safe visit (.inr ⟨i, rfl⟩) (cap ▸ call) hc
    obtain ⟨hash, read', _, calls, _, run⟩ := step_calls i valid
    have h₁ := info (tag := stepHead) rfl read'.1 (log.record seen.seen read')
    have h₂ := info (tag := stepHead) rfl read.1 (log.record visit.seen read)
    change InfoHash E stepHead a (programs.hashStep a) at h₂
    obtain rfl : Step.record child = a :=
      Protocol.eq_of_safe (fun h => safe (.inr (.inr h))) h₁ (hash.symm ▸ h₂)
    have inputs : ∀ t ∈ Step.children child, programs.TrueOf (programs.step i) t.1.claim ∧
        programs.TrueOf (programs.step i) t.2 := by
      intro t ht
      obtain ⟨mem, hi⟩ := step_key i true
      have h := log.reduce_true safe hk seen.seen (.step run (List.ne_nil_of_mem ht)) _ mem
        (by rw [cap, capOf_step]; exact hi) rfl ha
      exact ⟨h _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
        h _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)⟩
    refine .step child valid cap ha (fun t ht => (inputs t ht).2) ?_
    intro t ht
    obtain ⟨heq, r, v⟩ := calls t ht
    exact ih _ (hlt.trans_eq hn) seen r (heq.trans cap) (heq.symm ▸ v)
      (inputs t ht).2 (inputs t ht).1 rfl

/-- A tree of actual executions, using two node keys and both domains of
each step program. The child proofs can share queries and have different depths.
The log can be a record of fixed Poseidon calls: only its local faults count. -/
theorem LoggedCalls.tree_of_safe (log : LoggedCalls D E root) (safe : ¬ D.LocalFault programs E)
    (hk : D.keys = keys) {N b} (he : Node.Witness N b root) : ExecutionTree N b := by
  have visit : D.Visit programs E root E root := .node
  have run : RunsProgram root Node.program := ⟨b.publicInput, he.valid⟩
  have lifts := log.reduce_true safe hk visit.seen (.nodeLift run) _ (.head _) rfl rfl he.lift
  have pair :=
    log.reduce_true safe hk visit.seen (.nodePair run) _ (.tail _ (.head _)) rfl rfl he.pair
  refine ⟨root, he, fun i => ?_⟩
  obtain ⟨hc, ha⟩ := Node.child_claims lifts pair i
  obtain ⟨cap, _, read, call⟩ := node_calls he.valid i
  obtain ⟨_, l, seen, v⟩ := log.next safe visit (.inl rfl) call hc
  obtain ⟨hash, read', r, heq, _, checked⟩ := lift_calls v
  have h₁ := info (tag := leafHead) rfl read'.1 (log.leaf seen.seen read')
  have h₂ := info (tag := leafHead) rfl read.1 (log.leaf visit.seen read)
  change InfoHash E leafHead (Node.leaves root i) (programs.hashLeaf (Node.leaves root i)) at h₂
  have same := Protocol.eq_of_safe (fun h => safe (.inr (.inr h))) h₁ (hash.symm ▸ h₂)
  have hcap : (Lift.leaf l).cap = programs.capOf (programs.step i) := by rw [same, cap]
  obtain ⟨mem, hi⟩ := step_key i
  have inputs := log.reduce_true safe hk seen.seen (.lift ⟨_, v⟩) _ mem
    (by rw [hcap, capOf_step]; exact hi) rfl (by rw [same]; exact ha)
  exact ⟨hc, ha, l, v, same, inputs _ (.tail _ (.head _)),
    log.step_tree safe hk i seen r (heq.trans hcap) (heq.symm ▸ checked)
      (inputs _ (.tail _ (.head _))) (inputs _ (.head _))⟩

/-- On a random permutation's log `Good` rules out every local fault. -/
theorem LoggedCalls.tree (log : LoggedCalls D E root) (good : D.Good E) (hk : D.keys = keys)
    {N b} (he : Node.Witness N b root) : ExecutionTree N b :=
  log.tree_of_safe (Protocol.no_local_fault good) hk he

theorem LoggedCalls.match_leaf (log : LoggedCalls D E root) {st : List F}
    (he : NodeEvidence programs root st) :
    ∃ tag a, InfoHash E tag a (programs.hashLeaf a) := by
  have visit : D.Visit programs E root E root := .node
  have r := (node_calls he.valid 0).2.2.1
  exact ⟨leafHead, _, info rfl r.1 (log.leaf visit.seen r)⟩

end Recursion

end ZkGuest
