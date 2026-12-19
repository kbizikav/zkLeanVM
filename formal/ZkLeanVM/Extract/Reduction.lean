module

public import ZkLeanVM.Extract.Sound

@[expose] public section

/-!
# Extracting without running the verifier

Run the prover once, store only its forward and inverse queries and return
the public statement, proof and recovered execution together. A predicate
on the public submission can single out any event of interest.
-/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM.Fs

structure Witness where
  program : Program
  input : List F
  proof : Proof
  execution : Execution

/-- Free coins never enter the extractor's index. Cons each permutation entry
in constant time and restore chronological order once, after the prover stops. -/
def collect (q : Query) : StateT Log Comp q.Answer := fun log =>
  (fun r => (r, if permutationCallCost q == 0 then log else ⟨q, r⟩ :: log)) <$> Free.ask q

def paid (log : Log) : Log := log.filter fun item => permutationCallCost item.1 != 0

private theorem paid_edges (log : Log) :
    edgesOf (paid log) = edgesOf log ∧ (paid log).length = (edgesOf log).length := by
  induction log with
  | nil => simp [paid, edgesOf]
  | cons item rest ih =>
    rcases item with ⟨q, r⟩
    unfold paid edgesOf at *
    cases q with
    | coin =>
      rw [List.filter_cons_of_neg (by intro h; contradiction), List.flatMap_cons, edgeOf, List.nil_append]
      exact ih
    | permutation d =>
      rw [List.filter_cons_of_pos (by rfl), List.flatMap_cons, List.flatMap_cons, ih.1,
        List.length_cons, ih.2, List.length_append]
      cases d <;> simp [edgeOf, Nat.add_comm]

variable {α β : Type}

theorem collect_eq (x : Comp α) (k : α × Log → Comp β) (log : Log) :
    ((x.interp collect).run (paid log).reverse >>= k) =
      ((x.interp recordQuery).run log >>= fun v => k (v.1, (paid v.2).reverse)) := by
  induction x generalizing log with
  | pure => rfl
  | query q next ih =>
    change (Free.query q fun r => ((next r).interp collect).run
      (if permutationCallCost q == 0 then (paid log).reverse else ⟨q,r⟩ :: (paid log).reverse) >>= k) =
      Free.query q fun r => ((next r).interp recordQuery).run (log ++ [⟨q,r⟩]) >>=
        fun v => k (v.1, (paid v.2).reverse)
    apply congrArg (Free.query q)
    funext r
    rw [← ih r]
    simp only [paid, List.filter_append, List.reverse_append, List.filter_cons, List.filter_nil]
    cases q <;> rfl

theorem collected_size (x : Comp α) {l : Log} {es endLog : Edges} {a : α} {Q : ℕ}
    (cost : x.QueryCostAtMost permutationCallCost Q)
    (run : Runs ((x.interp recordQuery).run []) es (a, l) endLog) : (paid l).length ≤ Q := by
  rw [(paid_edges l).2]
  simpa [edgesOf] using edge_count x cost run

variable (backend : Decoder.Backend)

def package (p : Program) (x : List F) (b : Proof) (l : Log) : Option Witness :=
  (extract backend directRows p x l b).map fun e => ⟨p, x, b, e⟩

def produce (A : RandomPermutationAdversary) : Comp (Option Witness) := do
  let (((p, x), b), l) ← (A.interp collect).run []
  return package backend p x b l.reverse

theorem produce_eq (A : RandomPermutationAdversary) :
    produce backend A = (do
      let (((p, x), b), l) ← (A.interp recordQuery).run []
      return package backend p x b l) := by
  unfold produce
  rw [show ([] : Log) = (paid []).reverse from rfl, collect_eq]
  apply congrArg (Bind.bind _)
  funext v
  obtain ⟨⟨⟨p,x⟩,b⟩,l⟩ := v
  simp only [List.reverse_reverse, package, extract, pool, index, (paid_edges l).1]

theorem produce_cost (A : RandomPermutationAdversary) {Q : ℕ}
    (cost : A.QueryCostAtMost permutationCallCost Q) :
    (produce backend A).QueryCostAtMost permutationCallCost Q := by
  rw [produce_eq]
  exact qc_bind _ _ (n₂ := 0) (cost_record A _ _ cost) (by rintro ⟨⟨⟨_,_⟩,_⟩,_⟩; trivial)

private theorem pr_bind {γ : Type} (A : Comp α) (V : α → Comp γ) (P : γ → Prop) :
    Pr (Rpm.run (A >>= V)) P =
      Ex ((A.interp lazyPermutation).run []) (fun a =>
        Ex (((V a.1).interp lazyPermutation).run a.2)
          (fun r => open Classical in if P r.1 then 1 else 0)) := by
  change Pr (Prod.fst <$> ((A >>= V).interp lazyPermutation).run []) P = _
  rw [pr_eq_ex, ex_map, run_bind_eq, ex_bind]
  rfl

private theorem marginal (A : RandomPermutationAdversary) (P : Option Witness → Prop) :
    Pr (Rpm.run (knowledgeSoundnessExperiment (lookup directRows) zkProfile A))
      (fun o => P (package backend o.program o.publicInput o.proof o.transcript)) =
      Pr (Rpm.run (produce backend A)) P := by
  rw [produce_eq, knowledgeSoundnessExperiment, pr_bind, pr_bind]
  congr 1
  funext a
  obtain ⟨⟨⟨⟨p, x⟩, b⟩, log⟩, E⟩ := a
  dsimp only
  rw [run_bind_eq, ex_bind]
  have ret {τ : Type} (a : τ) (es : Edges) (f : τ × Edges → ℚ) :
      Ex ((Free.interp lazyPermutation (pure a : Comp τ)).run es) f = f (a, es) :=
    ex_pure' _ _
  simp only [ret]
  by_cases h : P (package backend p x b log) <;> simp only [h, ↓reduceIte, ex_const]

abbrev Condition := Program → List F → Proof → Prop

def accepted (S : Condition) (o : ExperimentOutcome) : Prop :=
  o.program.WellFormed ∧ o.accepted ∧ S o.program o.publicInput o.proof

def returned (S : Condition) : Option Witness → Prop
  | none => False
  | some w => w.program.WellFormed ∧ S w.program w.input w.proof ∧
    w.execution.Valid Poseidon.permute w.program w.input

/-- For any condition on the public submission, producing a matching witness
loses at most the knowledge error in *joint* probability. -/
theorem reduction (A : RandomPermutationAdversary) {Q : ℕ}
    (cost : A.QueryCostAtMost permutationCallCost Q) (S : Condition) :
    Pr (Rpm.run (knowledgeSoundnessExperiment (lookup directRows) zkProfile A)) (accepted S) ≤
      Pr (Rpm.run (produce backend A)) (returned S) + bound directError directCalls Q := by
  rw [← marginal]
  refine le_trans ?_ (add_le_add_right (direct backend A _ cost) _)
  rw [pr_eq_ex, pr_eq_ex, pr_eq_ex, ← ex_add]
  apply ex_mono
  intro o
  split
  · next yes =>
      obtain ⟨wf, ok, cond⟩ := yes
      by_cases bad : BreaksKnowledgeSoundness (extract backend directRows) o
      · rw [ite_eq_left bad]
        split <;> norm_num
      have someExec := of_not_not fun no => bad ⟨wf, ok, no⟩
      obtain ⟨e, eq, valid⟩ := someExec
      have yes : returned S (package backend o.program o.publicInput o.proof o.transcript) := by
        rw [package, eq]
        exact ⟨wf, cond, valid⟩
      rw [ite_eq_left yes, ite_eq_right bad]
      norm_num
  · split <;> split <;> norm_num

/-- Closed instance for the direct masked profile. The prover selects its program,
input and proof. The witness-producing computation calls no verification oracle. -/
theorem nonrecursive (A : RandomPermutationAdversary) {Q : ℕ}
    (cost : A.QueryCostAtMost permutationCallCost Q) (lo : 2^30 ≤ Q) (hi : Q ≤ 2^100) :
    (produce Decoder.reference A).QueryCostAtMost permutationCallCost Q ∧
    Pr (Rpm.run (knowledgeSoundnessExperiment (lookup directRows) zkProfile A))
      (BreaksKnowledgeSoundness (extract Decoder.reference directRows)) < (Q : ℚ) / 2^100 ∧
    ∀ S : Condition,
      Pr (Rpm.run (knowledgeSoundnessExperiment (lookup directRows) zkProfile A)) (accepted S) <
        Pr (Rpm.run (produce Decoder.reference A)) (returned S) + (Q : ℚ) / 2^100 :=
  ⟨produce_cost _ A cost, lt_of_le_of_lt (direct _ A Q cost) (error_budget lo hi), fun S =>
    lt_of_le_of_lt (reduction _ A cost S) (add_lt_add_right (error_budget lo hi) _)⟩

end ZkLeanVM.Extract
