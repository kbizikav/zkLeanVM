module

public import ZkLeanVM.Terminal.Experiment
public import ZkLeanVM.Terminal.Cost

@[expose] public section

/-!
# Retaining auxiliary observations of a terminal prover

The prover can carry its own local log along with the submission. Erasing
it preserves the joint law of the public input, hash log and acceptance.
-/

namespace ZkLeanVM.Extract

open ZkStatement.Rpm ZkLeanVM.Terminal ZkLeanVM.Fs

variable {α β : Type}

def withHashes (prover : HComp α) (recover : α → HLog → β) : HComp β := do
  let (a, hashes) ← (prover.interp hrecord).run []
  return recover a hashes

theorem withHashes_cost (prover : HComp α) (recover : α → HLog → β) {q : ℕ}
    (cost : prover.QueryCostAtMost hashCost q) :
    (withHashes prover recover).QueryCostAtMost hashCost q :=
  hqc_bind _ _ (n₂ := 0) (hcost_record prover _ _ cost) (fun _ => trivial)

/-- The recorded log also charges repeated inputs, even on cache hits. -/
theorem recorded_size (p : HComp α) {n : ℕ} {E E' log hashes : HLog} {a : α}
    (cost : p.QueryCostAtMost hashCost n)
    (run : HRuns ((p.interp hrecord).run log) E (a, hashes) E') :
    logSize hashes ≤ logSize log + n := by
  induction p generalizing n E log with
  | pure a₀ =>
    change HRuns (Free.pure (a₀, log) : HComp (α × HLog)) E (a, hashes) E' at run
    obtain ⟨eq, _⟩ := (hruns_pure _ _ _ _).mp run
    cases eq
    exact Nat.le_add_right _ _
  | query q k ih =>
    change HRuns (Free.query q fun r => ((k r).interp hrecord).run (hlogAdd q r log))
      E (a, hashes) E' at run
    obtain ⟨r, E₁, _, rest⟩ := (hruns_query _ _ _ _ _).mp run
    have step : logSize (hlogAdd q r log) = logSize log + hashCost q := by
      cases q <;> simp [hlogAdd, hashCost, logSize_cons, Nat.add_comm]
    exact (ih r (cost.2 r) rest).trans_eq (by rw [step, Nat.add_assoc, Nat.add_sub_of_le cost.1])

private theorem record_map (A : HComp α) (f : α → β) (log : HLog) :
    ((A >>= fun a => pure (f a)).interp hrecord).run log =
      ((A.interp hrecord).run log >>= fun v => pure (f v.1, v.2)) := by
  induction A generalizing log with
  | pure => rfl
  | query q k ih =>
    apply congrArg (Free.query q)
    funext r
    exact ih r (hlogAdd q r log)

private theorem hash_after {γ : Type} (A : HComp α) (V : α → HComp γ) (P : γ → Prop) :
    Pr (hrun (A >>= V)) P =
      Ex ((A.interp lazyOracle).run []) (fun a =>
        Ex (((V a.1).interp lazyOracle).run a.2)
          (fun r => open Classical in if P r.1 then 1 else 0)) := by
  change Pr (Prod.fst <$> ((A >>= V).interp lazyOracle).run []) P = _
  rw [pr_eq_ex, ex_map, hrun_bind_eq, ex_bind]
  rfl

private theorem return_hash (a : α) (es : HLog) (f : α × HLog → ℚ) :
    Ex ((Free.interp lazyOracle (pure a : HComp α)).run es) f = f (a, es) :=
  ex_pure' _ _

theorem public_experiment (A : HComp α) (f : α → β) (V : β → HComp Bool)
    (P : β × HLog × Bool → Prop) :
    Pr (hrun (kexperiment A (fun a => V (f a)))) (fun o => P (f o.1, o.2)) =
      Pr (hrun (kexperiment (A >>= fun a => pure (f a)) V)) P := by
  rw [kexperiment, kexperiment, record_map, bind_assoc]
  simp only [pure_bind]
  rw [hash_after, hash_after]
  congr 1
  funext a
  rw [hrun_bind_eq, hrun_bind_eq, ex_bind, ex_bind]
  simp only [return_hash]

/-- Assessing acceptance can be left out of the algorithm. -/
theorem withHashes_marginal (A : HComp α) (V : α → HComp Bool)
    (recover : α → HLog → β) (P : β → Prop) :
    Pr (hrun (kexperiment A V)) (fun o => P (recover o.1 o.2.1)) =
      Pr (hrun (withHashes A recover)) P := by
  rw [kexperiment, withHashes, hash_after, hash_after]
  congr 1
  funext a
  obtain ⟨⟨x, log⟩, E⟩ := a
  dsimp only
  rw [hrun_bind_eq, ex_bind]
  simp only [return_hash]
  by_cases h : P (recover x log) <;> simp only [h, ↓reduceIte, ex_const]

end ZkLeanVM.Extract
