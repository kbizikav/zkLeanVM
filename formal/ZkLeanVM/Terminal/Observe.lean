module

public import ZkLeanVM.Terminal.Experiment
public import ZkLeanVM.Terminal.Cost

@[expose] public section

/-!
# Retaining auxiliary observations of a terminal prover

The prover can carry its own local log along with the submission. Erasing
it preserves the joint law of the public input, hash log and acceptance.
-/

namespace ZkLeanVM.Terminal

open ZkStatement.Rpm ZkLeanVM.Fs

variable {α β : Type}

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

end ZkLeanVM.Terminal
