module

public import ZkEvm.ExecutionFill
public import ZkEvm.ExecutionBus
public import ZkEvm.ExecutionAddress
public import ZkEvm.ExecutionArith
public import ZkEvm.ExecutionDeref
public import ZkEvm.ExecutionJump

@[expose] public section

/-! Execution-table branch of the optimized constraints evaluator. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem air_exec (henv : env.self.funs = funs) {l : List Word} (hl : 376 ≤ l.length)
    (hf : 672 ≤ free m) {xs ys bs : List EF} (rows : ExecutionRows m xs ys bs)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) T, 376 ≤ u.length →
      (∀ j, j < 326 → j ≠ 37 → u.getD j 0 = l.getD j 0) →
      Arr T (u.getD 37 0) ((executionConstraints xs ys bs).map packed) →
      (∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → T.byte b = m.byte b) →
      (u.getD 37 0).toNat = free m + 64 → free T = free m + 736 → free T < 2 ^ 64 →
      K .next u T) : SExecs R env airExec l m K := by
  refine SExecs.append (a := airExec.take 19) (b := airExec.drop 19) ?_
  refine execution_start henv hl hf rows ?_
  intro l₀ M₀ h₀ e₀ beta ptr flags values width shift mem
  rw [andThen_next]
  refine SExecs.append (a := (airExec.drop 19).take 3) (b := airExec.drop 22) ?_
  refine execution_fill henv h₀ flags values rows width mem ?_
  intro l₁ M₁ h₁ e₁ s₁ cache
  rw [andThen_next]
  refine SExecs.append (a := (airExec.drop 22).take 11) (b := airExec.drop 33) ?_
  refine execution_bus henv h₁ ((e₁ _ (by decide)).trans beta) ((e₁ _ (by decide)).trans ptr)
    ((e₁ _ (by decide)).trans flags) ((e₁ _ (by decide)).trans values) rows width s₁ cache ?_
  intro l₂ M₂ r₂ e₂ s₂
  rw [andThen_next]
  refine SExecs.append (a := (airExec.drop 33).take 3) (b := airExec.drop 36) ?_
  refine execution_addresses henv rows width r₂ s₂ ?_
  intro l₃ M₃ r₃ e₃ s₃
  rw [andThen_next]
  refine SExecs.append (a := (airExec.drop 36).take 7) (b := airExec.drop 43) ?_
  refine execution_arith henv rows width r₃ s₃ ?_
  intro l₄ M₄ r₄ e₄ s₄
  rw [andThen_next]
  refine SExecs.append (a := (airExec.drop 43).take 5) (b := airExec.drop 48) ?_
  refine execution_deref henv rows width r₄ s₄ ?_
  intro l₅ M₅ r₅ e₅ s₅
  rw [andThen_next]
  refine SExecs.append (a := (airExec.drop 48).take 15) (b := airExec.drop 63) ?_
  refine execution_jump henv rows width shift r₅ s₅ ?_
  intro u M r eq s
  rw [andThen_next]
  yul_run using henv
  rw [r.ptr]
  refine fun_finish_spec s.mem.eval ?_
  intro done
  rw [one_one]
  yul_run
  rename_i w hw
  subst w
  have hu := r.len
  have arr := s.mem.eval.arr done
  rw [execJump_eq xs ys bs rows.betaLen] at arr
  have top := s.mem.top
  refine h _ _ (by simpa only [List.length_set] using hu) (fun j hj ne => ?_) ?_
    (fun b hb old => s.mem.frame.kept b old (by omega)) ?_ top (by rw [top]; exact s.mem.high)
  · yul_locals
    rw [eq j hj, e₅ j hj, e₄ j hj, e₃ j hj, e₂ j hj, e₁ j (by omega), e₀ j hj]
  · yul_locals
    exact arr
  · yul_locals
    exact s.mem.positions.1

end ZkEvm
