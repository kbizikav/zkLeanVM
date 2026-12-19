module

public import ZkEvm.ExecutionState

@[expose] public section

/-! The add and multiply checks share the operand array across both calls to zero. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1100000 in
theorem execution_arith (henv : env.self.funs = funs)
    {xs ys bs : List EF} (rows : ExecutionRows m xs ys bs) (width : 20 ≤ xs.length)
    {l : List Word} (r : ExecRegs m xs l) {M : Machine} (s : ExecState m M xs (execAddr xs bs 3))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) T, ExecRegs m xs u → (∀ j, j < 326 → u.getD j 0 = l.getD j 0) →
      ExecState m T xs (execArith xs bs) → K .next u T) :
    SExecs R env ((airExec.drop 36).take 7) l M K := by
  have hl := r.len
  refine SExecs.append (a := (airExec.drop 36).take 3) (b := (airExec.drop 39).take 4) ?_
  generalize rest : (airExec.drop 39).take 4 = ss
  yul_run using henv
  refine usr_addLanes_c_spec ?_
  rw [one_one]
  yul_run using henv
  refine usr_subLanes_d_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_zero_spec ?_
  yul_run using henv
  yul_locals
  subst_vars
  rw [r.ptr, r.values, r.add, s.cache.first, s.cache.second, s.cache.third, addW_packed,
    subW_packed, mulW_packed]
  have t := s.push (addSelector xs * (operand xs 1 - (operand xs 0 + operand xs 2)))
    (by rw [execAddr_len]; decide)
  generalize wrote : emitConstraint _ _ _ = T at t ⊢
  clear wrote
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine usr_subLanes_d_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_zero_spec ?_
  yul_run using henv
  yul_locals
  subst_vars
  have x16 : T.load (T.load 640#256 + 544#256) = packed (xs.getD 16 0) :=
    rows.col t.mem width 16 (by decide)
  rw [r.ptr, r.values, x16, t.cache.first, t.cache.second, t.cache.third, mulW_packed,
    subW_packed, mulW_packed]
  have u := t.push (xs.getD 16 0 * (operand xs 1 - operand xs 0 * operand xs 2))
    (show 6 < 14 by decide)
  rw [List.append_assoc] at u
  refine h _ _ (r.kept ?_ (fun j hj => ?_)) (fun j hj => ?_) u
  · simpa only [List.length_set] using hl
  · yul_locals
  · yul_locals

end ZkEvm
