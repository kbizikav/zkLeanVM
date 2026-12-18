module

public import ZkEvm.ExecutionState
public import ZkEvm.LeafLoop

@[expose] public section

/-! The two next-row pointers are reused after each store to the evaluator. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1100000 in
theorem execution_jump (henv : env.self.funs = funs)
    {xs ys bs : List EF} (rows : ExecutionRows m xs ys bs) (width : 20 ≤ xs.length)
    (shift : 2 ≤ ys.length)
    {l : List Word} (r : ExecRegs m xs l) {M : Machine} (s : ExecState m M xs (execDeref xs bs))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) T, ExecRegs m xs u → (∀ j, j < 326 → u.getD j 0 = l.getD j 0) →
      ExecState m T xs (execJump xs ys bs) → K .next u T) :
    SExecs R env ((airExec.drop 48).take 15) l M K := by
  have hl := r.len
  have nextSlot {N : Machine} {out : List EF} (t : ExecState m N xs out) :
      N.load 608#256 = m.load 608#256 :=
    t.mem.slot (by decide) (by have := t.mem.low; change 608 + 32 ≤ free m; omega)
  refine SExecs.append (a := (airExec.drop 48).take 4) (b := (airExec.drop 52).take 11) ?_
  generalize rest : (airExec.drop 52).take 11 = ss
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine usr_subLanes_47641_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_zero_spec ?_
  yul_run using henv
  yul_locals
  subst_vars
  have x17 : M.load (M.load 640#256 + 576#256) = packed (xs.getD 17 0) :=
    rows.col s.mem width 17 (by decide)
  rw [r.ptr, r.values, x17, s.cache.first, mulW_packed, ← jumping, ← packed_one, subW_packed,
    mulW_packed]
  have a := s.push (jumping xs * (operand xs 0 - 1))
    (show 9 < 14 by decide)
  generalize wrote : emitConstraint _ _ _ = A at a ⊢
  clear wrote
  refine SExecs.append (a := (airExec.drop 52).take 3) (b := (airExec.drop 55).take 8) ?_
  generalize rest : (airExec.drop 55).take 8 = ss
  yul_run using henv
  refine usr_subLanes_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_zero_spec ?_
  yul_run using henv
  yul_locals
  subst_vars
  have y0 : A.load (A.load 608#256 + 32#256) = packed (ys.getD 0 0) :=
    rows.shift a.mem shift 0 (by decide)
  rw [r.ptr, r.values, y0, a.cache.second, subW_packed, mulW_packed]
  have b := a.push (jumping xs * (ys.getD 0 0 - operand xs 1))
    (show 10 < 14 by decide)
  generalize wrote : emitConstraint _ _ _ = B at b ⊢
  clear wrote
  refine SExecs.append (a := (airExec.drop 55).take 3) (b := (airExec.drop 58).take 5) ?_
  generalize rest : (airExec.drop 58).take 5 = ss
  yul_run using henv
  refine usr_subLanes_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_zero_spec ?_
  yul_run using henv
  yul_locals
  subst_vars
  have y1 : B.load (B.load 608#256 + 64#256) = packed (ys.getD 1 0) :=
    rows.shift b.mem shift 1 (by decide)
  rw [r.ptr, r.values, y1, b.cache.third, subW_packed, mulW_packed]
  have c := b.push (jumping xs * (ys.getD 1 0 - operand xs 2))
    (show 11 < 14 by decide)
  generalize wrote : emitConstraint _ _ _ = C at c ⊢
  clear wrote
  refine SExecs.append (a := (airExec.drop 58).take 3) (b := (airExec.drop 61).take 2) ?_
  generalize rest : (airExec.drop 61).take 2 = ss
  yul_run using henv
  refine usr_subLanes_47609_spec ?_
  rw [one_one]
  yul_run using henv
  refine usr_addLanes_47638_spec ?_
  rw [one_one]
  yul_run using henv
  refine usr_subLanes_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_zero_spec ?_
  yul_run using henv
  yul_locals
  subst_vars
  have x0 : C.load (C.load 640#256 + 32#256) = packed (xs.getD 0 0) :=
    rows.col c.mem width 0 (by decide)
  have pc := (nextSlot a).trans (nextSlot c).symm
  have nowPc : C.load (C.load 608#256 + 32#256) = packed (ys.getD 0 0) :=
    rows.shift c.mem shift 0 (by decide)
  rw [r.ptr, ← packed_one, x0, pc, nowPc, addW_packed, subW_packed, subW_packed, mulW_packed]
  have d := c.push ((1 - jumping xs) * (ys.getD 0 0 - (xs.getD 0 0 + 1)))
    (show 12 < 14 by decide)
  generalize wrote : emitConstraint _ _ _ = D at d ⊢
  clear wrote
  yul_run using henv
  refine usr_subLanes_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_zero_spec ?_
  yul_run using henv
  yul_locals
  subst_vars
  have x1 : D.load (D.load 640#256 + 64#256) = packed (xs.getD 1 0) :=
    rows.col d.mem width 1 (by decide)
  have fp := (nextSlot b).trans (nextSlot d).symm
  have nowFp : D.load (D.load 608#256 + 64#256) = packed (ys.getD 1 0) :=
    rows.shift d.mem shift 1 (by decide)
  rw [r.ptr, x1, fp, nowFp, subW_packed, mulW_packed]
  have e := d.push ((1 - jumping xs) * (ys.getD 1 0 - xs.getD 1 0))
    (show 13 < 14 by decide)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  refine h _ _ (r.kept ?_ (fun j hj => ?_)) (fun j hj => ?_) e
  · simpa only [List.length_set] using hl
  · yul_locals
  · yul_locals

end ZkEvm
