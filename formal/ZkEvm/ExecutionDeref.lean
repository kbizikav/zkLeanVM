module

public import ZkEvm.ExecutionState

@[expose] public section

/-! The compiler inlines multiplication by one half at both dereference assertions. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


private theorem deref_word (xs : List EF) :
    scalarW 1065353217 (packed (derefProduct xs)) = packed (derefSelector xs) :=
  scalarW_packed 1065353217 _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1100000 in
theorem execution_deref (henv : env.self.funs = funs)
    {xs ys bs : List EF} (rows : ExecutionRows m xs ys bs) (width : 20 ≤ xs.length)
    {l : List Word} (r : ExecRegs m xs l) {M : Machine} (s : ExecState m M xs (execArith xs bs))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) T, ExecRegs m xs u → (∀ j, j < 326 → u.getD j 0 = l.getD j 0) →
      ExecState m T xs (execDeref xs bs) → K .next u T) :
    SExecs R env ((airExec.drop 43).take 5) l M K := by
  have hl := r.len
  refine SExecs.append (a := (airExec.drop 43).take 2) (b := (airExec.drop 45).take 3) ?_
  generalize rest : (airExec.drop 45).take 3 = ss
  yul_run
  subst_vars
  refine SExecs.append (a := (airExec.drop 45).take 1) (b := (airExec.drop 46).take 2) ?_
  refine derefAddress_spec henv (rows.val s.mem) ?_
  rw [andThen_next]
  yul_locals
  have x3 : M.load (M.load 640#256 + 128#256) = packed (xs.getD 3 0) :=
    rows.col s.mem width 3 (by decide)
  have x5 : M.load (M.load 640#256 + 192#256) = packed (xs.getD 5 0) :=
    rows.col s.mem width 5 (by decide)
  have x9 : M.load (M.load 640#256 + 320#256) = packed (xs.getD 9 0) :=
    rows.col s.mem width 9 (by decide)
  rw [r.ptr, r.deref, deref_word, x3, x5, x9, addW_packed, subW_packed, mulW_packed]
  have t := s.push (derefSelector xs * (xs.getD 3 0 - (xs.getD 5 0 + xs.getD 9 0)))
    (show 7 < 14 by decide)
  generalize wrote : emitConstraint _ _ _ = T at t ⊢
  clear wrote
  refine SExecs.append (a := (airExec.drop 46).take 1) (b := (airExec.drop 47).take 1) ?_
  generalize rest : (airExec.drop 47).take 1 = ss
  yul_run
  subst_vars
  refine derefValue_spec henv (rows.val t.mem) ?_
  yul_locals
  have x6 : T.load (T.load 640#256 + 224#256) = packed (xs.getD 6 0) :=
    rows.col t.mem width 6 (by decide)
  rw [r.ptr, r.values, r.deref, deref_word, x6, t.cache.third, subW_packed, mulW_packed]
  have u := t.push (derefSelector xs * (xs.getD 6 0 - operand xs 2)) (show 8 < 14 by decide)
  rw [List.append_assoc] at u
  refine h _ _ (r.kept ?_ (fun j hj => ?_)) (fun j hj => ?_) u
  · simpa only [List.length_set] using hl
  · yul_locals
  · yul_locals

end ZkEvm
