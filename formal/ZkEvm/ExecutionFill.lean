module

public import ZkEvm.ExecutionOperand

@[expose] public section

/-! The loop guard bounds both scratch arrays, including the index used for the last operand. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem execution_fill (henv : env.self.funs = funs) {l : List Word} (hl : 376 ≤ l.length)
    (flags : l.getD 331 0 = airFlags m) (values : l.getD 332 0 = airOperands m)
    {xs ys bs : List EF} (rows : ExecutionRows m xs ys bs) (width : 20 ≤ xs.length)
    {M : Machine} (s : AirSt m M [])
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) T, 376 ≤ u.length → (∀ j, j < 333 → u.getD j 0 = l.getD j 0) →
      AirSt m T [] → AirCache m T xs 3 → K .next u T) :
    SExecs R env ((airExec.drop 19).take 3) l M K := by
  refine SExecs.append (a := (airExec.drop 19).take 2) (b := (airExec.drop 21).take 1) ?_
  generalize rest : (airExec.drop 21).take 1 = ss
  yul_run
  subst ss
  refine SExecs.loop ?_
  refine STurns.inv (fun u T => ∃ i : ℕ, i ≤ 3 ∧ 376 ≤ u.length ∧
    (∀ j, j < 333 → u.getD j 0 = l.getD j 0) ∧ u.getD 333 0 = BitVec.ofNat 256 i ∧
    AirSt m T [] ∧ AirCache m T xs i) ?_ ?_
  · refine ⟨0, by decide, ?_, fun j hj => ?_, ?_, s,
      fun j hj => False.elim (by omega), fun j hj => False.elim (by omega)⟩
    all_goals yul_locals
    · exact hl
    · assumption
  rintro u T ⟨i, hi, hu, same, idx, st, cache⟩
  refine SEval1.pure2 (fun _ _ => rfl) (SEval1.lit (SEval1.var ⟨fun done => ?_, fun more => ?_⟩))
  · rw [andThen_next]
    refine SExecs.nil ?_
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, idx, ofNat_toNat_lt (by omega)] at done
    change ¬ i < 3 at done
    have : i = 3 := by omega
    subst i
    exact h u T hu same st cache
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, idx, ofNat_toNat_lt (by omega)] at more
  change i < 3 at more
  refine execution_operand henv hu more idx ((same 331 (by decide)).trans flags)
    ((same 332 (by decide)).trans values) rows width st cache ?_
  intro v N hv eq t c
  rw [turnEnd_next]
  yul_run
  rename_i w hw
  rw [eq 333 (by decide), idx, ← BitVec.ofNat_add] at hw
  subst w
  refine fun _ => ⟨i + 1, more, ?_, fun j hj => ?_, ?_, t, c⟩
  all_goals yul_locals
  · exact hv
  · exact (eq j (by omega)).trans (same j hj)

end ZkEvm
