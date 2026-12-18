module

public import ZkEvm.CubeBlock

@[expose] public section

/-! If the sticky flag was set, the fallback checks every scalar and cannot return successfully. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem cube_check (henv : env.self.funs = funs) {l : List Word} (hl : 56 ≤ l.length)
    {vs : List Word} (arr : Arr m (l.getD 0 0) vs)
    (size : (l.getD 3 0).toNat = vs.length) (flag : l.getD 37 0 = 0 ↔ CubeRange vs vs.length)
    {K : Flow → List Word → Machine → Prop}
    (h : CubeRange vs vs.length → K .next l m) :
    SExecs R env ((fun_evaluateBaseHypercube.body.drop 32).take 1) l m K := by
  have fit := arr.2.1
  yul_run
  · rename_i bad _ zero
    subst zero
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at bad
    refine SExecs.loop ?_
    refine STurns.inv (fun u T => ∃ i : ℕ, i ≤ vs.length ∧ 56 ≤ u.length ∧
      (∀ j, j < 50 → u.getD j 0 = l.getD j 0) ∧ u.getD 50 0 = BitVec.ofNat 256 i ∧
      CubeRange vs i ∧ T = m) ?_ ?_
    · refine ⟨0, Nat.zero_le _, ?_, fun j hj => ?_, ?_, fun _ h => False.elim (by omega), rfl⟩
      all_goals yul_locals
      exact hl
    rintro u T ⟨i, hi, hu, same, idx, valid, rfl⟩
    yul_run using henv
    · rename_i done
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, idx, ofNat_toNat_lt (by omega),
        same 3 (by decide), size] at done
      have : i = vs.length := by omega
      subst i
      exact (bad (flag.mpr valid)).elim
    rename_i more
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, idx, ofNat_toNat_lt (by omega),
      same 3 (by decide), size] at more
    refine index_dyn_spec fun _ => ?_
    rw [one_one]
    intro _ x hx
    rw [idx, same 0 (by decide), arr.2.2 i more] at hx
    subst x
    yul_run
    rename_i good w hw
    yul_locals
    rw [idx, ← BitVec.ofNat_add] at hw
    subst w
    refine fun _ => ⟨i + 1, more, ?_, fun j hj => ?_, ?_, fun j hj => ?_, trivial⟩
    · simpa only [List.length_set] using hu
    · yul_locals
      exact same j hj
    · rfl
    by_cases e : j = i
    · subst j
      exact (flag_zero _).mp good
    · exact valid j (by omega)
  · rename_i done
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not]
      at done
    exact h (flag.mp done)

end ZkEvm
