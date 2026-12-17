module

public import ZkEvm.SumRead

@[expose] public section

/-! The inlined Horner loop evaluates the polynomial at the sampled extension challenge. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem sum_horner (henv : env.self.funs = funs) {l : List Word} (hl : 36 ≤ l.length)
    {cs : List EF} {p : Word} (arr : Arr m p (cs.map packed)) (size : cs.length = 12)
    (ptr : l.getD 12 0 = p) (first : l.getD 18 0 = p + 32#256)
    {y : EF} (pt : l.getD 32 0 = packed y)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 36 ≤ u.length → (∀ j, j < 8 → j ≠ 6 → u.getD j 0 = l.getD j 0) →
      u.getD 6 0 = packed (evalUnivariate cs y) → K .next u m) :
    SExecs R env (sumBody.drop 38) l m K := by
  obtain ⟨top, initial, prev, step⟩ := horner_memory y arr (by omega)
  have fit := arr.2.1
  rw [List.length_map] at fit
  yul_run
  all_goals yul_locals
  all_goals subst_vars
  rotate_left
  · rename_i bad
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      first, top, size] at bad
    have e := congrArg BitVec.toNat bad
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (32#256).toNat = 32 by rfl] at e
    omega
  rw [top, initial]
  refine SExecs.loop ?_
  refine STurns.inv (fun u T => ∃ j : ℕ, j < cs.length ∧ 36 ≤ u.length ∧
    (∀ i, i < 33 → u.getD i 0 = l.getD i 0) ∧
    u.getD 33 0 = packed (evalUnivariate (cs.drop j) y) ∧
    u.getD 35 0 = l.getD 12 0 + BitVec.ofNat 256 (32 * j + 32) ∧ T = m) ?_ ?_
  · refine ⟨cs.length - 1, by omega, ?_, fun i hi => ?_, ?_, ?_, rfl⟩
    all_goals yul_locals
    exact hl
  rintro u T ⟨j, hj, hu, same, val, index, rfl⟩
  yul_run using henv
  · rename_i done w hw
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      same 18 (by decide), first, index] at done
    have e := congrArg BitVec.toNat done
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (32#256).toNat = 32 by rfl] at e
    have : j = 0 := by omega
    subst j w
    refine h _ (by simpa only [List.length_set] using hu) (fun i hi ne => ?_) ?_
    · yul_locals
      exact same i (by omega)
    · yul_locals
      exact val
  rename_i more w hw _
  yul_locals
  rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, index,
    same 18 (by decide), first] at more
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := Nat.exists_eq_succ_of_ne_zero (fun hz => more (by rw [hz]))
  rw [index, prev] at hw
  subst w
  rw [val, same 32 (by decide), pt]
  refine fun_mulAdd_spec ?_
  rw [one_one, step k (by omega)]
  intro w hw
  subst w
  yul_run
  refine fun _ => ⟨k, by omega, ?_, fun i hi => ?_, ?_, ?_, trivial⟩
  all_goals yul_locals
  · exact hu
  · exact same _ hi

end ZkEvm
