module

public import ZkEvm.SumRead
public import ZkEvm.Hypercube

@[expose] public section

/-! The optimized addition starts at the constant coefficient, then visits all twelve coefficients. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem sum_claim {l : List Word} (hl : 36 ≤ l.length)
    {cs : List EF} {p : Word} (arr : Arr m p (cs.map packed)) (n : cs.length = 12)
    (ptr : l.getD 12 0 = p) (first : l.getD 18 0 = p + 32#256)
    {t : EF} (claim : l.getD 6 0 = packed t)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 36 ≤ u.length → (∀ j, j < 28 → u.getD j 0 = l.getD j 0) →
      cs.headD 0 + sum cs = t → K .next u m) :
    SExecs R env ((sumBody.drop 31).take 5) l m K := by
  have init : m.load (p + 32#256) = packed (cs.getD 0 0 + sum (cs.take 0)) := by
    have head := arr.2.2 0 (by rw [List.length_map]; omega)
    rw [elemAddr, getD_map_packed (by omega)] at head
    rw [List.take_zero, show sum [] = (0 : EF) from rfl, add_zero]
    exact head
  yul_run
  yul_locals
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun u T => ∃ j : ℕ, j ≤ cs.length ∧ 36 ≤ u.length ∧
    (∀ k, k < 28 → u.getD k 0 = l.getD k 0) ∧
    u.getD 28 0 = packed (cs.getD 0 0 + sum (cs.take j)) ∧
    u.getD 29 0 = BitVec.ofNat 256 j ∧ (u.getD 30 0).toNat = cs.length ∧ T = m) ?_ ?_
  · refine ⟨0, Nat.zero_le _, ?_, fun k hk => ?_, ?_, ?_, ?_, rfl⟩
    all_goals yul_locals
    · exact hl
    · rw [first, init]
    · rw [arr.1, List.length_map]
  rintro u T ⟨j, hj, hu, same, acc, idx, count, rfl⟩
  yul_run
  · rename_i done ok
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, idx, ofNat_toNat_lt (by omega),
      count] at done
    have : j = cs.length := by omega
    subst j
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      same 6 (by decide), claim, acc, List.take_length] at ok
    refine h u hu same ?_
    rw [show cs.headD 0 = cs.getD 0 0 by cases cs <;> rfl]
    exact packed_inj ok
  rename_i more _ a ha b hb k hk
  yul_locals
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, idx, ofNat_toNat_lt (by omega), count]
    at more
  rw [idx, same 12 (by decide), arr.2.2 j (by rwa [List.length_map]),
    getD_map_packed more, acc] at ha
  subst a
  rw [idx, ← BitVec.ofNat_add] at hk
  subst k
  refine fun _ => ⟨j + 1, more, ?_, fun i hi => ?_, ?_, ?_, ?_, trivial⟩
  · simpa only [List.length_set] using hu
  · yul_locals
    exact same i hi
  · rw [sum_take_succ more, ← add_assoc, ← addW_packed]
    exact hb
  · rfl
  · exact count

end ZkEvm
