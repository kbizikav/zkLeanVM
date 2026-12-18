module

public import ZkEvm.Parts

@[expose] public section

/-! The optimized verification of a contiguous group of interleaved selectors. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- A word whose low four bits are zero. -/
theorem and15 {x : Word} (h : x &&& 15#256 = 0) : x.toNat % 16 = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (15#256 : Word).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at this
  exact this

/-- `interleavedSelectors`: it gives a nonzero word only for sixteen selectors
`f, f + 8, f + 1, f + 9, …, f + 7, f + 15` with `f` a multiple of sixteen. -/
theorem fun_interleavedSelectors_spec {p : Word} {ws : List Word}
    {Q : List Word → Machine → Prop} (hA : Arr m p ws)
    (h : ∀ b, (b ≠ 0 → ws.length = 16 ∧ (ws.getD 0 0).toNat % 16 = 0 ∧ ∀ i, i < 8 →
      (ws.getD (2 * i) 0).toNat = (ws.getD 0 0).toNat + i ∧
      (ws.getD (2 * i + 1) 0).toNat = (ws.getD 0 0).toNat + 8 + i) → Q [b] m) :
    SCall R env fun_interleavedSelectors [p] m Q := by
  obtain ⟨hl, hlf, he⟩ := hA
  have h0 : Q [0#256] m := h 0 fun hn => absurd rfl hn
  refine SCall.intro ?_
  simp only [fun_interleavedSelectors, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals try solve | subst_vars; exact h0
  rename_i x j hj _ hlen _ hx hand
  subst hj hx
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not]
    at hlen hand
  have h16 : ws.length = 16 := by rw [← hl, hlen]; rfl
  have e0 : m.load (p + 32#256) = ws.getD 0 0 := by
    have := he 0 (by omega)
    rw [elemAddr] at this
    exact this
  rw [e0] at hand ⊢
  have hm := and15 hand
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (i : ℕ) (u v w y z : Word),
    l = [p, 0, ws.getD 0 0, BitVec.ofNat 256 i, u, v, w, y, z] ∧ i ≤ 8 ∧
    (∀ j, j < i → (ws.getD (2 * j) 0).toNat = (ws.getD 0 0).toNat + j ∧
      (ws.getD (2 * j + 1) 0).toNat = (ws.getD 0 0).toNat + 8 + j) ∧ m' = m) ?_ ?_
  · exact ⟨0, _, _, _, _, _, rfl, by omega, fun j hj => by omega, rfl⟩
  rintro l m1 ⟨i, u, v, w, y, z, rfl, hi, hv, rfl⟩
  yul_run
  all_goals yul_vars
  · rename_i w hw hex
    subst hw
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 from rfl] at hex
    have hie : i = 8 := by omega
    subst hie
    exact h _ fun _ => ⟨h16, hm, hv⟩
  all_goals subst_vars
  any_goals (with_reducible exact h0)
  · rename_i hlt _ _ even odd
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 from rfl] at hlt
    have shift : (BitVec.ofNat 256 i <<< 6 : Word) = BitVec.ofNat 256 (2 * i) <<< 5 := by
      apply BitVec.eq_of_toNat_eq
      rw [shl5, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [bool_ne_zero, decide_eq_true_iff, shift, he _ (by omega)] at even
    rw [eq_comm, bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
      not_not, shl1, ← BitVec.ofNat_add, he _ (by omega)] at odd
    rw [← BitVec.ofNat_add]
    refine fun _ => ⟨i + 1, _, _, _, _, _, rfl, by omega, fun j hj => ?_, trivial⟩
    by_cases e : j = i
    · subst e
      have := (ws.getD 0 0).isLt
      rw [even, odd, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
        show (8#256 : Word).toNat = 8 by rfl, ofNat_toNat_lt (by omega)]
      omega
    exact hv j (by omega)
  · rename_i bad
    exact absurd bad (by decide)

end ZkEvm
