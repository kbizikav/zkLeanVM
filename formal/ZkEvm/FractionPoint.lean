module

public import ZkEvm.FractionRows
public import ZkLeanVM.Layout

@[expose] public section

/-! The index at the memory or bytecode row by repeated doubling. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def lowPart := yesAt fun_fractions.body 8

theorem const_cast (n : ℕ) : const n = (n : EF) := by
  rw [const, natToF_eq, ← ofBaseHom_apply, map_natCast]

private theorem index_snoc (xs : List EF) (x : EF) :
    mleOfIndex (xs ++ [x]) = mleOfIndex xs + mleOfIndex xs + x := by
  induction xs with
  | nil =>
    rw [List.nil_append, mleOfIndex_cons, show mleOfIndex [] = 0 by rfl,
      show EF.ofBase (natToF (2 ^ [].length)) = 1 from rfl]
    ring
  | cons y ys ih =>
    rw [List.cons_append, mleOfIndex_cons, mleOfIndex_cons, ih, List.length_append,
      List.length_singleton, pow_succ, natToF_eq, natToF_eq, ← ofBaseHom_apply,
      ← ofBaseHom_apply, Nat.cast_mul, map_mul, map_natCast, map_natCast]
    ring

set_option maxRecDepth 8000 in
theorem integerMle (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {pt : List EF} (point : Arr m (l.getD 2 0) (pt.map packed))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, 71 ≤ l'.length → (∀ i, i < 17 → l'.getD i 0 = l.getD i 0) →
      l'.getD 17 0 = packed (mleOfIndex pt) → K .next l' m) :
    SExecs R env (lowPart.take 5) l m K := by
  yul_run using henv
  yul_locals
  subst_vars
  have size := point.1
  have fit := point.2.1
  rw [List.length_map] at size fit
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ j : ℕ, j ≤ pt.length ∧ 71 ≤ u.length ∧
    (∀ i, i < 17 → u.getD i 0 = l.getD i 0) ∧
    u.getD 17 0 = packed (mleOfIndex (pt.take j)) ∧ u.getD 18 0 = m.load (l.getD 2 0) ∧
    u.getD 22 0 = BitVec.ofNat 256 j ∧ M = m) ?_ ?_
  · refine ⟨0, Nat.zero_le _, ?_, fun i hi => ?_, ?_, ?_, ?_, rfl⟩
    all_goals yul_locals
    · exact hl
    · rw [List.take_zero, show mleOfIndex [] = 0 by rfl, packed_zero]
  rintro u M ⟨j, hj, hu, same, acc, len, idx, rfl⟩
  yul_run using henv
  · rename_i stop
    rw [idx, len, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      ofNat_toNat_lt (by omega), size] at stop
    have e : j = pt.length := by omega
    rw [e, List.take_length] at acc
    exact h _ hu same acc
  · refine fun_add_b_spec ?_
    rw [one_one]
    yul_run using henv
    refine fun_add_b_spec ?_
    rw [one_one]
    yul_run using henv
    yul_locals
    rename_i step x hx y z _ hy hz
    rw [idx, len, bool_ne_zero, decide_eq_true_iff, BitVec.lt_def,
      ofNat_toNat_lt (by omega), size] at step
    subst x y z
    rw [idx, ← BitVec.ofNat_add, same 2 (by decide), acc, addW_packed,
      point.2.2 j (by rw [List.length_map]; exact step), getD_map_packed step, addW_packed]
    refine fun _ => ⟨j + 1, step, hu, fun i hi => ?_, ?_, len, rfl, trivial⟩
    · simp (disch := omega) only [getD_set_ne]
      exact same i hi
    · rw [List.take_succ_eq_append_getElem step, index_snoc, List.getD_eq_getElem _ _ step]

def Encodable (height : Word) (n : ℕ) : Prop :=
  ∀ i, i < n → BitVec.ofNat 256 i <<< height.toNat < 2130706433#256

theorem fun_firstUnencodable_spec {height : Word} {Q : List Word → Machine → Prop}
    (h : ∀ n : ℕ, n ≤ 8 → Encodable height n → Q [BitVec.ofNat 256 n] m) :
    SCall R env fun_firstUnencodable [height] m Q := by
  refine SCall.intro ?_
  simp only [fun_firstUnencodable, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  · rename_i small
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def,
      show (29#256 : Word).toNat = 29 from rfl] at small
    refine h 8 le_rfl fun i hi => ?_
    have bound : 2 ^ height.toNat ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by omega)
    have prod : i * 2 ^ height.toNat ≤ 7 * 2 ^ 28 := Nat.mul_le_mul (by omega) bound
    rw [BitVec.lt_def, BitVec.toNat_shiftLeft, ofNat_toNat_lt (by omega), Nat.shiftLeft_eq,
      show (2130706433#256 : Word).toNat = 2130706433 by rfl]
    omega
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ (i : ℕ) (w : Word), u = [height, BitVec.ofNat 256 i, w] ∧
    i ≤ 8 ∧ Encodable height i ∧ M = m) ?_ ?_
  · refine ⟨1, _, rfl, by decide, fun j hj => ?_, rfl⟩
    have eq : j = 0 := by omega
    rw [eq, BitVec.zero_shiftLeft]
    decide
  rintro u M ⟨i, w, rfl, hi, ok, rfl⟩
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  all_goals try exact h i hi ok
  · rename_i ltS fits
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 by rfl] at ltS
    rw [bool_eq_zero, decide_eq_false_iff_not] at fits
    rw [← BitVec.ofNat_add]
    refine fun _ => ⟨i + 1, _, rfl, ltS, fun j hj => ?_, trivial⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | earlier
    · exact of_decide_eq_true (bool_ne_zero.mp fits)
    · exact ok j earlier
  · rename_i stop next
    rw [stop] at next
    exact absurd next (by decide)

set_option maxRecDepth 8000 in
theorem fractions_checks (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, 71 ≤ l'.length → (∀ i, i < 24 → l'.getD i 0 = l.getD i 0) →
      Encodable (l.getD 1 0) 8 → 16 ≤ (m.load (l.getD 16 0)).toNat →
      21 ≤ (m.load (l.getD 3 0)).toNat → K .next l' m) :
    SExecs R env ((lowPart.drop 5).take 6) l m K := by
  yul_run using henv
  refine fun_firstUnencodable_spec fun n le ok => ?_
  rw [one_one]
  intro tmp eq
  subst tmp
  yul_run using henv
  all_goals yul_locals
  all_goals refine fun_inBounds_spec fun pass => ?_
  all_goals yul_run using henv
  all_goals yul_locals
  all_goals try contradiction
  subst_vars
  rename_i stop _ beta
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
    show (8#256 : Word).toNat = 8 by rfl] at stop
  have eq : n = 8 := by omega
  subst n
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def,
    show (15#256 : Word).toNat = 15 by rfl] at beta
  refine fun_inBounds_spec fun length => ?_
  yul_run
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def,
    show (20#256 : Word).toNat = 20 by rfl] at length
  refine h _ (by simpa only [List.length_set] using hl) (fun i hi => ?_) ok beta length
  simp (disch := omega) only [getD_set_ne]

end ZkEvm
