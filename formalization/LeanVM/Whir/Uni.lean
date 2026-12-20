module

public import LeanVM.Poly
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

/-!
# A multilinear polynomial at the powers of a point

The opening's code is Reed–Solomon in disguise: a table of `2^m` values is sent to its
multilinear extension at `(x, x^2, x^4, …)` (`expandFromUnivariate`), which is a polynomial in
`x` of degree below `2^m` (`uni`, `eval_uni`, `natDegree_uni_le`). Every such polynomial is one
table's (`unInv`, `uni_unInv`, `unInv_uni`), so two tables agree at fewer than `2^m` points
(`card_agree_le`).

The polynomial sent at the end of the opening is given by coefficients. `evalsOf` is its table:
the verifier's two readings of the coefficients are the table's extension
(`evalML_evalsOf`, `evalML_evalsOf_expand`).
-/

namespace LeanVM.Whir

open LeanVMStatement LeanVMStatement.Verifier Polynomial

theorem length_expand : ∀ (n : ℕ) (x : EF), (expandFromUnivariate x n).length = n
  | 0, _ => rfl
  | n + 1, x => by rw [expandFromUnivariate, List.length_cons, length_expand n]

/-- The powers end with `x^(2^n)`. -/
theorem expand_succ : ∀ (n : ℕ) (x : EF),
    expandFromUnivariate x (n + 1) = expandFromUnivariate x n ++ [x ^ 2 ^ n]
  | 0, x => by simp [expandFromUnivariate]
  | n + 1, x => by
    rw [expandFromUnivariate, expand_succ n (x * x), expandFromUnivariate, List.cons_append,
      ← pow_two, ← pow_mul, ← pow_succ']

/-! ## The polynomial of a table -/

/-- **The polynomial of a table**: its value at `x` is the table's extension at
`(x, x^2, x^4, …)`. -/
noncomputable def uni : ℕ → List EF → EF[X]
  | 0, T => C (T.headD 0)
  | m + 1, T =>
    expand EF 2 (uni m (T.take (T.length / 2)))
      + X * expand EF 2 (uni m (T.drop (T.length / 2)) - uni m (T.take (T.length / 2)))

theorem eval_uni : ∀ (m : ℕ) (T : List EF) (x : EF), T.length = 2 ^ m →
    (uni m T).eval x = evalMultilinearByEvals T (expandFromUnivariate x m)
  | 0, T, x, _ => by simp [uni, expandFromUnivariate, evalML_nil]
  | m + 1, T, x, h => by
    have h2 : T.length = 2 * 2 ^ m := by rw [h, pow_succ, mul_comm]
    have hlo : (T.take (T.length / 2)).length = 2 ^ m := by rw [List.length_take]; omega
    have hhi : (T.drop (T.length / 2)).length = 2 ^ m := by rw [List.length_drop]; omega
    rw [uni, eval_add, eval_mul, eval_X, expand_eval, expand_eval, eval_sub, pow_two,
      eval_uni m _ _ hlo, eval_uni m _ _ hhi, expandFromUnivariate]
    conv_rhs => rw [← List.take_append_drop (T.length / 2) T]
    rw [evalML_append _ _ _ _ (by rw [length_expand]; exact hlo) (by rw [length_expand]; exact hhi)]
    ring

theorem natDegree_uni_le : ∀ (m : ℕ) (T : List EF), (uni m T).natDegree ≤ 2 ^ m - 1
  | 0, T => by simp [uni]
  | m + 1, T => by
    have h1 := natDegree_uni_le m (T.take (T.length / 2))
    have h2 := natDegree_uni_le m (T.drop (T.length / 2))
    have hpos := Nat.two_pow_pos m
    rw [uni]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_expand, pow_succ]
      omega
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X, natDegree_expand, pow_succ]
      have := (natDegree_sub_le _ _).trans (max_le h2 h1)
      omega

/-- The even part of a polynomial split into its even and odd parts. -/
theorem contract_split (A D : EF[X]) : contract 2 (expand EF 2 A + X * expand EF 2 D) = A := by
  ext n
  rw [coeff_contract (by norm_num), coeff_add, coeff_expand_mul (by norm_num)]
  cases n with
  | zero => simp
  | succ n =>
    rw [show (n + 1) * 2 = 2 * n + 1 + 1 by ring, coeff_X_mul, coeff_expand (by norm_num),
      ite_eq_right (by omega), add_zero]

/-- The odd part of a polynomial split into its even and odd parts. -/
theorem contract_divX_split (A D : EF[X]) :
    contract 2 (divX (expand EF 2 A + X * expand EF 2 D)) = D := by
  ext n
  rw [coeff_contract (by norm_num), coeff_divX, coeff_add, coeff_X_mul,
    coeff_expand_mul (by norm_num), coeff_expand (by norm_num), ite_eq_right (by omega), zero_add]

/-- A polynomial is its even and odd parts. -/
theorem split_contract (p : EF[X]) :
    expand EF 2 (contract 2 p) + X * expand EF 2 (contract 2 (divX p)) = p := by
  ext n
  rw [coeff_add]
  rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
  · rw [mul_comm 2 i, coeff_expand_mul (by norm_num), coeff_contract (by norm_num)]
    cases i with
    | zero => simp
    | succ i =>
      rw [show (i + 1) * 2 = 2 * i + 1 + 1 by ring, coeff_X_mul, coeff_expand (by norm_num),
        ite_eq_right (by omega), add_zero]
  · rw [coeff_X_mul, mul_comm 2 i, coeff_expand_mul (by norm_num), coeff_contract (by norm_num),
      coeff_divX, coeff_expand (by norm_num), ite_eq_right (by omega), zero_add]

/-- **The table of a polynomial** of degree below `2^m`. -/
noncomputable def unInv : ℕ → EF[X] → List EF
  | 0, p => [p.coeff 0]
  | m + 1, p => unInv m (contract 2 p) ++ unInv m (contract 2 p + contract 2 (divX p))

theorem length_unInv : ∀ (m : ℕ) (p : EF[X]), (unInv m p).length = 2 ^ m
  | 0, _ => rfl
  | m + 1, p => by
    rw [unInv, List.length_append, length_unInv m, length_unInv m, pow_succ]
    omega

theorem natDegree_contract_le {p : EF[X]} {d : ℕ} (h : p.natDegree ≤ 2 * d + 1) :
    (contract 2 p).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [coeff_contract (by norm_num)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem natDegree_contract_divX_le {p : EF[X]} {d : ℕ} (h : p.natDegree ≤ 2 * d + 1) :
    (contract 2 (divX p)).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [coeff_contract (by norm_num), coeff_divX]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Every polynomial of degree below `2^m` is its table's. -/
theorem uni_unInv : ∀ (m : ℕ) (p : EF[X]), p.natDegree ≤ 2 ^ m - 1 → uni m (unInv m p) = p
  | 0, p, h => by
    rw [unInv, uni, List.headD_cons]
    exact (eq_C_of_natDegree_le_zero (by simpa using h)).symm
  | m + 1, p, h => by
    have hpos := Nat.two_pow_pos m
    have hd : p.natDegree ≤ 2 * (2 ^ m - 1) + 1 := by rw [pow_succ] at h; omega
    have hl := length_unInv m (contract 2 p)
    have hl' := length_unInv m (contract 2 p + contract 2 (divX p))
    have hhalf : (unInv (m + 1) p).length / 2 = (unInv m (contract 2 p)).length := by
      rw [length_unInv, hl, pow_succ]
      omega
    rw [uni, hhalf]
    rw [show unInv (m + 1) p = unInv m (contract 2 p) ++ unInv m (contract 2 p + contract 2 (divX p))
      from rfl, List.take_left, List.drop_left,
      uni_unInv m _ (natDegree_contract_le hd),
      uni_unInv m _ ((natDegree_add_le _ _).trans
        (max_le (natDegree_contract_le hd) (natDegree_contract_divX_le hd))),
      add_sub_cancel_left]
    exact split_contract p

/-- A table is its polynomial's. -/
theorem unInv_uni : ∀ (m : ℕ) (T : List EF), T.length = 2 ^ m → unInv m (uni m T) = T
  | 0, T, h => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using h)
    simp [uni, unInv]
  | m + 1, T, h => by
    have h2 : T.length = 2 * 2 ^ m := by rw [h, pow_succ, mul_comm]
    have hlo : (T.take (T.length / 2)).length = 2 ^ m := by rw [List.length_take]; omega
    have hhi : (T.drop (T.length / 2)).length = 2 ^ m := by rw [List.length_drop]; omega
    rw [uni, unInv, contract_split, contract_divX_split, add_sub_cancel, unInv_uni m _ hlo,
      unInv_uni m _ hhi, List.take_append_drop]

theorem uni_injective {m : ℕ} {T T' : List EF} (hT : T.length = 2 ^ m) (hT' : T'.length = 2 ^ m)
    (h : uni m T = uni m T') : T = T' := by
  rw [← unInv_uni m T hT, ← unInv_uni m T' hT', h]

/-- **Two tables agree at few points**: fewer than `2^m`. -/
theorem card_agree_le {m : ℕ} {T T' : List EF} (hT : T.length = 2 ^ m) (hT' : T'.length = 2 ^ m)
    (h : T ≠ T') :
    (Finset.univ.filter fun x : EF => evalMultilinearByEvals T (expandFromUnivariate x m)
      = evalMultilinearByEvals T' (expandFromUnivariate x m)).card ≤ 2 ^ m - 1 := by
  have hne : uni m T - uni m T' ≠ 0 := sub_ne_zero.mpr fun e => h (uni_injective hT hT' e)
  refine le_trans (Finset.card_le_card fun x hx => ?_)
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans (max_le (natDegree_uni_le m T) (natDegree_uni_le m T')))))
  rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_uni m T x hT,
    eval_uni m T' x hT', sub_eq_zero]
  exact (Finset.mem_filter.mp hx).2

/-! ## The table of a polynomial given by coefficients -/

/-- **The table of the multilinear polynomial with coefficients `c`**, the last coordinate the
coefficient's top bit. -/
def evalsOf : ℕ → List EF → List EF
  | 0, c => [c.headD 0]
  | m + 1, c =>
    (List.zipWith (fun a b => [a, a + b]) (evalsOf m (c.take (c.length / 2)))
      (evalsOf m (c.drop (c.length / 2)))).flatten

theorem length_evalsOf : ∀ (m : ℕ) (c : List EF), (evalsOf m c).length = 2 ^ m
  | 0, _ => rfl
  | m + 1, c => by
    have h : ∀ (u v : List EF), u.length = v.length →
        ((List.zipWith (fun a b => [a, a + b]) u v).flatten).length = 2 * u.length := by
      intro u
      induction u with
      | nil => intro v _; simp
      | cons a u ih =>
        intro v hv
        cases v with
        | nil => simp at hv
        | cons b v =>
          simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append,
            List.length_cons, List.length_nil]
          rw [ih v (by simpa using hv)]
          omega
    rw [evalsOf, h _ _ (by rw [length_evalsOf m, length_evalsOf m]), length_evalsOf m, pow_succ]
    omega

theorem foldPairs_interleave (p : EF) : ∀ u v : List EF,
    foldPairs p (List.zipWith (fun a b => [a, a + b]) u v).flatten
      = List.zipWith (fun a b => 1 * a + p * b) u v
  | [], _ => by simp [foldPairs]
  | _ :: _, [] => by simp [foldPairs]
  | a :: u, b :: v => by
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.cons_append, List.nil_append,
      foldPairs, foldPairs_interleave p u v, List.cons.injEq, and_true]
    ring

/-- The table's extension is the verifier's evaluation by coefficients, at the point reversed. -/
theorem evalML_evalsOf : ∀ (m : ℕ) (c y : List EF), y.length = m →
    evalMultilinearByEvals (evalsOf m c) y = evalMultilinearByCoeffs c y.reverse
  | 0, c, y, h => by
    obtain rfl := List.length_eq_zero_iff.mp h
    rfl
  | m + 1, c, y, h => by
    obtain ⟨y, p, rfl⟩ : ∃ y' p, y = y' ++ [p] :=
      ⟨y.dropLast, y.getLast (by rintro rfl; simp at h), (List.dropLast_append_getLast _).symm⟩
    have hy : y.length = m := by simpa using h
    rw [evalML_snoc, evalsOf, foldPairs_interleave,
      evalML_zipWith _ _ _ _ _ (by rw [length_evalsOf, length_evalsOf]),
      evalML_evalsOf m _ y hy, evalML_evalsOf m _ y hy, List.reverse_append, List.reverse_singleton,
      List.singleton_append, evalMultilinearByCoeffs]
    ring

theorem evalUnivariate_append (x : EF) : ∀ a b : List EF,
    evalUnivariate (a ++ b) x = evalUnivariate a x + x ^ a.length * evalUnivariate b x
  | [], b => by simp [evalUnivariate]
  | c :: a, b => by
    have h := evalUnivariate_append x a b
    simp only [evalUnivariate, List.cons_append, List.foldr_cons, List.length_cons] at h ⊢
    rw [h]
    ring

/-- At the powers of a point, the evaluation by coefficients is the univariate one. -/
theorem evalByCoeffs_expand : ∀ (m : ℕ) (c : List EF) (x : EF), c.length = 2 ^ m →
    evalMultilinearByCoeffs c (expandFromUnivariate x m).reverse = evalUnivariate c x
  | 0, c, x, h => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using h)
    simp [expandFromUnivariate, evalMultilinearByCoeffs, evalUnivariate]
  | m + 1, c, x, h => by
    have h2 : c.length = 2 * 2 ^ m := by rw [h, pow_succ, mul_comm]
    have hlo : (c.take (c.length / 2)).length = 2 ^ m := by rw [List.length_take]; omega
    have hhi : (c.drop (c.length / 2)).length = 2 ^ m := by rw [List.length_drop]; omega
    rw [expand_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      evalMultilinearByCoeffs, evalByCoeffs_expand m _ x hlo, evalByCoeffs_expand m _ x hhi]
    conv_rhs => rw [← List.take_append_drop (c.length / 2) c, evalUnivariate_append, hlo]
    ring

/-- **The final polynomial's table, at the powers of a point**, is the univariate evaluation of
its coefficients. -/
theorem evalML_evalsOf_expand (m : ℕ) (c : List EF) (x : EF) (h : c.length = 2 ^ m) :
    evalMultilinearByEvals (evalsOf m c) (expandFromUnivariate x m) = evalUnivariate c x := by
  rw [evalML_evalsOf m c _ (length_expand m x), evalByCoeffs_expand m c x h]

end LeanVM.Whir
