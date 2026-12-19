module

public import ZkLeanVM.Extract.Prefixes

@[expose] public section

/-!
# KoalaBear field-root splitting

The canonical root backend makes 24 binary refinements, then tests a coset
of size 127. The degree budget is shared by the two children at each split.
-/

namespace ZkLeanVM.Extract.Splitting

open CompPoly CompPoly.CPolynomial CompPoly.CPolynomial.Roots.FiniteField
open CompPoly.GuruswamiSudan Polynomial

variable {K : Type} [Field K] [BEq K] [LawfulBEq K]
set_option maxHeartbeats 800000

/-- One binary split uses a common remainder, with two distinct constant offsets. -/
def branch (p rem : CPolynomial K) (c : K) :=
  monicNormalize (gcdMonic p (rem - CPolynomial.C c))

theorem split_degree {p : CPolynomial K} (hp : p ≠ 0) (rem : CPolynomial K)
    {a b : K} (distinct : a ≠ b) :
    (branch p rem a).toPoly.natDegree + (branch p rem b).toPoly.natDegree ≤
      p.toPoly.natDegree := by
  have neq : p.toPoly ≠ 0 := by
    rw [← CPolynomial.toPoly_zero]
    exact mt CPolynomial.toPoly_inj.mp hp
  have divides (c : K) : (branch p rem c).toPoly ∣ p.toPoly :=
    (toPoly_monicNormalize_dvd_self _).trans (toPoly_gcdMonic_dvd_left _ _)
  have right (c : K) :
      (branch p rem c).toPoly ∣ rem.toPoly - Polynomial.C c := by
    rw [← CPolynomial.C_toPoly, ← CPolynomial.toPoly_sub]
    exact (toPoly_monicNormalize_dvd_self _).trans (toPoly_gcdMonic_dvd_right _ _)
  have coprime : IsCoprime (rem.toPoly - Polynomial.C a) (rem.toPoly - Polynomial.C b) := by
    refine ⟨Polynomial.C (b-a)⁻¹, -Polynomial.C (b-a)⁻¹, ?_⟩
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, sub_sub_sub_cancel_left, ← map_sub,
      ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr distinct.symm), map_one]
  have disjoint := (coprime.of_isCoprime_of_dvd_left (right a)).of_isCoprime_of_dvd_right (right b)
  have product := disjoint.mul_dvd (divides a) (divides b)
  rw [← Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero neq (divides a))
    (ne_zero_of_dvd_ne_zero neq (divides b))]
  exact natDegree_le_of_dvd product neq

theorem norm_degree (p : CPolynomial K) :
    p.monicNormalize.toPoly.natDegree = p.toPoly.natDegree := by
  let : DecidableEq K := instDecidableEqOfLawfulBEq
  rw [monicNormalize_toPoly_eq_normalize, natDegree_normalize]

private theorem positive {p : CPolynomial K} (h : ¬ (p.monicNormalize == 0 || p.monicNormalize == 1) = true) :
    0 < p.toPoly.natDegree := by
  let : DecidableEq K := instDecidableEqOfLawfulBEq
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
  have nonzero : p.toPoly ≠ 0 := by
    intro z
    apply h.1
    apply CPolynomial.toPoly_inj.mp
    rw [monicNormalize_toPoly_eq_normalize, z, normalize_zero, CPolynomial.toPoly_zero]
  by_contra! le
  apply h.2
  apply CPolynomial.toPoly_inj.mp
  rw [monicNormalize_toPoly_eq_normalize, CPolynomial.toPoly_one,
    ← (monic_normalize nonzero).natDegree_eq_zero, natDegree_normalize]
  omega

private theorem leaf_size (E : BatchEvalContext K) (a g : K) (n : ℕ) (p : CPolynomial K) :
    (smoothLeafLinearFactors E a g n p).size ≤ n := by
  have bound (l : List (K × ℕ)) (vals : Array K) (acc : Array (CPolynomial K)) :
      (l.foldl (fun out pair => if vals.getD pair.2 1 == 0
        then out.push (CPolynomial.linearFactor pair.1) else out) acc).size ≤ acc.size + l.length := by
    induction l generalizing acc with
    | nil => simp
    | cons x l ih =>
      rw [List.foldl_cons, List.length_cons]
      split
      · exact le_trans (ih _) (by rw [Array.size_push]; omega)
      · exact le_trans (ih _) (by omega)
  unfold smoothLeafLinearFactors linearFactorsFromLeafValues
  rw [← Array.foldl_toList]
  refine (bound _ _ _).trans ?_
  simp [smoothCosetPoints]

def order (n : ℕ) := 2 ^ n * 127

private theorem double (n : ℕ) : order (n + 1) = 2 * order n := by
  unfold order
  ring

variable (M : CPolynomial.Raw.MulContext K) (D : CPolynomial.Raw.ModContext K)
  (E : BatchEvalContext K)

def subproblem (n : ℕ) (a g : K) (p : CPolynomial K) (j : ℕ) :=
  branch p.monicNormalize (xPowModWith M D p.monicNormalize (order n))
    (a ^ order n * (g ^ order n) ^ j)

def factors (n : ℕ) (a g : K) (p : CPolynomial K) :=
  smoothCosetLinearFactorsWithSchedule M D E (List.replicate n 2 ++ [127]) (order n) a g p

/-- Count nonconstant nodes at every level, including the last coset test. -/
def nodes : ℕ → K → K → CPolynomial K → ℕ
  | 0, _, _, p =>
    if p.monicNormalize == 0 || p.monicNormalize == 1 then 0 else 1
  | n + 1, a, g, p =>
    if p.monicNormalize == 0 || p.monicNormalize == 1 then 0
    else if isRepresentedLinearFactor p.monicNormalize then 1
    else
      1 + nodes n a (g ^ 2) (subproblem M D n a g p 0) +
        nodes n (a * g) (g ^ 2) (subproblem M D n a g p 1)

private theorem factor_step {n : ℕ} {a g : K} {p : CPolynomial K}
    (h : ¬(p.monicNormalize == 0 || p.monicNormalize == 1) = true)
    (lin : ¬isRepresentedLinearFactor p.monicNormalize = true) :
    (factors M D E (n+1) a g p).size ≤
      (factors M D E n a (g ^ 2) (subproblem M D n a g p 0)).size +
        (factors M D E n (a*g) (g ^ 2) (subproblem M D n a g p 1)).size := by
  have h2 : 2 ≠ order (n + 1) := by
    rw [double, order]
    have := Nat.two_pow_pos n
    omega
  have half : order (n+1) / 2 = order n := by rw [double, Nat.mul_div_cancel_left _ (by decide)]
  unfold factors
  rw [List.replicate_succ, List.cons_append, smoothCosetLinearFactorsWithSchedule,
    ite_eq_right h, ite_eq_right lin, ite_eq_right (by decide : ¬ (2 : ℕ) ≤ 1), ite_eq_right h2]
  simp only [half, show List.range 2 = [0, 1] by decide, List.foldl_cons, List.foldl_nil,
    subproblem, branch, pow_zero, mul_one, pow_one]
  split_ifs <;> simp

private theorem degrees {n : ℕ} {a g : K} {p : CPolynomial K}
    (hp : p.monicNormalize ≠ 0) (ha : a ≠ 0) (hg : g ^ order n ≠ 1) :
    (subproblem M D n a g p 0).toPoly.natDegree +
      (subproblem M D n a g p 1).toPoly.natDegree ≤ p.toPoly.natDegree := by
  rw [← norm_degree p]
  refine split_degree hp _ ?_
  rw [pow_zero, mul_one, pow_one]
  exact fun he => hg (mul_left_cancel₀ (pow_ne_zero _ ha) (he.symm.trans (mul_one _).symm))

theorem split_bound (n : ℕ) {a g : K} (p : CPolynomial K) (ha : a ≠ 0) (hg : g ≠ 0)
    (primitive : ∀ b, n = b + 1 → g ^ order b ≠ 1) :
    nodes M D n a g p ≤ (n + 1) * p.toPoly.natDegree ∧
    (factors M D E n a g p).size ≤ 127 * p.toPoly.natDegree := by
  induction n generalizing a g p with
  | zero =>
    rw [nodes]
    unfold factors
    rw [List.replicate_zero, List.nil_append, smoothCosetLinearFactorsWithSchedule]
    split
    · simp
    · next h =>
      have pos := positive h
      simp only [one_mul, Nat.zero_add, ite_eq_right (by decide : ¬ (127 : ℕ) ≤ 1),
        ite_eq_left (show 127 = order 0 from rfl)]
      refine ⟨pos, ?_⟩
      split
      · exact le_trans (by decide : (1 : ℕ) ≤ 127) (Nat.le_mul_of_pos_right _ pos)
      · exact (leaf_size _ _ _ _ _).trans (Nat.le_mul_of_pos_right 127 pos)
  | succ n ih =>
    rw [nodes]
    split
    · next h =>
      refine ⟨Nat.zero_le _, ?_⟩
      rw [factors, List.replicate_succ, List.cons_append, smoothCosetLinearFactorsWithSchedule,
        ite_eq_left h]
      exact Nat.zero_le _
    · next h =>
      have pos := positive h
      split
      · next linear =>
        rw [factors, List.replicate_succ, List.cons_append, smoothCosetLinearFactorsWithSchedule,
          ite_eq_right h, ite_eq_left linear]
        exact ⟨Nat.mul_pos (by omega) pos, Nat.mul_pos (by decide) pos⟩
      · next nonlinear =>
        have hp : p.monicNormalize ≠ 0 := fun e => h (by simp [e])
        have prim : ∀ b, n = b + 1 → (g ^ 2) ^ order b ≠ 1 := by
          rintro b rfl
          rw [← pow_mul, ← double]
          exact primitive _ rfl
        obtain ⟨nl, fl⟩ := ih (subproblem M D n a g p 0) ha (pow_ne_zero 2 hg) prim
        obtain ⟨nr, fr⟩ := ih (subproblem M D n a g p 1) (mul_ne_zero ha hg) (pow_ne_zero 2 hg) prim
        have sum := degrees M D hp ha (primitive n rfl)
        constructor
        · rw [Nat.add_assoc, Nat.succ_mul (n + 1), Nat.add_comm ((n+1)*_)]
          refine Nat.add_le_add pos ((Nat.add_le_add nl nr).trans ?_)
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ sum
        · refine (factor_step M D E h nonlinear).trans ((Nat.add_le_add fl fr).trans ?_)
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ sum

theorem koala_bound (p : CPolynomial KoalaBear.Field) :
    nodes CPolynomial.Raw.MulContext.naive CPolynomial.Raw.ModContext.naive
        24 1 KoalaBear.primitiveRoot p ≤ 25 * p.toPoly.natDegree ∧
    (smoothNonzeroLinearFactorsWith CPolynomial.Raw.MulContext.naive
      CPolynomial.Raw.ModContext.naive (BatchEvalContext.horner KoalaBear.Field)
      KoalaBear.fieldSize KoalaBear.primitiveRoot KoalaBear.smoothRootSchedule p).size ≤
        127 * p.toPoly.natDegree := by
  have prim : IsPrimitiveRoot KoalaBear.primitiveRoot (KoalaBear.fieldSize - 1) := by
    rw [← KoalaBear.primitiveRoot_order]
    exact IsPrimitiveRoot.orderOf _
  apply split_bound
  · exact one_ne_zero
  · exact prim.ne_zero (by decide)
  · intro b h
    have : b = 23 := by omega
    subst b
    exact prim.pow_ne_one_of_pos_of_lt (by decide) (by decide)

private theorem product_degree (ctx : FiniteFieldContext K) {p : CPolynomial K}
    (hp : p ≠ 0) :
    (finiteFieldRootProductWith M D ctx p).toPoly.natDegree ≤ p.toPoly.natDegree := by
  let : DecidableEq K := instDecidableEqOfLawfulBEq
  have nz : p.monicNormalize.toPoly ≠ 0 := by
    rw [monicNormalize_toPoly_eq_normalize, ne_eq, normalize_eq_zero, ← CPolynomial.toPoly_zero,
      CPolynomial.toPoly_inj]
    exact hp
  rw [finiteFieldRootProductWith_toPoly_eq_normalize_gcd M D ctx hp, Polynomial.natDegree_normalize]
  exact (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) nz).trans (norm_degree p).le

abbrev Poly := CPolynomial KoalaBear.Field

def live (p : Poly) : Poly :=
  let q := (finiteFieldRootProduct koalaBearFiniteFieldContext p).monicNormalize
  if q.coeff 0 == 0 then q.divX.monicNormalize else q

/-- The field solver removes the zero root separately. Bound even the raw factors
before candidate validation and deduplication. -/
theorem field_work {p : Poly} (hp : p ≠ 0) :
    nodes CPolynomial.Raw.MulContext.naive CPolynomial.Raw.ModContext.naive
        24 1 KoalaBear.primitiveRoot (live p) ≤ 25 * p.toPoly.natDegree ∧
    (koalaBearSmoothCyclicRootContext.splitLinearFactorsWith
        CPolynomial.Raw.MulContext.naive CPolynomial.Raw.ModContext.naive
        (finiteFieldRootProduct koalaBearFiniteFieldContext p)).size ≤
      1 + 127 * p.toPoly.natDegree := by
  let q := (finiteFieldRootProduct koalaBearFiniteFieldContext p).monicNormalize
  have hq : q.toPoly.natDegree ≤ p.toPoly.natDegree := by
    unfold q
    rw [norm_degree]
    exact product_degree _ _ _ hp
  have hl : (live p).toPoly.natDegree ≤ p.toPoly.natDegree := by
    simp only [live]
    split
    · rw [norm_degree, CPolynomial.divX_toPoly]
      exact Polynomial.natDegree_divX_le.trans hq
    exact hq
  obtain ⟨hn, hf⟩ := koala_bound (live p)
  refine ⟨hn.trans (Nat.mul_le_mul_left _ hl), ?_⟩
  have hf' := hf.trans (Nat.mul_le_mul_left _ hl)
  change (smoothLinearFactorsAlgorithmWith CPolynomial.Raw.MulContext.naive
    CPolynomial.Raw.ModContext.naive (BatchEvalContext.horner KoalaBear.Field)
    KoalaBear.fieldSize KoalaBear.primitiveRoot KoalaBear.smoothRootSchedule
    (finiteFieldRootProduct koalaBearFiniteFieldContext p)).size ≤ _
  simp only [smoothLinearFactorsAlgorithmWith]
  split
  · exact Nat.zero_le _
  simp only [live] at hf'
  split at hf' <;> rename_i h <;> simp [h] <;> omega

end ZkLeanVM.Extract.Splitting
