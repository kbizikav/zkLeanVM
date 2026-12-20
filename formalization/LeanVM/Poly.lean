module

public import LeanVM.ExtField
public import LeanVMStatement.Verifier.Poly

@[expose] public section

/-!
# The verifier's polynomial evaluations, as polynomials

What the functions of `LeanVMStatement/Verifier/Poly.lean` compute, in the terms the soundness proofs
need:

* `evalUnivariate coeffs` is the evaluation of a polynomial of degree below `coeffs.length`
  (`ofCoeffs`), whose value at 0 is the head and at 1 the sum of the coefficients;
* `cubeSum k f` is the sum of `f` over `{0,1}^k`, split by the first or by the last coordinate;
* `DegLE d g`: in each coordinate separately, `g : List EF → EF` is a polynomial of degree at
  most `d`. `evalMultilinearByEvals evals` and `eqPoly a` have degree 1, and the property is
  closed under sums and products, so a sumcheck's summand has a round polynomial (`exists_roundPoly`).

No multivariate polynomial is used: a sumcheck binds one coordinate at a time, and each round
needs a univariate polynomial only.
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier Polynomial

/-! ## Sums and products of lists -/

theorem sum_eq (xs : List EF) : Verifier.sum xs = xs.sum := by
  have h : ∀ (a : EF), xs.foldl (· + ·) a = a + xs.sum := by
    induction xs with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp [ih, add_assoc]
  simpa [Verifier.sum] using h 0

theorem prod_eq (xs : List EF) : Verifier.prod xs = xs.prod := by
  have h : ∀ (a : EF), xs.foldl (· * ·) a = a * xs.prod := by
    induction xs with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp [ih, mul_assoc]
  simpa [Verifier.prod] using h 1

/-! ## Univariate polynomials by their coefficients -/

/-- The polynomial with coefficients `coeffs`, the constant first. -/
noncomputable def ofCoeffs (coeffs : List EF) : EF[X] :=
  coeffs.foldr (fun c acc => acc * X + C c) 0

@[simp] theorem ofCoeffs_nil : ofCoeffs [] = 0 := rfl

@[simp] theorem ofCoeffs_cons (c : EF) (cs : List EF) :
    ofCoeffs (c :: cs) = ofCoeffs cs * X + C c := rfl

theorem eval_ofCoeffs (coeffs : List EF) (x : EF) :
    (ofCoeffs coeffs).eval x = evalUnivariate coeffs x := by
  induction coeffs with
  | nil => simp [evalUnivariate]
  | cons c cs ih =>
    simp only [ofCoeffs_cons, eval_add, eval_mul, eval_X, eval_C, ih]
    rfl

theorem coeff_ofCoeffs (coeffs : List EF) (n : ℕ) :
    (ofCoeffs coeffs).coeff n = coeffs.getD n 0 := by
  induction coeffs generalizing n with
  | nil => simp
  | cons c cs ih =>
    cases n with
    | zero => simp
    | succ n => simp [ih, coeff_C_succ]

theorem natDegree_ofCoeffs_le {coeffs : List EF} {d : ℕ} (h : coeffs.length ≤ d + 1) :
    (ofCoeffs coeffs).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_ofCoeffs]
  have hlen : coeffs.length ≤ N := by omega
  simp [List.getD, List.getElem?_eq_none hlen]

theorem evalUnivariate_zero (coeffs : List EF) : evalUnivariate coeffs 0 = coeffs.headD 0 := by
  cases coeffs with
  | nil => rfl
  | cons c cs =>
    show evalUnivariate cs 0 * 0 + c = c
    simp

theorem evalUnivariate_one (coeffs : List EF) : evalUnivariate coeffs 1 = Verifier.sum coeffs := by
  rw [sum_eq]
  induction coeffs with
  | nil => rfl
  | cons c cs ih =>
    show evalUnivariate cs 1 * 1 + c = _
    rw [ih, List.sum_cons]; ring

/-- The sumcheck verifier's test on a round polynomial: its values at 0 and 1 add up to the
claim. -/
theorem head_add_sum (coeffs : List EF) :
    coeffs.headD 0 + Verifier.sum coeffs = (ofCoeffs coeffs).eval 0 + (ofCoeffs coeffs).eval 1 := by
  rw [eval_ofCoeffs, eval_ofCoeffs, evalUnivariate_zero, evalUnivariate_one]

/-- Two lists of coefficients of the same length give the same polynomial only if equal. -/
theorem ofCoeffs_injective {v w : List EF} (hlen : v.length = w.length)
    (h : ofCoeffs v = ofCoeffs w) : v = w := by
  apply List.ext_getElem hlen
  intro i hv hw
  have hc := congrArg (fun p => p.coeff i) h
  simpa [coeff_ofCoeffs, List.getD, hv, hw] using hc

/-- **The bad challenges of a batching by powers**: where two different lists of values,
combined with the powers of the challenge, agree. -/
noncomputable def coeffsBad (v w : List EF) : Finset EF :=
  (ofCoeffs v - ofCoeffs w).roots.toFinset

/-- A batching of at most `n + 1` values has at most `n` bad challenges. -/
theorem card_coeffsBad_le {v w : List EF} {n : ℕ} (hv : v.length ≤ n + 1) (hw : w.length ≤ n + 1) :
    (coeffsBad v w).card ≤ n :=
  (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans <| by
    simpa using natDegree_sub_le_of_le (natDegree_ofCoeffs_le hv) (natDegree_ofCoeffs_le hw)

/-- Two different lists of values, combined with the powers of a challenge that is not bad,
differ. -/
theorem evalUnivariate_ne {v w : List EF} (hlen : v.length = w.length) (h : v ≠ w) {x : EF}
    (hx : x ∉ coeffsBad v w) : evalUnivariate v x ≠ evalUnivariate w x := by
  have hpoly : ofCoeffs v - ofCoeffs w ≠ 0 :=
    fun h0 => h (ofCoeffs_injective hlen (sub_eq_zero.mp h0))
  intro heq
  apply hx
  rw [coeffsBad, Multiset.mem_toFinset, mem_roots hpoly, IsRoot, eval_sub, eval_ofCoeffs,
    eval_ofCoeffs, heq, sub_self]

/-- The verifier's `powers`, against a list of values: the polynomial with these coefficients. -/
theorem dotProduct_powers (x : EF) : ∀ (v : List EF) (n : ℕ), v.length ≤ n →
    Verifier.dotProduct (powers x n) v = evalUnivariate v x := by
  have hshift : ∀ n, powers x (n + 1) = 1 :: (powers x n).map (x * ·) := by
    intro n
    simp only [powers, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ _ ?_ (List.map_congr_left fun i _ => ?_)
    · rw [EF_pow_eq, pow_zero]
    · simp only [Function.comp, EF_pow_eq, pow_succ']
  have hdot : ∀ (P v : List EF), Verifier.dotProduct (P.map (x * ·)) v = x * Verifier.dotProduct P v := by
    intro P
    induction P with
    | nil => intro v; simp [Verifier.dotProduct, sum_eq]
    | cons a P ih =>
      intro v
      cases v with
      | nil => simp [Verifier.dotProduct, sum_eq]
      | cons c v =>
        have := ih v
        simp only [Verifier.dotProduct, sum_eq] at this ⊢
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, this]
        ring
  intro v
  induction v with
  | nil => intro n _; simp [Verifier.dotProduct, sum_eq, evalUnivariate]
  | cons c v ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
    have hrec := ih n (by simpa using hn)
    rw [hshift]
    have hcons : Verifier.dotProduct (1 :: (powers x n).map (x * ·)) (c :: v)
        = c + Verifier.dotProduct ((powers x n).map (x * ·)) v := by
      simp [Verifier.dotProduct, sum_eq]
    rw [hcons, hdot, hrec]
    show _ = evalUnivariate v x * x + c
    ring

/-! ## Sums over the Boolean cube -/

/-- The sum of `f` over `{0,1}^k`. -/
def cubeSum : ℕ → (List EF → EF) → EF
  | 0, f => f []
  | k + 1, f => cubeSum k (fun y => f (0 :: y)) + cubeSum k (fun y => f (1 :: y))

theorem cubeSum_add (k : ℕ) (f g : List EF → EF) :
    cubeSum k (fun y => f y + g y) = cubeSum k f + cubeSum k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [cubeSum, ih]; ring

theorem cubeSum_mul_left (k : ℕ) (a : EF) (f : List EF → EF) :
    cubeSum k (fun y => a * f y) = a * cubeSum k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [cubeSum, ih]; ring

/-- The cube, split by its last coordinate. -/
theorem cubeSum_snoc (k : ℕ) (f : List EF → EF) :
    cubeSum (k + 1) f = cubeSum k (fun y => f (y ++ [0]) + f (y ++ [1])) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [cubeSum, ih, ih]
    rfl

/-- A list of zeros and ones. -/
def IsBool (y : List EF) : Prop := ∀ b ∈ y, b = 0 ∨ b = 1

theorem isBool_nil : IsBool [] := fun _ h => absurd h List.not_mem_nil

theorem IsBool.cons_zero {y : List EF} (h : IsBool y) : IsBool (0 :: y) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Or.inl rfl
  · exact h b hb

theorem IsBool.cons_one {y : List EF} (h : IsBool y) : IsBool (1 :: y) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Or.inr rfl
  · exact h b hb

/-- Two functions equal on `{0,1}^k` have the same sum. -/
theorem cubeSum_congr {k : ℕ} {f g : List EF → EF}
    (h : ∀ y, IsBool y → y.length = k → f y = g y) : cubeSum k f = cubeSum k g := by
  induction k generalizing f g with
  | zero => exact h [] isBool_nil rfl
  | succ k ih =>
    rw [cubeSum, cubeSum]
    rw [ih fun y hy hk => h (0 :: y) hy.cons_zero (by simp [hk]),
      ih fun y hy hk => h (1 :: y) hy.cons_one (by simp [hk])]

/-! ## Polynomials in each coordinate -/

/-- In each coordinate separately, `g` is a polynomial of degree at most `d`. -/
def DegLE (d : ℕ) (g : List EF → EF) : Prop :=
  ∀ pre suf : List EF, ∃ p : EF[X], p.natDegree ≤ d ∧ ∀ c, p.eval c = g (pre ++ c :: suf)

theorem DegLE.const (a : EF) : DegLE 0 fun _ => a :=
  fun _ _ => ⟨C a, by simp, by simp⟩

theorem DegLE.mono {d e : ℕ} {g : List EF → EF} (h : DegLE d g) (hde : d ≤ e) : DegLE e g :=
  fun pre suf => let ⟨p, hp, hpe⟩ := h pre suf; ⟨p, hp.trans hde, hpe⟩

theorem DegLE.add {d : ℕ} {g₁ g₂ : List EF → EF} (h₁ : DegLE d g₁) (h₂ : DegLE d g₂) :
    DegLE d fun y => g₁ y + g₂ y := by
  intro pre suf
  obtain ⟨p₁, hp₁, he₁⟩ := h₁ pre suf
  obtain ⟨p₂, hp₂, he₂⟩ := h₂ pre suf
  exact ⟨p₁ + p₂, natDegree_add_le_of_degree_le hp₁ hp₂, fun c => by simp [he₁, he₂]⟩

theorem DegLE.mul {d₁ d₂ : ℕ} {g₁ g₂ : List EF → EF} (h₁ : DegLE d₁ g₁) (h₂ : DegLE d₂ g₂) :
    DegLE (d₁ + d₂) fun y => g₁ y * g₂ y := by
  intro pre suf
  obtain ⟨p₁, hp₁, he₁⟩ := h₁ pre suf
  obtain ⟨p₂, hp₂, he₂⟩ := h₂ pre suf
  exact ⟨p₁ * p₂, natDegree_mul_le_of_le hp₁ hp₂, fun c => by simp [he₁, he₂]⟩

theorem DegLE.const_mul {d : ℕ} {g : List EF → EF} (a : EF) (h : DegLE d g) :
    DegLE d fun y => a * g y := by
  simpa using (DegLE.const a).mul h

/-- A polynomial in each coordinate stays one with coordinates appended. -/
theorem DegLE.append {d : ℕ} {g : List EF → EF} (h : DegLE d g) (tail : List EF) :
    DegLE d fun y => g (y ++ tail) := by
  intro pre suf
  obtain ⟨p, hp, he⟩ := h pre (suf ++ tail)
  exact ⟨p, hp, fun c => by simp [he]⟩

/-- Affine in each coordinate: degree 1. -/
theorem DegLE.of_affine {g : List EF → EF}
    (h : ∀ pre suf : List EF, ∃ a b : EF, ∀ c, g (pre ++ c :: suf) = a + b * c) : DegLE 1 g := by
  intro pre suf
  obtain ⟨a, b, hab⟩ := h pre suf
  refine ⟨C a + C b * X, ?_, fun c => by simp [hab]⟩
  refine natDegree_add_le_of_degree_le (by simp) ?_
  exact (natDegree_C_mul_le _ _).trans (by simp)

/-- The round polynomial of a sum over the cube: the sum, as a polynomial in one more
coordinate. -/
theorem exists_cubeSum_poly {d : ℕ} (k : ℕ) (f : List EF → EF → EF)
    (h : ∀ y : List EF, ∃ p : EF[X], p.natDegree ≤ d ∧ ∀ c, p.eval c = f y c) :
    ∃ G : EF[X], G.natDegree ≤ d ∧ ∀ c, G.eval c = cubeSum k fun y => f y c := by
  induction k generalizing f with
  | zero => exact h []
  | succ k ih =>
    obtain ⟨G₀, hG₀, he₀⟩ := ih (fun y => f (0 :: y)) fun y => h (0 :: y)
    obtain ⟨G₁, hG₁, he₁⟩ := ih (fun y => f (1 :: y)) fun y => h (1 :: y)
    exact ⟨G₀ + G₁, natDegree_add_le_of_degree_le hG₀ hG₁, fun c => by simp [cubeSum, he₀, he₁]⟩

/-- **The round polynomial.** With the coordinates `suffix` bound, the sum of `g` over the `k`
coordinates before the one being bound is a polynomial of degree at most `d` in it. -/
theorem exists_roundPoly {d : ℕ} {g : List EF → EF} (hg : DegLE d g) (k : ℕ) (suffix : List EF) :
    ∃ G : EF[X], G.natDegree ≤ d ∧ ∀ c, G.eval c = cubeSum k fun y => g (y ++ c :: suffix) :=
  exists_cubeSum_poly k (fun y c => g (y ++ c :: suffix)) fun y => hg y suffix

/-! ## Multilinear polynomials by their evaluations -/

theorem evalML_nil (evals : List EF) : evalMultilinearByEvals evals [] = evals.headD 0 := rfl

/-- The last coordinate is bound first. -/
theorem evalML_snoc (evals point : List EF) (r : EF) :
    evalMultilinearByEvals evals (point ++ [r])
      = evalMultilinearByEvals (foldPairs r evals) point := by
  simp [evalMultilinearByEvals]

theorem length_foldPairs (r : EF) : ∀ l : List EF, (foldPairs r l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [foldPairs]
  | _ :: _ :: l => by
    rw [foldPairs, List.length_cons, length_foldPairs r l]
    simp only [List.length_cons]
    omega

/-- Binding a coordinate commutes with a linear combination of two tables. -/
theorem foldPairs_zipWith (r s t : EF) : ∀ u v : List EF,
    foldPairs r (List.zipWith (fun a b => s * a + t * b) u v)
      = List.zipWith (fun a b => s * a + t * b) (foldPairs r u) (foldPairs r v)
  | [], _ => by simp [foldPairs]
  | [_], [] => by simp [foldPairs]
  | [_], [_] => by simp [foldPairs]
  | [_], _ :: _ :: _ => by simp [foldPairs]
  | _ :: _ :: _, [] => by simp [foldPairs]
  | _ :: _ :: _, [_] => by simp [foldPairs]
  | a :: b :: u, a' :: b' :: v => by
    simp only [List.zipWith_cons_cons, foldPairs, foldPairs_zipWith r s t u v, List.cons.injEq,
      and_true]
    ring

/-- A table with a coordinate bound to `c`: the combination of its two halves. -/
theorem foldPairs_eq (c : EF) : ∀ l : List EF,
    foldPairs c l
      = List.zipWith (fun a b => (1 - c) * a + c * b) (foldPairs 0 l) (foldPairs 1 l)
  | [] => rfl
  | [_] => by simp [foldPairs]
  | a :: b :: l => by
    simp only [foldPairs, List.zipWith_cons_cons, ← foldPairs_eq c l, List.cons.injEq, and_true]
    ring

/-- Binding a coordinate to 0 or 1 commutes with the product of two tables. -/
theorem foldPairs_mul {b : EF} (hb : b = 0 ∨ b = 1) : ∀ u v : List EF,
    foldPairs b (List.zipWith (· * ·) u v)
      = List.zipWith (· * ·) (foldPairs b u) (foldPairs b v)
  | [], _ => by simp [foldPairs]
  | [_], [] => by simp [foldPairs]
  | [_], [_] => by simp [foldPairs]
  | [_], _ :: _ :: _ => by simp [foldPairs]
  | _ :: _ :: _, [] => by simp [foldPairs]
  | _ :: _ :: _, [_] => by simp [foldPairs]
  | x :: y :: u, x' :: y' :: v => by
    simp only [List.zipWith_cons_cons, foldPairs, foldPairs_mul hb u v, List.cons.injEq, and_true]
    rcases hb with rfl | rfl <;> ring

theorem foldPairs_append (r : EF) : ∀ A B : List EF, A.length % 2 = 0 →
    foldPairs r (A ++ B) = foldPairs r A ++ foldPairs r B
  | [], B, _ => by simp [foldPairs]
  | [_], _, h => by simp at h
  | a :: b :: A, B, h => by
    simp only [List.cons_append, foldPairs, List.cons.injEq, true_and]
    exact foldPairs_append r A B (by simp only [List.length_cons] at h; omega)

/-- The evaluation is linear in the table. -/
theorem evalML_zipWith (s t : EF) (point : List EF) : ∀ u v : List EF, u.length = v.length →
    evalMultilinearByEvals (List.zipWith (fun a b => s * a + t * b) u v) point
      = s * evalMultilinearByEvals u point + t * evalMultilinearByEvals v point := by
  induction point using List.reverseRecOn with
  | nil =>
    intro u v h
    rw [evalML_nil, evalML_nil, evalML_nil]
    cases u with
    | nil =>
      cases v with
      | nil => simp
      | cons _ _ => simp at h
    | cons a u =>
      cases v with
      | nil => simp at h
      | cons b v => simp
  | append_singleton point r ih =>
    intro u v h
    rw [evalML_snoc, evalML_snoc, evalML_snoc, foldPairs_zipWith]
    exact ih _ _ (by rw [length_foldPairs, length_foldPairs, h])

/-- The evaluation, by the last coordinate. -/
theorem evalML_foldPairs (r : EF) (T y : List EF) :
    evalMultilinearByEvals (foldPairs r T) y
      = (1 - r) * evalMultilinearByEvals (foldPairs 0 T) y
        + r * evalMultilinearByEvals (foldPairs 1 T) y := by
  rw [foldPairs_eq r T, evalML_zipWith _ _ _ _ _ (by rw [length_foldPairs, length_foldPairs])]

/-- At a point of zeros and ones the evaluation is an entry of the table: it is
multiplicative. -/
theorem evalML_mul {y : List EF} (hy : IsBool y) : ∀ u v : List EF,
    evalMultilinearByEvals (List.zipWith (· * ·) u v) y
      = evalMultilinearByEvals u y * evalMultilinearByEvals v y := by
  induction y using List.reverseRecOn with
  | nil =>
    intro u v
    rw [evalML_nil, evalML_nil, evalML_nil]
    cases u <;> cases v <;> simp
  | append_singleton y b ih =>
    intro u v
    have hb : b = 0 ∨ b = 1 := hy b (by simp)
    rw [evalML_snoc, evalML_snoc, evalML_snoc, foldPairs_mul hb]
    exact ih (fun c hc => hy c (by simp [hc])) _ _

/-- The evaluation is affine in each coordinate of the point. -/
theorem evalML_affine (evals pre suf : List EF) :
    ∃ a b : EF, ∀ c, evalMultilinearByEvals evals (pre ++ c :: suf) = a + b * c := by
  induction suf using List.reverseRecOn generalizing evals with
  | nil =>
    refine ⟨evalMultilinearByEvals (foldPairs 0 evals) pre,
      evalMultilinearByEvals (foldPairs 1 evals) pre
        - evalMultilinearByEvals (foldPairs 0 evals) pre, fun c => ?_⟩
    rw [evalML_snoc, evalML_foldPairs]
    ring
  | append_singleton suf r ih =>
    obtain ⟨a, b, hab⟩ := ih (foldPairs r evals)
    refine ⟨a, b, fun c => ?_⟩
    rw [← hab c, ← evalML_snoc]
    simp

/-- The evaluation, by the first coordinate: the combination of the table's two halves. -/
theorem evalML_append (p : EF) (rest : List EF) : ∀ lo hi : List EF,
    lo.length = 2 ^ rest.length → hi.length = 2 ^ rest.length →
    evalMultilinearByEvals (lo ++ hi) (p :: rest)
      = (1 - p) * evalMultilinearByEvals lo rest + p * evalMultilinearByEvals hi rest := by
  induction rest using List.reverseRecOn with
  | nil =>
    intro lo hi hlo hhi
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlo)
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hhi)
    simp only [evalMultilinearByEvals, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.foldl_cons, List.foldl_nil, List.cons_append, foldPairs, List.headD_cons]
    ring
  | append_singleton rest r ih =>
    intro lo hi hlo hhi
    have hpow : 2 ^ (rest ++ [r]).length = 2 * 2 ^ rest.length := by
      rw [List.length_append, List.length_singleton, pow_succ, mul_comm]
    rw [hpow] at hlo hhi
    rw [← List.cons_append, evalML_snoc, evalML_snoc, evalML_snoc,
      foldPairs_append r lo hi (by omega),
      ih _ _ (by rw [length_foldPairs]; omega) (by rw [length_foldPairs]; omega)]

/-- A table with its first coordinate bound to `p`. -/
def bindFirst (p : EF) (T : List EF) : List EF :=
  List.zipWith (fun a b => (1 - p) * a + p * b) (T.take (T.length / 2)) (T.drop (T.length / 2))

theorem length_bindFirst (p : EF) {T : List EF} {k : ℕ} (h : T.length = 2 ^ (k + 1)) :
    (bindFirst p T).length = 2 ^ k := by
  have h2 : T.length = 2 * 2 ^ k := by rw [h, pow_succ, mul_comm]
  simp only [bindFirst, List.length_zipWith, List.length_take, List.length_drop]
  omega

theorem evalML_cons (p : EF) {rest T : List EF} (h : T.length = 2 ^ (rest.length + 1)) :
    evalMultilinearByEvals T (p :: rest) = evalMultilinearByEvals (bindFirst p T) rest := by
  have h2 : T.length = 2 * 2 ^ rest.length := by rw [h, pow_succ, mul_comm]
  have hlo : (T.take (T.length / 2)).length = 2 ^ rest.length := by
    rw [List.length_take]; omega
  have hhi : (T.drop (T.length / 2)).length = 2 ^ rest.length := by
    rw [List.length_drop]; omega
  conv_lhs => rw [← List.take_append_drop (T.length / 2) T]
  rw [evalML_append p rest _ _ hlo hhi, bindFirst, evalML_zipWith _ _ _ _ _ (hlo.trans hhi.symm)]

/-- Two tables that agree with their first coordinate bound to two different values are
equal. -/
theorem eq_of_bindFirst_eq {A B : List EF} {k : ℕ} (hA : A.length = 2 ^ (k + 1))
    (hB : B.length = 2 ^ (k + 1)) {p q : EF} (hpq : p ≠ q)
    (hp : bindFirst p A = bindFirst p B) (hq : bindFirst q A = bindFirst q B) : A = B := by
  have hA2 : A.length = 2 * 2 ^ k := by rw [hA, pow_succ, mul_comm]
  have hB2 : B.length = 2 * 2 ^ k := by rw [hB, pow_succ, mul_comm]
  have key : ∀ j (hj : j < 2 ^ k),
      A[j]'(by omega) = B[j]'(by omega)
        ∧ A[A.length / 2 + j]'(by omega) = B[B.length / 2 + j]'(by omega) := by
    intro j hj
    have hjp : j < (bindFirst p A).length := by rw [length_bindFirst p hA]; exact hj
    have hjq : j < (bindFirst q A).length := by rw [length_bindFirst q hA]; exact hj
    have ep := List.getElem_of_eq hp hjp
    have eq := List.getElem_of_eq hq hjq
    simp only [bindFirst, List.getElem_zipWith, List.getElem_take, List.getElem_drop] at ep eq
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have hw : (p - q) * ((A[A.length / 2 + j]'(by omega) - B[B.length / 2 + j]'(by omega))
        - (A[j]'(by omega) - B[j]'(by omega))) = 0 := by
      linear_combination ep - eq
    have hw' := (mul_eq_zero.mp hw).resolve_left hsub
    have hu : A[j]'(by omega) - B[j]'(by omega) = 0 := by
      linear_combination ep - p * hw'
    exact ⟨sub_eq_zero.mp hu, sub_eq_zero.mp (by linear_combination hw' + hu)⟩
  apply List.ext_getElem (by rw [hA, hB])
  intro i hiA hiB
  by_cases hi : i < 2 ^ k
  · exact (key i hi).1
  · have h := (key (i - 2 ^ k) (by omega)).2
    have e1 : A.length / 2 + (i - 2 ^ k) = i := by omega
    have e2 : B.length / 2 + (i - 2 ^ k) = i := by omega
    simpa only [e1, e2] using h

/-- The values of the first coordinate at which two tables become equal. -/
def bindFirstBad (A B : List EF) : Finset EF :=
  Finset.univ.filter fun p => bindFirst p A = bindFirst p B

theorem card_bindFirstBad_le {A B : List EF} {k : ℕ} (hA : A.length = 2 ^ (k + 1))
    (hB : B.length = 2 ^ (k + 1)) (h : A ≠ B) : (bindFirstBad A B).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hpq
  simp only [bindFirstBad, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  exact h (eq_of_bindFirst_eq hA hB hpq hp hq)

/-- No coordinate of `point`, drawn first to last, makes two different tables equal. -/
def MleAvoids : (A B point : List EF) → Prop
  | _, _, [] => True
  | A, B, p :: rest => p ∉ bindFirstBad A B ∧ MleAvoids (bindFirst p A) (bindFirst p B) rest

/-- **Two different tables have different evaluations**, at a point no coordinate of which
makes them equal. -/
theorem evalML_ne {point : List EF} : ∀ {A B : List EF}, A.length = 2 ^ point.length →
    B.length = 2 ^ point.length → A ≠ B → MleAvoids A B point →
    evalMultilinearByEvals A point ≠ evalMultilinearByEvals B point := by
  induction point with
  | nil =>
    intro A B hA hB h _
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hA)
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hB)
    simpa [evalML_nil] using h
  | cons p rest ih =>
    intro A B hA hB h hav
    rw [evalML_cons p hA, evalML_cons p hB]
    refine ih (length_bindFirst p hA) (length_bindFirst p hB) ?_ hav.2
    intro heq
    exact hav.1 (by simp [bindFirstBad, heq])

theorem degLE_evalML (evals : List EF) : DegLE 1 (evalMultilinearByEvals evals) :=
  DegLE.of_affine (evalML_affine evals)

/-! ## The `eq` polynomial -/

theorem eqPoly_nil_left (b : List EF) : eqPoly [] b = 1 := by
  simp [eqPoly, prod_eq]

theorem eqPoly_nil_right (a : List EF) : eqPoly a [] = 1 := by
  simp [eqPoly, prod_eq]

theorem eqPoly_cons (x y : EF) (a b : List EF) :
    eqPoly (x :: a) (y :: b) = (x * y + (1 - x) * (1 - y)) * eqPoly a b := by
  simp [eqPoly, prod_eq]

theorem eqPoly_affine (a pre suf : List EF) :
    ∃ u v : EF, ∀ c, eqPoly a (pre ++ c :: suf) = u + v * c := by
  induction pre generalizing a with
  | nil =>
    cases a with
    | nil => exact ⟨1, 0, fun c => by simp [eqPoly_nil_left]⟩
    | cons x a =>
      exact ⟨(1 - x) * eqPoly a suf, (2 * x - 1) * eqPoly a suf, fun c => by
        rw [List.nil_append, eqPoly_cons]; ring⟩
  | cons y pre ih =>
    cases a with
    | nil => exact ⟨1, 0, fun c => by simp [eqPoly_nil_left]⟩
    | cons x a =>
      obtain ⟨u, v, huv⟩ := ih a
      exact ⟨(x * y + (1 - x) * (1 - y)) * u, (x * y + (1 - x) * (1 - y)) * v, fun c => by
        rw [List.cons_append, eqPoly_cons, huv]; ring⟩

theorem degLE_eqPoly (a : List EF) : DegLE 1 (eqPoly a) :=
  DegLE.of_affine (eqPoly_affine a)

theorem eqPoly_snoc (x y : EF) : ∀ a b : List EF, a.length = b.length →
    eqPoly (a ++ [x]) (b ++ [y]) = eqPoly a b * (x * y + (1 - x) * (1 - y))
  | [], [], _ => by simp [eqPoly, prod_eq]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | u :: a, v :: b, h => by
    rw [List.cons_append, List.cons_append, eqPoly_cons, eqPoly_cons,
      eqPoly_snoc x y a b (by simpa using h)]
    ring

/-- **The multilinear extension**: the evaluation at `x` is the sum over the cube of the
evaluations there, weighted by `eq(x, ·)`. -/
theorem evalML_eq_cubeSum (x : List EF) : ∀ T : List EF,
    evalMultilinearByEvals T x
      = cubeSum x.length fun y => eqPoly x y * evalMultilinearByEvals T y := by
  induction x using List.reverseRecOn with
  | nil => intro T; simp [cubeSum, eqPoly_nil_left]
  | append_singleton x r ih =>
    intro T
    rw [evalML_snoc, ih, List.length_append, List.length_singleton, cubeSum_snoc]
    apply cubeSum_congr
    intro y _ hy
    rw [eqPoly_snoc _ _ _ _ hy.symm, eqPoly_snoc _ _ _ _ hy.symm, evalML_snoc, evalML_snoc,
      evalML_foldPairs r T y]
    ring

/-! ## A nonzero function, affine in each coordinate, stays nonzero -/

/-- **The bad values of a coordinate**: those that make `f` vanish, the other coordinates being
`pre` and `suf`. -/
def coordBad (f : List EF → EF) (pre suf : List EF) : Finset EF :=
  Finset.univ.filter fun c => f (pre ++ c :: suf) = 0

/-- If `f` is affine in a coordinate and does not vanish for some value of it, it vanishes for at
most one. The coordinates may be bound in any order. -/
theorem card_coordBad_le {f : List EF → EF} {pre suf : List EF}
    (hf : ∃ a b : EF, ∀ c, f (pre ++ c :: suf) = a + b * c) {x : EF}
    (hx : f (pre ++ x :: suf) ≠ 0) : (coordBad f pre suf).card ≤ 1 := by
  obtain ⟨a, b, hab⟩ := hf
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [coordBad, Finset.mem_filter, Finset.mem_univ, true_and, hab] at hp hq
  by_contra hpq
  have hb : b = 0 := by
    have h : b * (p - q) = 0 := by linear_combination hp - hq
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hpq)
  apply hx
  rw [hab, hb, zero_mul, add_zero]
  rw [hb, zero_mul, add_zero] at hp
  exact hp

end LeanVM
