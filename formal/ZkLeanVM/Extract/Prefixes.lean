module

public import ZkLeanVM.Extract.Decoder

@[expose] public section

/-!
# The width of the Roth–Ruckenstein search

Each child inherits at most the multiplicity of its chosen root. Summing over
distinct roots bounds the number of prefixes at every depth by the initial
Y-degree, including branches that are later discarded.
-/

namespace ZkLeanVM.Extract.Prefixes

open CompPoly CompPoly.GuruswamiSudan Polynomial

variable {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]
set_option maxHeartbeats 750000

omit [BEq K] [LawfulBEq K] [DecidableEq K] in
private theorem fold_sum {A : Type} (read : A → K) (step : A → ℕ → A)
    (term : ℕ → K) (n : ℕ) (acc : A)
    (eq : ∀ a j, read (step a j) = read a + term j) :
    read ((List.range' 0 n).foldl step acc) = read acc + ∑ j ∈ Finset.range n, term j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, eq, ih,
      Finset.sum_range_succ, add_assoc, one_mul, zero_add]

/-- In `Q(X, a + XY)` the term of Y-degree j contains X^j. -/
private theorem shifted (Q : CBivariate K) (a : K) (i j : ℕ) :
    (substituteYRootPlusXY Q a).coeff i j =
      if j ≤ i then ∑ y ∈ Finset.range Q.val.size,
        Q.coeff (i - j) y * (Nat.choose y j : K) * a ^ (y - j)
      else 0 := by
  let t := fun y x z : ℕ =>
    if i = x + z ∧ j = z then Q.coeff x y * (Nat.choose y z : K) * a ^ (y - z) else 0
  let read := fun p : CBivariate K => p.coeff i j
  have eq : (substituteYRootPlusXY Q a).coeff i j =
      ∑ y ∈ Finset.range Q.val.size, ∑ x ∈ Finset.range (Q.val.coeff y).val.size,
        ∑ z ∈ Finset.range (y + 1), t y x z := by
    have zero : (default : CBivariate K) = 0 := rfl
    simp [substituteYRootPlusXY, Std.Legacy.Range.forIn_eq_forIn_range', zero, -CBivariate.coeff_eq_coeff_coeff]
    refine (fold_sum read _ (fun y => ∑ x ∈ Finset.range (Q.val.coeff y).val.size,
      ∑ z ∈ Finset.range (y + 1), t y x z) Q.val.size 0 ?_).trans ?_
    · intro acc y
      refine fold_sum read _ (fun x => ∑ z ∈ Finset.range (y + 1), t y x z) _ acc ?_
      intro b x
      refine fold_sum read _ (t y x) _ b ?_
      intro c z
      simp only [read, CBivariate.coeff_add, CBivariate.coeff_monomialXY, t]
      rfl
    · simp only [read, CBivariate.coeff_zero, zero_add]
  rw [eq]
  by_cases h : j ≤ i
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single (i - j)]
    · rw [Finset.sum_eq_single j]
      · simp [t, Nat.sub_add_cancel h]
      · intro z _ hz
        simp [t, Ne.symm hz]
      · intro hj
        rw [Finset.mem_range] at hj
        simp [t, Nat.choose_eq_zero_of_lt (show y < j by omega)]
    · intro x _ hx
      exact Finset.sum_eq_zero fun z _ => ite_eq_right (by omega)
    · intro hx
      have hz := cpoly_coeff_eq_zero_of_size_le (Q.val.coeff y)
        (Nat.le_of_not_lt (mt Finset.mem_range.mpr hx))
      change Q.coeff (i - j) y = 0 at hz
      simp only [t, hz, zero_mul, ite_self, Finset.sum_const_zero]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => ite_eq_right (by omega)

noncomputable def initial (Q : CBivariate K) : K[X] :=
  (initialCoefficientPolynomial Q).toPoly

private theorem diagonal (Q : CBivariate K) (a : K) (j : ℕ) :
    (substituteYRootPlusXY Q a).coeff j j = (taylor a (initial Q)).coeff j := by
  rw [shifted, ite_eq_left le_rfl, Nat.sub_self, initial, initialCoefficientPolynomial,
    List.range_eq_range']
  let read := fun p : CPolynomial K => (taylor a p.toPoly).coeff j
  symm
  refine (fold_sum read _ (fun y => Q.coeff 0 y * (Nat.choose y j : K) * a ^ (y-j))
    Q.val.size 0 ?_).trans ?_
  · intro p y
    simp [read, taylor_monomial, coeff_X_add_C_pow]
    ring
  · simp [read]

private theorem initial_coeff (Q : CBivariate K) (j : ℕ) :
    (initial Q).coeff j = Q.coeff 0 j := by
  rw [initial, ← CPolynomial.coeff_toPoly, initialCoefficientPolynomial,
    initialCoefficientPolynomial_coeff_fold _ _ _ _ List.nodup_range, CPolynomial.coeff_zero, zero_add]
  split
  · rfl
  · next out =>
    exact (cbivar_coeff_eq_zero_of_y_size_le _ (Nat.le_of_not_lt (mt List.mem_range.mpr out))).symm

omit [DecidableEq K] in
private theorem strip (Q : CBivariate K) :
    ∃ v : ℕ, (∀ i j, Q.stripXAdicFactor.coeff i j = Q.coeff (i + v) j) ∧
      ∀ i < v, ∀ j, Q.coeff i j = 0 := by
  cases h : Q.xAdicOrder? with
  | none =>
    have zero := cbivar_xAdicOrder?_none_eq_zero h
    refine ⟨0, ?_, by simp⟩
    intro i j
    rw [CBivariate.stripXAdicFactor, h, zero, Nat.add_zero]
    rfl
  | some v =>
    refine ⟨v, ?_, fun i hi _ => cbivar_xAdicOrder?_some_coeff_eq_zero_of_lt h hi⟩
    intro i j
    rw [CBivariate.stripXAdicFactor, h, cbivar_coeff_divXPower]

private theorem initial_ne {Q : CBivariate K} (h : Q.stripXAdicFactor ≠ 0) :
    initial Q.stripXAdicFactor ≠ 0 := by
  have hq : Q ≠ 0 := by
    rintro rfl
    exact h rfl
  intro bad
  apply initialCoefficientPolynomial_stripXAdicFactor_ne_zero hq
  apply CPolynomial.toPoly_inj.mp
  exact bad.trans CPolynomial.toPoly_zero.symm

noncomputable def width (Q : CBivariate K) : ℕ := (initial Q.stripXAdicFactor).natDegree

/-- Stripping X cannot expose a term above the multiplicity at the selected root.
The diagonal at that multiplicity already has a nonzero coefficient. -/
theorem child_width {Q : CBivariate K} (h : Q.stripXAdicFactor ≠ 0) (a : K) :
    width (transformedRothRuckensteinResidual Q.stripXAdicFactor a) ≤
      (initial Q.stripXAdicFactor).rootMultiplicity a := by
  let f := initial Q.stripXAdicFactor
  let m := f.rootMultiplicity a
  let T := substituteYRootPlusXY Q.stripXAdicFactor a
  have nz : T.coeff m m ≠ 0 := by
    unfold T
    rw [diagonal]
    change (taylor a f).coeff (f.rootMultiplicity a) ≠ 0
    rw [rootMultiplicity_eq_natTrailingDegree]
    exact coeff_natTrailingDegree_ne_zero.mpr (mt (taylor_eq_zero a f).mp (initial_ne h))
  obtain ⟨r, d, low⟩ := strip T
  obtain ⟨s, e, low'⟩ := strip T.stripXAdicFactor
  have rm : r ≤ m := Nat.le_of_not_lt (fun lt => nz (low _ lt _))
  have sm : s + r ≤ m := by
    by_contra! gt
    have empty := low' (m - r) (by omega) m
    rw [d, Nat.sub_add_cancel rm] at empty
    contradiction
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  change m < j at hj
  change (initial T.stripXAdicFactor.stripXAdicFactor).coeff j = 0
  rw [initial_coeff, e, d, Nat.zero_add]
  unfold T
  rw [shifted, ite_eq_right (show ¬ j ≤ s + r by omega)]

omit [Field K] [DecidableEq K] in
private theorem unique (xs : Array K) : xs.eraseDups.toList.Nodup := by
  have aux : ∀ (l : List K) (out : Array K), out.toList.Nodup →
      (l.foldl (fun a v => if v ∈ a then a else a.push v) out).toList.Nodup := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons x l ih =>
      intro out h
      rw [List.foldl_cons]
      apply ih
      split
      · exact h
      · next miss =>
          simp [List.nodup_append, h]
          rintro _ hx rfl
          exact miss hx
  cases xs with
  | mk l =>
    unfold Array.eraseDups
    simpa using (aux l #[] (by simp))

open CPolynomial.Roots.FiniteField in
omit [DecidableEq K] in
theorem field_unique (M : CPolynomial.Raw.MulContext K) (D : CPolynomial.Raw.ModContext K)
    (ctx : FiniteFieldContext K) (sp : LinearFactorProductSplitter K) (p : CPolynomial K) :
    (rootsInFiniteFieldWith M D ctx sp p).toList.Nodup := by
  unfold rootsInFiniteFieldWith
  split
  · simp
  split
  · simp
  split <;> exact unique _

theorem canonical_unique (p : CPolynomial KoalaBear.Field) :
    (koalaBearFieldRootContext.rootsInField p).toList.Nodup :=
  field_unique _ _ _ _ _

/-- A bound on the y-degree of every residual, and on its x-degree after t steps. -/
def Fits (Q : CBivariate K) (D L : ℕ) : Prop :=
  ∀ i j, Q.coeff i j ≠ 0 → i ≤ D ∧ j ≤ L

theorem fits_of_witness {ps : Array (K × K)} {params : GSInterpParams} {Q : CBivariate K}
    (w : ValidInterpolationWitness ps params Q) (positive : 1 < params.messageDegree) :
    Fits Q params.weightedDegreeBound (params.weightedDegreeBound / yWeight params) := by
  intro i j nonzero
  have le := (CBivariate.natWeightedDegree_le_iff_coeff Q 1 _ _).mp w.2.1 i j nonzero
  have pos : 0 < yWeight params := Nat.sub_pos_of_lt positive
  rw [Nat.le_div_iff_mul_le pos, Nat.mul_comm j]
  omega

omit [DecidableEq K] in
theorem Fits.strip_le {Q : CBivariate K} {D L : ℕ} (b : Fits Q D L) :
    Fits Q.stripXAdicFactor D L := by
  obtain ⟨v, eq, _⟩ := strip Q
  intro i j ne
  rw [eq] at ne
  have h := b _ _ ne
  omega

theorem Fits.width_le {Q : CBivariate K} {D L : ℕ} (b : Fits Q D L) : width Q ≤ L := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [initial_coeff]
  exact of_not_not fun ne => hj.not_ge (b.strip_le 0 j ne).2

abbrev child (Q : CBivariate K) (a : K) :=
  transformedRothRuckensteinResidual Q.stripXAdicFactor a

theorem Fits.next {Q : CBivariate K} {D L : ℕ} (b : Fits Q D L) (a : K) :
    Fits (child Q a) (D + L) L := by
  apply Fits.strip_le
  intro i j ne
  rw [shifted] at ne
  split at ne
  · next le =>
    by_contra! bad
    apply ne
    apply Finset.sum_eq_zero
    intro y _
    by_cases lt : y < j
    · simp [Nat.choose_eq_zero_of_lt lt]
    have z : Q.stripXAdicFactor.coeff (i-j) y = 0 := by
      by_contra nz
      have := b.strip_le _ _ nz
      omega
    rw [z, zero_mul, zero_mul]
  · contradiction

def choices (R : FieldRootContext K) (Q : CBivariate K) : List K :=
  (rootsInFieldForNonzeroEquation R (initialCoefficientPolynomial Q.stripXAdicFactor)).toList

variable {R : FieldRootContext K}

private theorem widths (uniq : ∀ p, (R.rootsInField p).toList.Nodup)
    {Q : CBivariate K} (h : Q.stripXAdicFactor ≠ 0) :
    (choices R Q).length ≤ width Q ∧
    ((choices R Q).map fun a => width (child Q a)).sum ≤ width Q := by
  have nodup : (choices R Q).Nodup := by
    unfold choices rootsInFieldForNonzeroEquation
    split
    · simp
    exact uniq _
  have bound := sum_rootMultiplicity_le_natDegree (W := initial Q.stripXAdicFactor)
    (choices R Q).toFinset
  rw [List.sum_toFinset _ nodup] at bound
  constructor
  · have one : ((choices R Q).map fun _ => (1 : ℕ)).sum = (choices R Q).length := by simp
    rw [← one]
    refine le_trans (List.sum_le_sum ?_) bound
    intro a ha
    apply (rootMultiplicity_pos (initial_ne h)).mpr
    rw [IsRoot.def, initial, ← CPolynomial.eval_toPoly]
    apply R.sound
    unfold choices rootsInFieldForNonzeroEquation at ha
    split at ha
    · simp at ha
    exact ha
  · exact le_trans (List.sum_le_sum (fun a _ => child_width h a)) bound

/-- Number of non-root recursive calls, with precisely the children and stopping rule
of `transformedRothRuckensteinRootPrefixesWithFuel`. -/
def visits (R : FieldRootContext K) : ℕ → CBivariate K → ℕ
  | 0, _ => 0
  | k + 1, Q =>
    if Q.stripXAdicFactor == 0 then 0
    else (choices R Q).length + ((choices R Q).map fun a => visits R k (child Q a)).sum

theorem visits_le (uniq : ∀ p, (R.rootsInField p).toList.Nodup)
    (k : ℕ) (Q : CBivariate K) : visits R k Q ≤ k * width Q := by
  induction k generalizing Q with
  | zero => simp [visits]
  | succ k ih =>
    rw [visits, Nat.succ_mul, Nat.add_comm (k * width Q)]
    split
    · exact Nat.zero_le _
    · next h =>
      obtain ⟨num, sons⟩ := widths uniq (mt beq_iff_eq.mpr h)
      refine Nat.add_le_add num (le_trans (List.sum_le_sum fun a _ => ih (child Q a)) ?_)
      simpa [List.sum_map_mul_left, Function.comp_def] using Nat.mul_le_mul_left k sons

private theorem flat_size {A B : Type} (xs : Array A) (f : A → Array B) :
    (xs.foldl (fun acc x => acc ++ f x) #[]).size =
      (xs.toList.map fun x => (f x).size).sum := by
  have go : ∀ (l : List A) (init : Array B),
      (l.foldl (fun acc x => acc ++ f x) init).size =
      init.size + (l.map fun x => (f x).size).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro init
      rw [List.foldl_cons, ih, Array.size_append, List.map_cons, List.sum_cons, Nat.add_assoc]
  cases xs with
  | mk l => simpa using go l #[]

theorem candidates_le (uniq : ∀ p, (R.rootsInField p).toList.Nodup)
    (fuel : ℕ) (Q : CBivariate K) (d : ℕ) (p : CPolynomial K) :
    (transformedRothRuckensteinRootPrefixesWithFuel R (fuel + 1) Q d p).size ≤ width Q := by
  induction fuel generalizing Q d p with
  | zero =>
    rw [transformedRothRuckensteinRootPrefixesWithFuel]
    split
    · exact Nat.zero_le _
    · next h =>
      rw [flat_size]
      simpa [transformedRothRuckensteinRootPrefixesWithFuel, choices] using
        (widths (Q := Q) uniq (mt beq_iff_eq.mpr h)).1
  | succ k ih =>
    rw [transformedRothRuckensteinRootPrefixesWithFuel]
    split
    · exact Nat.zero_le _
    · next h =>
      rw [flat_size]
      exact le_trans (List.sum_le_sum fun a _ =>
        ih (child Q a) (d+1) (extendPrefix p d a)) (widths uniq (mt beq_iff_eq.mpr h)).2

/-- Bounds for an actual interpolation witness. The root step examines at most
`k * L` extensions and hands at most `L` polynomials to the distance filter. -/
theorem search {ps : Array (K × K)} {params : GSInterpParams} {Q : CBivariate K}
    (uniq : ∀ p, (R.rootsInField p).toList.Nodup)
    (w : ValidInterpolationWitness ps params Q) (positive : 1 < params.messageDegree) :
    let k := params.messageDegree
    let L := params.weightedDegreeBound / yWeight params
    visits R k Q ≤ k * L ∧ (transformedRothRuckensteinRootPrefixes R Q k).size ≤ L := by
  have lim := (fits_of_witness w positive).width_le
  refine ⟨(visits_le uniq _ _).trans (Nat.mul_le_mul_left _ lim), ?_⟩
  unfold transformedRothRuckensteinRootPrefixes
  have hk : params.messageDegree = (params.messageDegree - 1) + 1 := by omega
  refine le_trans ?_ lim
  simpa only [← hk] using candidates_le uniq (params.messageDegree - 1) Q 0 default

end ZkLeanVM.Extract.Prefixes
