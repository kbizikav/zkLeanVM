module

public import ZkLeanVM.Extract.Decoder

@[expose] public section

/-!
# Lee–O’Sullivan interpolation bounds

The reference decoder uses a small matrix of polynomials. The dimension depends
on the Y-degree alone. The degree bound below applies after every cancellation,
including the intermediate states of a reduction that fails to produce a candidate.
-/

namespace ZkLeanVM.Extract.Interpolation

open CompPoly CompPoly.GuruswamiSudan CompPoly.GuruswamiSudan.LeeOSullivan
open PolynomialMatrix Polynomial
open Decoder (K)
open ApproximantBasis (linearFactor_toPoly_eq)

set_option maxHeartbeats 600000

private theorem vanishing (xs : Array K) :
    (CPolynomial.vanishingPolynomialArray xs).toPoly.natDegree ≤ xs.size := by
  rw [CPolynomial.vanishingPolynomialArray, ← Array.foldl_toList, ← Array.length_toList]
  suffices ∀ (l : List K) (acc : CPolynomial K),
      (l.foldl (fun a x => a * CPolynomial.linearFactor x) acc).toPoly.natDegree ≤
        acc.toPoly.natDegree + l.length by
    simpa using this xs.toList 1
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro acc
    refine le_trans (ih _) ?_
    rw [CPolynomial.toPoly_mul, linearFactor_toPoly_eq, List.length_cons]
    have h := natDegree_mul_le (p := acc.toPoly) (q := X - C x)
    rw [natDegree_X_sub_C] at h
    omega

private theorem interpolant (E : CPolynomial.BatchEvalContext K)
    (G : CPolynomial K) (pts : Array (K × K)) :
    (CPolynomial.interpolateCoefficientFormWithVanishing E G pts).toPoly.natDegree ≤
      G.toPoly.natDegree := by
  have term (x : K × K) (d : K) :
      (CPolynomial.interpolationTermWithVanishing G x d).toPoly.natDegree ≤ G.toPoly.natDegree := by
    have hm : (CPolynomial.linearFactor x.1).monic = true := by
      rw [CPolynomial.monic_toPoly_iff, linearFactor_toPoly_eq]
      exact monic_X_sub_C _
    rw [CPolynomial.interpolationTermWithVanishing, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
      CPolynomial.divByLinearFactor_eq_divByMonic,
      CPolynomial.divByMonic_toPoly_eq_divByMonic G _ hm, linearFactor_toPoly_eq]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add, natDegree_divByMonic _ (monic_X_sub_C _)]
    exact Nat.sub_le _ _
  suffices ∀ (l : List ℕ) (acc : CPolynomial K) (f : ℕ → K × K) (g : ℕ → K),
      acc.toPoly.natDegree ≤ G.toPoly.natDegree →
      (l.foldl (fun a i => a + CPolynomial.interpolationTermWithVanishing G (f i) (g i))
        acc).toPoly.natDegree ≤ G.toPoly.natDegree by
    unfold CPolynomial.interpolateCoefficientFormWithVanishing
    exact this _ _ (fun i => pts.getD i (0, 0))
      (fun i => (E.evalBatchWith G.derivative (pts.map Prod.fst)).getD i 0) (by simp)
  intro l
  induction l with
  | nil => exact fun _ _ _ h => h
  | cons x l ih =>
    intro acc f g h
    apply ih _ f g
    rw [CPolynomial.toPoly_add]
    exact natDegree_add_le _ _ |>.trans (max_le h (term _ _))

private def Degree (Q : CBivariate K) (d : ℕ) :=
  ∀ j, (Q.toPoly.coeff j).natDegree ≤ d

private theorem Degree.mul {P Q : CBivariate K} {d e : ℕ} (p : Degree P d) (q : Degree Q e) :
    Degree (P * Q) (d + e) := by
  intro j
  rw [CBivariate.toPoly_mul, coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (p _) (q _))

private theorem Degree.pow {P : CBivariate K} {d : ℕ} (p : Degree P d) (m : ℕ) :
    Degree (P^m) (m*d) := by
  induction m with
  | zero =>
    intro j
    rw [pow_zero, CBivariate.toPoly_one, coeff_one]
    split <;> simp
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul p

private theorem outer (f : CBivariate K) (j : ℕ) :
    f.toPoly.coeff j = (CPolynomial.coeff f j).toPoly := by
  ext i
  rw [CBivariate.coeff_toPoly, CBivariate.coeff_eq_coeff_coeff, CPolynomial.toPoly_coeff]

private theorem basis {R G : CPolynomial K} {n : ℕ} (hr : R.toPoly.natDegree ≤ n)
    (hg : G.toPoly.natDegree ≤ n) (p : GSInterpParams) (i : ℕ) :
    Degree (leeOSullivanBasisPolynomial R G p i) (p.multiplicity * n) := by
  have y : Degree CBivariate.Y 0 := by
    intro j
    rw [CBivariate.Y_toPoly, coeff_X]
    split <;> simp
  have r : Degree (CBivariate.linearYDivisor R) n := by
    intro j
    rw [outer, CPolynomial.coeff_toPoly, CBivariate.linearYDivisor_toPoly,
      coeff_sub, coeff_X, coeff_C, CPolynomial.toPoly_sub]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · split <;> simp
    · split <;> simp [hr]
  have g : Degree (CBivariate.ofYConstant G) n := by
    intro j
    rw [outer, CBivariate.ofYConstant]
    erw [CPolynomial.coeff_C]
    split <;> simp [hg]
  let t := leeOSullivanT p i
  have add : t + (p.multiplicity - t) = p.multiplicity := Nat.add_sub_of_le (min_le_right _ _)
  have h := ((y.pow (i-t)).mul (r.pow t)).mul (g.pow (p.multiplicity-t))
  rw [Nat.mul_zero, zero_add, ← Nat.add_mul, add] at h
  exact h

/-- Bound every nonzero matrix entry, with its original column shift. -/
def Bounded (M : PolynomialMatrix K) (s : Array ℕ) (b : ℕ) : Prop :=
  ∀ i < M.size, ∀ j < (M.getD i #[]).size,
    let a := rowGet (M.getD i #[]) j
    a ≠ 0 → a.natDegree + s.getD j 0 ≤ b

def initial (pts : Array (K × K)) (p : GSInterpParams) :=
  leeOSullivanBasisRows CPolynomial.VanishingPolynomialContext.direct
    (CPolynomial.BatchEvalContext.horner K) pts p

def limit (n : ℕ) (p : GSInterpParams) := p.multiplicity * n + p.weightedDegreeBound

private theorem initial_bounded (pts : Array (K × K)) (p : GSInterpParams) :
    Bounded (initial pts p) (leeOSullivanShifts p) (limit pts.size p) := by
  let G := CPolynomial.vanishingPolynomialArray (pts.map Prod.fst)
  let R := CPolynomial.interpolateCoefficientFormWithVanishing
    (CPolynomial.BatchEvalContext.horner K) G pts
  have hg : G.toPoly.natDegree ≤ pts.size := by
    simpa [G] using vanishing (pts.map Prod.fst)
  have hr : R.toPoly.natDegree ≤ pts.size := (interpolant _ G pts).trans hg
  intro i hi j hj
  rw [initial, matrix_getD_size_of_wellFormed (leeOSullivanBasisRows_wellFormed _ _ _ _) hi,
    leeOSullivanBasisRows, leeOSullivanBasisRowsWithRG_width] at hj
  rw [initial, leeOSullivanBasisRows_size] at hi
  intro a _
  have eq : a = CPolynomial.coeff (leeOSullivanBasisPolynomial R G p i) j :=
    rowGet_leeOSullivanBasisRowsWithRG_getD R G p hi hj
  rw [eq, CPolynomial.natDegree_toPoly, ← outer, leeOSullivanShifts,
    CBivariate.weightedDegreeShift, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  exact Nat.add_le_add (basis hr hg p i j)
    ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj)).trans (Nat.div_mul_le_self _ _))

variable {M : PolynomialMatrix K} {s : Array ℕ} {b : ℕ}

private theorem Bounded.fuel (h : Bounded M s b) :
    muldersStorjohannFuel M s ≤ (M.size + 1) * (MatrixWidth M + 1) * (b + 1) := by
  suffices (matrixShiftedDegree? M s).getD 0 ≤ b from
    Nat.mul_le_mul_left _ (Nat.succ_le_succ this)
  let step := fun (acc : Option ℕ) (i : ℕ) =>
    match rowShiftedDegree? (M.getD i #[]) s with
    | none => acc
    | some d => maxOption acc d
  suffices ∀ l : List ℕ, (∀ i ∈ l, i < M.size) → ∀ a : Option ℕ, a.getD 0 ≤ b →
      (l.foldl step a).getD 0 ≤ b from
    this _ (fun _ mem => List.mem_range.mp mem) none (Nat.zero_le _)
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons i l ih =>
    intro valid a le
    apply ih (fun j hj => valid j (List.mem_cons_of_mem i hj))
    unfold step
    split
    · exact le
    next d eq =>
      have hd := rowShiftedDegree?_le_of_entry_bound (h i (valid i (by simp))) eq
      cases a with
      | none => exact hd
      | some _ => exact max_le le hd

private theorem Bounded.cancel {i j : ℕ} {t r : ShiftedLeadingTerm K}
    (h : Bounded M s b) (wf : WellFormed M) (hi : i < M.size) (hj : j < M.size)
    (ht : rowShiftedLeadingTerm? (M.getD i #[]) s = some t)
    (hr : rowShiftedLeadingTerm? (M.getD j #[]) s = some r)
    (pos : t.position = r.position) (le : r.shiftedDegree ≤ t.shiftedDegree) :
    Bounded (replaceRow M i (cancelShiftedLeadingTerm (M.getD i #[]) (M.getD j #[]) s)) s b := by
  have size : (M.getD j #[]).size = (M.getD i #[]).size := by
    rw [matrix_getD_size_of_wellFormed wf hi, matrix_getD_size_of_wellFormed wf hj]
  intro k hk
  rw [replaceRow_size] at hk
  by_cases eq : k = i
  · subst k
    have same (row : PolynomialRow K) : (replaceRow M i row).getD i #[] = row := by
      simp [replaceRow, Array.getD_eq_getD_getElem?, hi]
    rw [same]
    intro a ha
    rw [cancelShiftedLeadingTerm_size size] at ha
    exact fun nz => (cancelShiftedLeadingTerm_entry_bound ht hr pos le size ha nz).trans
      (rowShiftedDegree?_le_of_entry_bound (h i hi) (rowShiftedLeadingTerm?_some_data ht).1)
  · simpa [replaceRow, Array.getD_eq_getD_getElem?, eq, Ne.symm eq] using h k hk

private theorem Bounded.step {i j : ℕ} (h : Bounded M s b) (wf : WellFormed M)
    (conf : shiftedLeadingConflict? M s = some (i, j)) :
    Bounded (muldersStorjohannStep M s i j) s b := by
  obtain ⟨hi, hj, _⟩ := shiftedLeadingConflict?_some_bounds conf
  obtain ⟨_, pi, pj⟩ := shiftedLeadingConflict?_some_valid conf
  obtain ⟨u, hu, pu⟩ := rowShiftedLeadingTerm?_some_of_position pi
  obtain ⟨v, hv, pv⟩ := rowShiftedLeadingTerm?_some_of_position pj
  unfold muldersStorjohannStep
  dsimp only
  rw [(rowShiftedLeadingTerm?_some_data hu).1, (rowShiftedLeadingTerm?_some_data hv).1]
  change Bounded (if u.shiftedDegree ≤ v.shiftedDegree then
      replaceRow M j (cancelShiftedLeadingTerm (M.getD j #[]) (M.getD i #[]) s)
    else replaceRow M i (cancelShiftedLeadingTerm (M.getD i #[]) (M.getD j #[]) s)) s b
  by_cases lt : u.shiftedDegree ≤ v.shiftedDegree
  · rw [ite_eq_left lt]
    exact h.cancel wf hj hi hv hu (pv.trans pu.symm) lt
  · rw [ite_eq_right lt]
    exact h.cancel wf hi hj hu hv (pu.trans pv.symm) (le_of_not_ge lt)

private theorem Bounded.reduce (h : Bounded M s b) (wf : WellFormed M) (fuel : ℕ) :
    let A := muldersStorjohannReduceWithFuelFast fuel M s
    A.size = M.size ∧ MatrixWidth A = MatrixWidth M ∧ WellFormed A ∧ Bounded A s b := by
  rw [muldersStorjohannReduceWithFuelFast_eq]
  induction fuel generalizing M with
  | zero => exact ⟨rfl, rfl, wf, h⟩
  | succ fuel ih =>
    rw [muldersStorjohannReduceWithFuel]
    split
    · exact ⟨rfl, rfl, wf, h⟩
    next i j hit =>
      have shape := muldersStorjohannStep_shape_preserved (i := i) (j := j) s wf
      obtain ⟨len, width, ok, deg⟩ := ih (h.step wf hit) (muldersStorjohannStep_wellFormed s wf)
      exact ⟨len.trans (congrArg (·.rows) shape), width.trans (congrArg (·.width) shape), ok, deg⟩

theorem fuel (pts : Array (K × K)) (p : GSInterpParams) :
    muldersStorjohannFuel (initial pts p) (leeOSullivanShifts p) ≤
      (leeOSullivanWidth p + 1)^2 * (limit pts.size p + 1) := by
  have h := (initial_bounded pts p).fuel
  rw [initial, leeOSullivanBasisRows_size, leeOSullivanBasisRows,
    leeOSullivanBasisRowsWithRG_width] at h
  rw [sq]
  exact h

/-- Arbitrarily stopping the actual reducer bounds every intermediate matrix. -/
theorem stages (pts : Array (K × K)) (p : GSInterpParams) (steps : ℕ) :
    let s := leeOSullivanShifts p
    let A := muldersStorjohannReduceWithFuelFast steps (initial pts p) s
    A.size = leeOSullivanWidth p ∧ MatrixWidth A = leeOSullivanWidth p ∧
      WellFormed A ∧ Bounded A s (limit pts.size p) := by
  have h := (initial_bounded pts p).reduce (leeOSullivanBasisRows_wellFormed _ _ _ _) steps
  rw [initial, leeOSullivanBasisRows_size, leeOSullivanBasisRows,
    leeOSullivanBasisRowsWithRG_width] at h
  exact h

end ZkLeanVM.Extract.Interpolation
