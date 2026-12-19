module

public import ZkLeanVM.Extract.Cost
public import ZkLeanVM.Extract.Splitting
public import ZkLeanVM.Extract.Interpolation

@[expose] public section

/-!
# Dimensions and work of the reference decoder

Here n is the number of evaluation points in one column. The direct masked profile uses a matrix with at most 32 rows and 32 columns of univariate
polynomials, followed by a full Roth–Ruckenstein search.
-/

namespace ZkLeanVM.Extract.Reference

open CompPoly CompPoly.GuruswamiSudan GuruswamiSudan ZkStatement
open ZkLeanVM.Whir ZkLeanVM.Terminal
open Decoder (K reference)
open PolynomialMatrix
set_option maxHeartbeats 900000

def parameters (r : ProfileRow) :=
  Decoder.spec (2 ^ (r.cfg.oracle 0).logHeight) (zD r.cfg 0) (certA r.certificates 0) (multiplicity r)

def points (r : ProfileRow) (ys : List EF) :=
  (Decoder.receive (r.cfg.oracle 0).logHeight ys).points

def matrix (r : ProfileRow) (ys : List EF) :=
  Interpolation.initial (points r ys) (parameters r).interp

private def small (r : ProfileRow) : Bool :=
  let n := 2 ^ (r.cfg.oracle 0).logHeight
  let k := zD r.cfg 0
  let a := certA r.certificates 0
  let m := multiplicity r
  let D := m * a - 1
  let L := D / (k-1)
  decide (m * n + D + 1 ≤ 38 * n ∧ D + k * L + 1 ≤ 32 * n)

private theorem small_ok : directRows.all small = true := by decide +kernel

private theorem capacity {r : ProfileRow} (mem : r ∈ directRows) :
    let p := (parameters r).interp
    let n := 2 ^ (r.cfg.oracle 0).logHeight
    let L := p.weightedDegreeBound / yWeight p
    1 < p.messageDegree ∧ p.messageDegree ≤ n ∧ L ≤ 31 ∧
      p.weightedDegreeBound + p.messageDegree * L + 1 ≤ 32 * n := by
  have bounds := List.all_eq_true.mp direct_row_bounds r mem
  have good := List.all_eq_true.mp direct_decoder_checked r mem
  have check := List.all_eq_true.mp small_ok r mem
  simp only [decoderChecks, small, rowBounds, decide_eq_true_eq] at good bounds check
  exact ⟨good.1, bounds.2.2.2.1, bounds.2.2.2.2.2, check.2⟩

private theorem points_size (r : ProfileRow) (ys : List EF) :
    (points r ys).size = 2 ^ (r.cfg.oracle 0).logHeight := by
  simp [points, Decoder.receive]

private theorem size_limit {r : ProfileRow} (mem : r ∈ directRows) :
    let n := 2 ^ (r.cfg.oracle 0).logHeight
    let p := (parameters r).interp
    leeOSullivanWidth p ≤ 32 ∧ Interpolation.limit n p + 1 ≤ 38 * n := by
  have check := List.all_eq_true.mp small_ok r mem
  simp only [small, decide_eq_true_eq] at check
  exact ⟨Nat.succ_le_succ (capacity mem).2.2.1, check.1⟩

/-- Width of the actual reducer and an upper bound on all cancellation steps. -/
theorem dimensions {r : ProfileRow} (mem : r ∈ directRows) (ys : List EF) :
    let p := (parameters r).interp
    let n := 2 ^ (r.cfg.oracle 0).logHeight
    let A := matrix r ys
    A.size ≤ 32 ∧ MatrixWidth A ≤ 32 ∧
      muldersStorjohannFuel A (leeOSullivanShifts p) ≤ 33^2 * (38*n) := by
  have h := Interpolation.fuel (points r ys) (parameters r).interp
  rw [points_size] at h
  obtain ⟨w, area⟩ := size_limit mem
  dsimp only
  refine ⟨?_, ?_, h.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ w) 2) area)⟩
  · rw [matrix, Interpolation.initial, LeeOSullivan.leeOSullivanBasisRows_size]
    exact w
  · rw [matrix, Interpolation.initial, leeOSullivanBasisRows,
      LeeOSullivan.leeOSullivanBasisRowsWithRG_width]
    exact w

/-- All intermediate matrices, even when interpolation fails. -/
theorem workspace {r : ProfileRow} (mem : r ∈ directRows) (ys : List EF) (steps : ℕ) :
    let p := (parameters r).interp
    let n := 2 ^ (r.cfg.oracle 0).logHeight
    let A := muldersStorjohannReduceWithFuelFast steps (matrix r ys) (leeOSullivanShifts p)
    A.size ≤ 32 ∧ ∀ i < A.size, (A.getD i #[]).size ≤ 32 ∧
      ∀ j < (A.getD i #[]).size, (rowGet (A.getD i #[]) j).val.size ≤ 38*n := by
  obtain ⟨w, area⟩ := size_limit mem
  obtain ⟨len, width, wf, deg⟩ := Interpolation.stages (points r ys) (parameters r).interp steps
  rw [points_size] at deg
  intro p n A
  refine ⟨len.le.trans w, fun i hi => ⟨?_, ?_⟩⟩
  · exact (matrix_getD_size_of_wellFormed wf hi).le.trans (width.le.trans w)
  · intro j hj
    by_cases z : rowGet (A.getD i #[]) j = 0
    · rw [z]
      exact Nat.zero_le _
    have le := deg i hi j hj z
    rw [cpoly_size_eq_natDegree_succ_of_ne_zero z]
    exact (Nat.succ_le_succ (le_trans (Nat.le_add_right _ _) le)).trans area

private theorem length_of_support {F : Type} [Semiring F] [BEq F] [LawfulBEq F] [Nontrivial F]
    {p : CPolynomial F} {D : ℕ} (h : ∀ i, p.coeff i ≠ 0 → i ≤ D) :
    p.val.size ≤ D + 1 := by
  by_cases z : p = 0
  · rw [z]
    exact Nat.zero_le _
  rw [cpoly_size_eq_natDegree_succ_of_ne_zero z]
  exact Nat.succ_le_succ (h _ (cpoly_coeff_natDegree_ne_zero_of_ne_zero z))

private theorem storage {Q : CBivariate K} {D L : ℕ} (h : Prefixes.Fits Q D L) :
    Q.val.size ≤ L + 1 ∧ ∀ j, (Q.val.coeff j).val.size ≤ D + 1 := by
  constructor
  · apply length_of_support (p := (Q : CPolynomial (CPolynomial K)))
    intro j ne
    by_contra! lt
    apply ne
    apply CPolynomial.eq_iff_coeff.mpr
    intro i
    rw [CPolynomial.coeff_zero, ← CBivariate.coeff_eq_coeff_coeff]
    exact of_not_not fun nz => lt.not_ge (h i j nz).2
  · intro j
    exact length_of_support fun i ne => (h i j ne).1

private theorem path {Q : CBivariate K} {D L : ℕ}
    (fit : Prefixes.Fits Q D L) (branch : List K) :
    Prefixes.Fits (branch.foldl Prefixes.child Q) (D + branch.length * L) L := by
  induction branch generalizing D Q with
  | nil => simpa using fit
  | cons a rest ih =>
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul,
      show D + (rest.length * L + L) = D + L + rest.length * L by omega]
    exact ih (fit.next a)

/-- The same root finder handles masked and plain columns. This bound includes
the branches that never produce a candidate and the finite-field splitter. -/
def SearchBound (ps : Array (K × K)) (p : GSInterpParams) (n limit space : ℕ) : Prop :=
  ∀ {Q : CBivariate K}, koalaBearLeeDirectInterpContext.interpolate ps p = some Q →
    let k := p.messageDegree
    (Prefixes.visits koalaBearFieldRootContext k Q ≤ n * limit ∧
      (transformedRothRuckensteinRootPrefixes koalaBearFieldRootContext Q k).size ≤ limit) ∧
    ∀ (branch : List K), branch.length ≤ k →
    let B := branch.foldl Prefixes.child Q
    let P := initialCoefficientPolynomial B.stripXAdicFactor
    B.val.size ≤ limit + 1 ∧ (∀ j, (B.val.coeff j).val.size ≤ space) ∧
    P.toPoly.natDegree ≤ limit ∧
    (P ≠ 0 →
      Splitting.nodes CPolynomial.Raw.MulContext.naive CPolynomial.Raw.ModContext.naive
        24 1 KoalaBear.primitiveRoot (Splitting.live P) ≤ 25 * limit ∧
      (koalaBearSmoothCyclicRootContext.splitLinearFactorsWith
        CPolynomial.Raw.MulContext.naive CPolynomial.Raw.ModContext.naive
        (CPolynomial.Roots.FiniteField.finiteFieldRootProduct koalaBearFiniteFieldContext P)).size ≤
          1 + 127 * limit)

theorem search_bound (ps : Array (K × K)) {p : GSInterpParams} {n limit space : ℕ}
    (positive : 1 < p.messageDegree) (k : p.messageDegree ≤ n)
    (lim : p.weightedDegreeBound / yWeight p ≤ limit)
    (area : p.weightedDegreeBound + p.messageDegree * (p.weightedDegreeBound / yWeight p) + 1 ≤ space) :
    SearchBound ps p n limit space := by
  intro Q hit
  obtain ⟨calls, len⟩ := Prefixes.search Prefixes.canonical_unique
    (koalaBearLeeDirectInterpContext.sound _ _ _ hit) positive
  refine ⟨⟨calls.trans (Nat.mul_le_mul k lim), len.trans lim⟩, ?_⟩
  intro branch depth
  have fit := path (Prefixes.fits_of_witness (koalaBearLeeDirectInterpContext.sound _ _ _ hit) positive) branch
  obtain ⟨y, x⟩ := storage fit
  have deg := fit.width_le.trans lim
  refine ⟨y.trans (Nat.succ_le_succ lim), fun j => (x j).trans ?_, deg, ?_⟩
  · exact le_trans (Nat.succ_le_succ (Nat.add_le_add_left (Nat.mul_le_mul_right _ depth) _)) area
  · intro nz
    obtain ⟨num, len⟩ := Splitting.field_work nz
    exact ⟨num.trans (Nat.mul_le_mul_left 25 deg), len.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 127 deg) 1)⟩

private theorem direct_search {r : ProfileRow} (mem : r ∈ directRows) (ys : List EF) :
    let n := 2 ^ (r.cfg.oracle 0).logHeight
    SearchBound (points r ys) (parameters r).interp n 31 (32 * n) := by
  obtain ⟨positive, k, lim, area⟩ := capacity mem
  exact search_bound _ positive k lim area

theorem search {r : ProfileRow} (mem : r ∈ directRows) (ys : List EF)
    {Q : CBivariate K}
    (hit : koalaBearLeeDirectInterpContext.interpolate (points r ys) (parameters r).interp = some Q) :
    let n := 2 ^ (r.cfg.oracle 0).logHeight
    let k := (parameters r).interp.messageDegree
    Prefixes.visits koalaBearFieldRootContext k Q ≤ n * 31 ∧
      (transformedRothRuckensteinRootPrefixes koalaBearFieldRootContext Q k).size ≤ 31 :=
  (direct_search mem ys hit).1

/-- Before deduplication. Every word, including a dishonest one, has this bound. -/
theorem candidate_count {r : ProfileRow} (mem : r ∈ directRows) (ys : List EF) :
    (decodeWithParams reference (parameters r)
      (Decoder.receive (r.cfg.oracle 0).logHeight ys)).size ≤ 31 := by
  change (gsFilteredCore (points r ys) koalaBearLeeDirectInterpContext koalaBearRothRootContext
    (parameters r).interp (parameters r).radius).size ≤ 31
  refine Array.size_filter_le.trans ?_
  unfold gsCore
  split
  · exact Nat.zero_le _
  · next Q hit =>
    exact Array.size_filter_le.trans (search mem ys hit).2

/-- Even a prefix that does not extend to a root has bounded coefficient arrays.
The bounds include the operands of the field solver before the array filters. -/
theorem residual {r : ProfileRow} (mem : r ∈ directRows) (ys : List EF)
    {Q : CBivariate K}
    (hit : koalaBearLeeDirectInterpContext.interpolate (points r ys) (parameters r).interp = some Q)
    (branch : List K) (depth : branch.length ≤ (parameters r).interp.messageDegree) :
    let n := 2 ^ (r.cfg.oracle 0).logHeight
    let B := branch.foldl Prefixes.child Q
    let P := initialCoefficientPolynomial B.stripXAdicFactor
    B.val.size ≤ 32 ∧ (∀ j, (B.val.coeff j).val.size ≤ 32 * n) ∧
    P.toPoly.natDegree ≤ 31 ∧
    (P ≠ 0 →
      Splitting.nodes CPolynomial.Raw.MulContext.naive CPolynomial.Raw.ModContext.naive
        24 1 KoalaBear.primitiveRoot (Splitting.live P) ≤ 775 ∧
      (koalaBearSmoothCyclicRootContext.splitLinearFactorsWith
        CPolynomial.Raw.MulContext.naive CPolynomial.Raw.ModContext.naive
        (CPolynomial.Roots.FiniteField.finiteFieldRootProduct koalaBearFiniteFieldContext P)).size ≤
          3938) :=
  (direct_search mem ys hit).2 branch depth

end ZkLeanVM.Extract.Reference
