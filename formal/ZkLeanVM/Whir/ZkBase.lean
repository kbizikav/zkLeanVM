module

public import ZkLeanVM.Whir.ZkSwitch
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# The base case of the hiding opening, without the transcript

At the base case every secret is read blinded: the message plus `γ` times the last oracle's, and
each mask's reveal, a blinding polynomial plus `γ` times the mask.

* The reveals are checked through one combination of them, with a challenge's powers
  (`lincomb`, `ofCoeffs_combined`): but for few challenges, the combination is right at an index
  only where every reveal is (`comb_bad`).
* The message sent is a table (`unInv_ofCoeffs`), and but for one `γ` the claim on it is false,
  if the relation fails of the last oracle's message and the masks (`base_gamma`, `base_claim`).
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Air Polynomial

/-! ## A combination of columns -/

/-- A combination of polynomials. -/
noncomputable def lincomb : List EF → List EF[X] → EF[X]
  | c :: co, p :: ps => C c * p + lincomb co ps
  | _, _ => 0

theorem eval_lincomb (x : EF) : ∀ (co : List EF) (ps : List EF[X]),
    (lincomb co ps).eval x = Verifier.dotProduct co (colLeaf ps x)
  | [], _ => by simp [lincomb, dotProduct_nil_left]
  | _ :: _, [] => by simp [lincomb, colLeaf, dotProduct_nil_right]
  | c :: co, p :: ps => by
    rw [lincomb, eval_add, eval_mul, eval_C, eval_lincomb x co ps]
    simp only [colLeaf, List.map_cons, dotProduct_cons]

theorem coeff_lincomb (i : ℕ) : ∀ (co : List EF) (ps : List EF[X]),
    (lincomb co ps).coeff i = Verifier.dotProduct co (ps.map (·.coeff i))
  | [], _ => by simp [lincomb, dotProduct_nil_left]
  | _ :: _, [] => by simp [lincomb, dotProduct_nil_right]
  | c :: co, p :: ps => by
    rw [lincomb, coeff_add, coeff_C_mul, coeff_lincomb i co ps]
    simp only [List.map_cons, dotProduct_cons]

theorem dotProduct_zeros {α : Type} : ∀ (co : List EF) (l : List α),
    Verifier.dotProduct co (l.map fun _ => 0) = 0
  | [], _ => dotProduct_nil_left _
  | _ :: _, [] => dotProduct_nil_right _
  | c :: co, a :: l => by
    rw [List.map_cons, dotProduct_cons, dotProduct_zeros co l]
    ring

theorem le_foldl_max : ∀ (l : List ℕ) (init : ℕ),
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init
  | [], init => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, init => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max init a)
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

/-- **The combination the verifier makes of the reveals**, coefficient by coefficient, is the
combination of their polynomials. -/
theorem ofCoeffs_combined (co : List EF) (rvs : List (List EF)) :
    ofCoeffs ((List.range ((rvs.map List.length).foldl max 0)).map fun i =>
        Verifier.dotProduct co (rvs.map (·.getD i 0)))
      = lincomb co (rvs.map ofCoeffs) := by
  ext i
  rw [coeff_ofCoeffs, coeff_lincomb, List.map_map]
  have hco : (rvs.map ((·.coeff i) ∘ ofCoeffs)) = rvs.map (·.getD i 0) :=
    List.map_congr_left fun rv _ => coeff_ofCoeffs rv i
  rw [hco]
  by_cases hi : i < (rvs.map List.length).foldl max 0
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hz : rvs.map (·.getD i 0) = rvs.map fun _ => (0 : EF) :=
      List.map_congr_left fun rv hrv => by
        have := (le_foldl_max (rvs.map List.length) 0).2 rv.length (List.mem_map_of_mem hrv)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
    rw [hz, dotProduct_zeros, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega)]
    rfl

/-- **The combination's challenge.** But for the indices times the columns less one, the
combination of the columns is the combination of a tree's row only where the row is the
columns'. -/
theorem comb_bad (N : ℕ) (xs : ℕ → EF) (u : ℕ → List EF) (cols : List EF[X])
    (hu : ∀ j < N, (u j).length = cols.length) :
    ∃ S : Finset EF, S.card ≤ N * (cols.length - 1) ∧ ∀ c ∉ S, ∀ j < N,
      (lincomb (powers c cols.length) cols).eval (xs j)
          = Verifier.dotProduct (powers c cols.length) (u j) →
        j ∈ CAgr N xs u cols := by
  classical
  obtain ⟨S, hS, hbad⟩ := exists_bad_all (List.range N) (cols.length - 1)
    (fun j c => (lincomb (powers c cols.length) cols).eval (xs j)
        = Verifier.dotProduct (powers c cols.length) (u j) → u j = colLeaf cols (xs j))
    fun j hj => by
      have hj' := List.mem_range.mp hj
      by_cases he : u j = colLeaf cols (xs j)
      · exact ⟨∅, by simp, fun _ _ _ => he⟩
      · refine ⟨coeffsBad (colLeaf cols (xs j)) (u j),
          card_coeffsBad_le (by rw [length_colLeaf]; omega) (by rw [hu j hj']; omega),
          fun c hc e => absurd ?_ (evalUnivariate_ne (by rw [length_colLeaf, hu j hj'])
            (Ne.symm he) hc)⟩
        rw [eval_lincomb, dotProduct_powers _ _ _ (by rw [length_colLeaf]),
          dotProduct_powers _ _ _ (hu j hj').le] at e
        exact e
  rw [List.length_range] at hS
  exact ⟨S, hS, fun c hc j hj e => mem_CAgr.mpr ⟨hj, hbad c hc j (List.mem_range.mpr hj) e⟩⟩

/-! ## The message sent -/

/-- **The table of a list of coefficients**: of its first `2^m`. -/
theorem unInv_ofCoeffs {m : ℕ} (hm : 2 ^ m ≤ Fintype.card EF) (c : List EF)
    (hc : 2 ^ m ≤ c.length) : unInv m (ofCoeffs c) = evalsOf m (c.take (2 ^ m)) := by
  have hl : (c.take (2 ^ m)).length = 2 ^ m := by rw [List.length_take]; omega
  have hpos := Nat.two_pow_pos m
  rw [unInv_congr m (q := ofCoeffs (c.take (2 ^ m))) fun i hi => by
    rw [coeff_ofCoeffs, coeff_ofCoeffs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hi]]
  have h : ofCoeffs (c.take (2 ^ m)) = uni m (evalsOf m (c.take (2 ^ m))) := by
    refine eq_of_degree_sub_lt_of_eval_finset_eq Finset.univ ?_ fun x _ => ?_
    · refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt degree_le_natDegree ?_
        have := natDegree_ofCoeffs_le (coeffs := c.take (2 ^ m)) (d := 2 ^ m - 1) (by omega)
        rw [Finset.card_univ]
        exact_mod_cast (show (ofCoeffs (c.take (2 ^ m))).natDegree < Fintype.card EF by omega)
      · rw [Finset.card_univ]
        exact lt_of_lt_of_le (degree_uni_lt m _) (by exact_mod_cast hm)
    · rw [eval_ofCoeffs, eval_uni m _ x (length_evalsOf _ _), evalML_evalsOf_expand m _ x hl]
  rw [h, unInv_uni m _ (length_evalsOf _ _)]

theorem cubeSum_unInv_lin (m : ℕ) (W : List EF → EF) (F q : EF[X]) (γ : EF) :
    (cubeSum m fun y => W y * evalMultilinearByEvals (unInv m (F + C γ * q)) y)
      = (cubeSum m fun y => W y * evalMultilinearByEvals (unInv m F) y)
        + γ * cubeSum m fun y => W y * evalMultilinearByEvals (unInv m q) y := by
  rw [← cubeSum_mul_left, ← cubeSum_add]
  refine cubeSum_congr fun y _ _ => ?_
  have e : F + C γ * q = C 1 * F + C γ * q := by simp
  rw [e, unInv_lin, evalML_zipWith 1 γ y _ _ (by rw [length_unInv, length_unInv])]
  ring

/-- **The base case's `γ`.** If the relation fails of the last oracle's folded message and the
masks, then but for one `γ` the claim on the message sent is false, whatever the blinding
polynomials. -/
theorem base_gamma {m : ℕ} {rel : Relation} {q : EF[X]} {ξ : List EF[X]} (F : EF[X])
    (B : List EF[X]) (blindClaim : EF) (hno : ¬ RelAt m rel (colTable m [q]) ξ) :
    ∃ S : Finset EF, S.card ≤ 1 ∧ ∀ γ ∉ S,
      blindClaim + γ * rel.target - (mdot B rel.masks + γ * mdot ξ rel.masks)
        ≠ cubeSum m fun y => tW rel.terms (rel.challenges ++ y)
          * evalMultilinearByEvals (unInv m (F + C γ * q)) y := by
  classical
  set SF := cubeSum m fun y => tW rel.terms (rel.challenges ++ y)
    * evalMultilinearByEvals (unInv m F) y with hSF
  set Sq := cubeSum m fun y => tW rel.terms (rel.challenges ++ y)
    * evalMultilinearByEvals (unInv m q) y with hSq
  have hd : rel.target - mdot ξ rel.masks - Sq ≠ 0 := fun e => hno (by
    unfold RelAt
    rw [colTable_singleton, ← hSq]
    linear_combination -e)
  refine ⟨{-(blindClaim - mdot B rel.masks - SF) / (rel.target - mdot ξ rel.masks - Sq)},
    by simp, fun γ hγ e => hγ ?_⟩
  rw [cubeSum_unInv_lin, ← hSF, ← hSq] at e
  rw [Finset.mem_singleton, eq_div_iff hd]
  linear_combination e

/-- **The claim on the message sent**, as the verifier computes it from the reveals. -/
theorem base_claim {m : ℕ} (hm : 2 ^ m ≤ Fintype.card EF) {rel : Relation} {FM : List EF}
    (hFM : 2 ^ m ≤ FM.length) {F q : EF[X]} {γ : EF} (hF : ofCoeffs FM = F + C γ * q)
    {reveals : List (List EF)} {B ξ : List EF[X]} (hB : B.length = ξ.length)
    (hrv : reveals.map ofCoeffs = List.zipWith (fun p q => p + C γ * q) B ξ)
    (hlen : List.Forall₂ (fun (rv u : List EF) => u.length ≤ rv.length) reveals rel.masks)
    (blindClaim : EF)
    (hne : blindClaim + γ * rel.target - (mdot B rel.masks + γ * mdot ξ rel.masks)
      ≠ cubeSum m fun y => tW rel.terms (rel.challenges ++ y)
        * evalMultilinearByEvals (unInv m (F + C γ * q)) y) :
    (reveals.zip rel.masks).foldl
        (fun claim (x : List EF × List EF) => claim - Verifier.dotProduct x.1 x.2)
        (blindClaim + γ * rel.target)
      ≠ cubeSum m fun y => tW rel.terms (rel.challenges ++ y)
        * evalMultilinearByEvals (evalsOf m (FM.take (2 ^ m))) y := by
  rw [foldl_reveals _ _ _ hlen, hrv, mdot_lin γ B ξ _ hB, ← unInv_ofCoeffs hm FM hFM, hF]
  exact hne

end ZkLeanVM.Whir
