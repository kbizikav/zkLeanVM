module

public import ZkLeanVM.Poly
public import ZkLeanVM.Logup.Numerator

@[expose] public section

/-!
# A bus of tuples, its challenges drawn `gamma` then `beta`

Fraction `i` of a bus is `num i / (gamma - fp_beta (tup i))`: `tup i` a tuple, a table of
`2^k` values, `fp_beta` its multilinear extension at `beta` (the verifier's `fingerPrint`). The
verifier draws `gamma` first, then the `k` coordinates of `beta`; the tuples and the numerators
are fixed before both.

If the fractions add up to zero, no denominator is zero and no challenge is bad, the bus is
balanced: for every tuple, the numerators of the fractions with that tuple add up to zero
(`bus_balanced`). For an unbalanced bus of `n` fractions, `n^2` less than the field's size, fewer
than `n` values of `gamma` are bad (`card_busGammaBad_le`), and fewer than `n` values of each
coordinate of `beta`, what precedes it not being bad (`card_busBetaBad_le`).

`gamma` is bad when the numerator over the common denominator vanishes for every `beta`; a
coordinate of `beta` is bad when it vanishes for every value of the coordinates that follow.
-/

namespace ZkLeanVM.Logup

open ZkStatement ZkStatement.Verifier Polynomial Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The numerator of the sum of the fractions over their common denominator. -/
def busSum (num : ι → EF) (tup : ι → List EF) (gamma : EF) (beta : List EF) : EF :=
  ∑ i, num i * ∏ j ∈ univ.erase i, (gamma - evalMultilinearByEvals (tup j) beta)

/-- If the fractions add up to zero and no denominator is zero, the numerator is zero. -/
theorem busSum_eq_zero {num : ι → EF} {tup : ι → List EF} {gamma : EF} {beta : List EF}
    (hden : ∀ i, gamma - evalMultilinearByEvals (tup i) beta ≠ 0)
    (hsum : ∑ i, num i * (gamma - evalMultilinearByEvals (tup i) beta)⁻¹ = 0) :
    busSum num tup gamma beta = 0 := by
  have h : busSum num tup gamma beta
      = (∑ i, num i * (gamma - evalMultilinearByEvals (tup i) beta)⁻¹)
        * ∏ j, (gamma - evalMultilinearByEvals (tup j) beta) := by
    rw [busSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
    field_simp [hden i]
  rw [h, hsum, zero_mul]

open scoped Classical in
/-- The bad values of `gamma`, `k` the number of coordinates of `beta`. -/
noncomputable def busGammaBad (num : ι → EF) (tup : ι → List EF) (k : ℕ) : Finset EF :=
  univ.filter fun gamma => ∀ beta : List EF, beta.length = k → busSum num tup gamma beta = 0

open scoped Classical in
/-- The bad values of a coordinate of `beta`, `pre` the coordinates before it and `k` the number
of those after. -/
noncomputable def busBetaBad (num : ι → EF) (tup : ι → List EF) (gamma : EF) (pre : List EF)
    (k : ℕ) : Finset EF :=
  univ.filter fun c => ∀ suf : List EF, suf.length = k →
    busSum num tup gamma (pre ++ c :: suf) = 0

/-- No coordinate of `beta` is bad, `pre` the coordinates before it. -/
def BusAvoids (num : ι → EF) (tup : ι → List EF) (gamma : EF) : (pre beta : List EF) → Prop
  | _, [] => True
  | pre, c :: rest =>
    c ∉ busBetaBad num tup gamma pre rest.length ∧ BusAvoids num tup gamma (pre ++ [c]) rest

theorem busSum_ne_zero_of_avoids {num : ι → EF} {tup : ι → List EF} {gamma : EF} :
    ∀ (beta pre : List EF), (beta = [] → busSum num tup gamma pre ≠ 0) →
      BusAvoids num tup gamma pre beta → busSum num tup gamma (pre ++ beta) ≠ 0
  | [], pre, h, _ => by simpa using h rfl
  | c :: rest, pre, _, hav => by
    have hc := hav.1
    simp only [busBetaBad, mem_filter, mem_univ, true_and, not_forall] at hc
    obtain ⟨suf, hlen, hne⟩ := hc
    have := busSum_ne_zero_of_avoids rest (pre ++ [c]) (fun hrest => by
      subst hrest
      obtain rfl : suf = [] := List.length_eq_zero_iff.mp hlen
      simpa using hne) hav.2
    simpa using this

/-- **A bus whose fractions add up to zero is balanced**, no denominator being zero and no
challenge bad: the numerators of the fractions with the same tuple add up to zero. -/
theorem bus_balanced {num : ι → EF} {tup : ι → List EF} {gamma : EF} {beta : List EF}
    (hden : ∀ i, gamma - evalMultilinearByEvals (tup i) beta ≠ 0)
    (hsum : ∑ i, num i * (gamma - evalMultilinearByEvals (tup i) beta)⁻¹ = 0)
    (hgamma : gamma ∉ busGammaBad num tup beta.length)
    (hbeta : BusAvoids num tup gamma [] beta) (v : List EF) :
    ∑ i with tup i = v, num i = 0 := by
  exfalso
  refine busSum_ne_zero_of_avoids beta [] (fun hnil => ?_) hbeta (by
    simpa using busSum_eq_zero hden hsum)
  subst hnil
  simp only [busGammaBad, mem_filter, mem_univ, true_and, not_forall] at hgamma
  obtain ⟨b, hlen, hne⟩ := hgamma
  obtain rfl : b = [] := List.length_eq_zero_iff.mp hlen
  exact hne

/-! ## How many challenges are bad -/

/-- **Fewer bad values of a coordinate of `beta` than fractions**, if the numerator does not
vanish for some value of it and of the coordinates that follow: what the challenge before it
not being bad says. -/
theorem card_busBetaBad_le {num : ι → EF} {tup : ι → List EF} {gamma : EF} {pre : List EF}
    {x : EF} {suf : List EF} (hx : busSum num tup gamma (pre ++ x :: suf) ≠ 0) :
    (busBetaBad num tup gamma pre suf.length).card ≤ Fintype.card ι - 1 := by
  choose a b hab using fun j => evalML_affine (tup j) pre suf
  -- the numerator as a polynomial in the coordinate
  let p : EF[X] := ∑ i, C (num i) * ∏ j ∈ univ.erase i, (C (gamma - a j) - C (b j) * X)
  have heval : ∀ c, p.eval c = busSum num tup gamma (pre ++ c :: suf) := by
    intro c
    simp only [p, busSum, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, hab]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  have hp : p ≠ 0 := by
    intro h0
    apply hx
    rw [← heval, h0, eval_zero]
  have hdeg : p.natDegree ≤ Fintype.card ι - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    have hfac : ∀ j, (C (gamma - a j) - C (b j) * X : EF[X]).natDegree ≤ 1 := fun j =>
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le 1))
        ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    calc ∑ j ∈ univ.erase i, (C (gamma - a j) - C (b j) * X : EF[X]).natDegree
        ≤ ∑ _j ∈ univ.erase i, 1 := Finset.sum_le_sum fun j _ => hfac j
      _ = Fintype.card ι - 1 := by simp [card_erase_of_mem, Finset.card_univ]
  calc (busBetaBad num tup gamma pre suf.length).card
      ≤ p.roots.toFinset.card := Finset.card_le_card fun c hc => by
        rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def, heval]
        simp only [busBetaBad, mem_filter, mem_univ, true_and] at hc
        exact hc suf rfl
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' _
    _ ≤ Fintype.card ι - 1 := hdeg

omit [DecidableEq ι] in
/-- Some `beta` gives different tuples different fingerprints, the square of the number of
fractions being less than the field's size. -/
theorem exists_separating (hcard : Fintype.card ι ^ 2 < Fintype.card EF) :
    ∀ (k : ℕ) (tup : ι → List EF), (∀ i, (tup i).length = 2 ^ k) →
      ∃ beta : List EF, beta.length = k ∧ ∀ i j, tup i ≠ tup j →
        evalMultilinearByEvals (tup i) beta ≠ evalMultilinearByEvals (tup j) beta
  | 0, tup, hlen => by
    refine ⟨[], rfl, fun i j hne heq => hne ?_⟩
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by simpa using hlen i)
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp (by simpa using hlen j)
    rw [hx, hy] at heq ⊢
    simpa [evalML_nil] using heq
  | k + 1, tup, hlen => by
    -- a first coordinate that keeps different tuples different
    let U : Finset EF := univ.biUnion fun q : ι × ι =>
      if tup q.1 = tup q.2 then ∅ else bindFirstBad (tup q.1) (tup q.2)
    have hU : U.card ≤ Fintype.card ι ^ 2 := by
      calc U.card ≤ ∑ q : ι × ι,
            (if tup q.1 = tup q.2 then (∅ : Finset EF)
              else bindFirstBad (tup q.1) (tup q.2)).card := Finset.card_biUnion_le
        _ ≤ ∑ _q : ι × ι, 1 := Finset.sum_le_sum fun q _ => by
            split
            · simp
            · next hne => exact card_bindFirstBad_le (hlen q.1) (hlen q.2) hne
        _ = Fintype.card ι ^ 2 := by simp [sq]
    obtain ⟨c, hc⟩ : ∃ c, c ∉ U := by
      by_contra hall
      have : U = univ := Finset.eq_univ_iff_forall.mpr fun c => by
        by_contra hc
        exact hall ⟨c, hc⟩
      rw [this, Finset.card_univ] at hU
      omega
    obtain ⟨rest, hrest, hsep⟩ := exists_separating hcard k (fun i => bindFirst c (tup i))
      fun i => length_bindFirst c (hlen i)
    refine ⟨c :: rest, by simp [hrest], fun i j hne => ?_⟩
    rw [evalML_cons c (by rw [hrest]; exact hlen i), evalML_cons c (by rw [hrest]; exact hlen j)]
    refine hsep i j fun heq => hc ?_
    simp only [U, mem_biUnion, mem_univ, true_and]
    exact ⟨(i, j), by simp [hne, bindFirstBad, heq]⟩

/-- **Fewer bad values of `gamma` than fractions**, for an unbalanced bus, the square of the
number of fractions being less than the field's size. -/
theorem card_busGammaBad_le {num : ι → EF} {tup : ι → List EF} {k : ℕ}
    (hlen : ∀ i, (tup i).length = 2 ^ k) (hcard : Fintype.card ι ^ 2 < Fintype.card EF)
    (unbalanced : ¬ ∀ v, ∑ i with tup i = v, num i = 0) :
    (busGammaBad num tup k).card ≤ Fintype.card ι - 1 := by
  obtain ⟨beta, hbeta, hsep⟩ := exists_separating hcard k tup hlen
  -- the bus of the fingerprints at `beta` is unbalanced
  have hunb : ¬ ∀ w, ∑ i with evalMultilinearByEvals (tup i) beta = w, num i = 0 := by
    intro hbal
    apply unbalanced
    intro v
    by_cases hv : ∃ i, tup i = v
    · obtain ⟨i₀, rfl⟩ := hv
      rw [← hbal (evalMultilinearByEvals (tup i₀) beta)]
      refine Finset.sum_congr (Finset.filter_congr fun i _ => ⟨fun h => by rw [h], fun h => ?_⟩)
        fun _ _ => rfl
      by_contra hne
      exact hsep i i₀ hne h
    · rw [Finset.filter_false_of_mem fun i _ h => hv ⟨i, h⟩, Finset.sum_empty]
  refine le_trans (Finset.card_le_card fun g hg => ?_)
    (card_passing_challenges_le num (fun i => evalMultilinearByEvals (tup i) beta) hunb)
  simp only [busGammaBad, mem_filter, mem_univ, true_and] at hg ⊢
  exact hg beta hbeta

end ZkLeanVM.Logup
