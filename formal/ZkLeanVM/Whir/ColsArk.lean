module

public import ZkLeanVM.Whir.Cols
public import ZkLeanVM.Whir.Base

@[expose] public section

/-!
# A code of columns, from ArkLib

`ColCode` is what the hiding opening's soundness asks of a code. Here it is proved of the
Reed–Solomon code of any degree at distinct points, as `RoundCode` is in `Whir/Ark.lean`:

* the list (`colList_of_pairwise`): two different columns' rows agree at fewer than `D` points;
* the fold (`colFold_of_witness`): from ArkLib's level witness for the code.

`colCode_domPt` is the code at the points of a tree, up to the Johnson radius. And columns close
to a word of the base field, at points of the base field, have coefficients of the base field
(`base_of_cclose`).
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Vm Polynomial

/-! ## Agreement, at the indices as a finite type -/

/-- Where a tree holds the columns' rows, among the indices below `N`. -/
noncomputable def CAgrF (N : ℕ) (xs : ℕ → EF) (u : ℕ → List EF) (cols : List EF[X]) :
    Finset (Fin N) :=
  open Classical in Finset.univ.filter fun j => u j = colLeaf cols (xs j)

theorem mem_CAgrF {N : ℕ} {xs : ℕ → EF} {u : ℕ → List EF} {cols : List EF[X]} {j : Fin N} :
    j ∈ CAgrF N xs u cols ↔ u j = colLeaf cols (xs j) := by
  simp [CAgrF]

theorem card_CAgrF (N : ℕ) (xs : ℕ → EF) (u : ℕ → List EF) (cols : List EF[X]) :
    (CAgrF N xs u cols).card = (CAgr N xs u cols).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, mem_CAgrF, mem_CAgr, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.2, hi⟩
  · rintro ⟨hj, h⟩
    exact ⟨⟨j, hj⟩, h, rfl⟩

/-- Two different polynomials of degree below `D` agree at fewer than `D` of the points. -/
theorem card_eval_eq_le {R : Type} [Field R] {N D : ℕ} {xs : ℕ → R}
    (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j)
    {p q : R[X]} (hp : p.degree < D) (hq : q.degree < D) (hne : p ≠ q) (S : Finset (Fin N))
    (hS : ∀ j ∈ S, p.eval (xs j) = q.eval (xs j)) : S.card ≤ D - 1 := by
  classical
  have h0 : p - q ≠ 0 := sub_ne_zero.mpr hne
  refine le_trans (Finset.card_le_card_of_injOn (fun j => xs j) (t := (p - q).roots.toFinset)
    (fun j hj => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot.def, eval_sub]
      exact sub_eq_zero.mpr (hS j hj))
    fun i _ j _ hij => Fin.ext (hinj i i.2 j j.2 hij))
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt h0).mpr
        (lt_of_le_of_lt (degree_sub_le _ _) (max_lt hp hq))))))

theorem degree_C_mul_lt {c : EF} {p : EF[X]} {D : ℕ} (h : p.degree < D) :
    (C c * p).degree < D :=
  lt_of_le_of_lt ((degree_mul_le _ _).trans
    (by simpa using add_le_add_left (degree_C_le (a := c)) p.degree)) h

theorem getD_colLeaf {cols : List EF[X]} {b : ℕ} (hb : b < cols.length) (x : EF) :
    (colLeaf cols x).getD b 0 = (cols.getD b 0).eval x := by
  simp [colLeaf, List.getD_eq_getElem?_getD, hb]

/-- **Two different columns' rows agree at fewer than `D` indices.** -/
theorem card_inter_CAgrF_le {N D W : ℕ} {xs : ℕ → EF}
    (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j) (u : ℕ → List EF) {P P' : List EF[X]}
    (hP : P.length = W) (hP' : P'.length = W) (hd : ∀ p ∈ P, p.degree < D)
    (hd' : ∀ p ∈ P', p.degree < D) (hne : P ≠ P') :
    (CAgrF N xs u P ∩ CAgrF N xs u P').card ≤ D - 1 := by
  obtain ⟨b, hb, hbne⟩ : ∃ b, b < W ∧ P.getD b 0 ≠ P'.getD b 0 := by
    by_contra hc
    push Not at hc
    refine hne (List.ext_getElem (hP.trans hP'.symm) fun i h1 h2 => ?_)
    have := hc i (hP ▸ h1)
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this
  have hm : P.getD b 0 ∈ P := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hP ▸ hb), Option.getD_some]
    exact List.getElem_mem _
  have hm' : P'.getD b 0 ∈ P' := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hP' ▸ hb), Option.getD_some]
    exact List.getElem_mem _
  refine card_eval_eq_le hinj (hd _ hm) (hd' _ hm') hbne _ fun j hj => ?_
  rw [Finset.mem_inter, mem_CAgrF, mem_CAgrF] at hj
  have e := congrArg (fun l => l.getD b 0) (hj.1.symm.trans hj.2)
  simpa only [getD_colLeaf (hP ▸ hb), getD_colLeaf (hP' ▸ hb)] using e

/-! ## The list -/

/-- **A tree is close to few columns**: at an agreement whose square is more than the indices
times the points two polynomials agree at. -/
theorem colList_of_pairwise {N D : ℕ} {xs : ℕ → EF}
    (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j) {a : ℕ} (hpos : N * (D - 1) < a * a) (W : ℕ)
    (u : ℕ → List EF) :
    ∃ cs : List (List EF[X]), cs.length ≤ Code.pairwiseJohnsonListBound N (D - 1) a ∧
      ∀ P, CClose N D W xs a u P → P ∈ cs := by
  classical
  have hb : ∀ T : Finset (List EF[X]), (∀ P ∈ T, CClose N D W xs a u P) →
      T.card ≤ Code.pairwiseJohnsonListBound N (D - 1) a := by
    intro T hT
    have h := Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le T
      (fun P => CAgrF N xs u P) a (D - 1)
      (fun P hP => by rw [card_CAgrF]; exact (hT P hP).2.2)
      (fun P hP P' hP' hne => card_inter_CAgrF_le hinj u (hT P hP).1 (hT P' hP').1
        (hT P hP).2.1 (hT P' hP').2.1 hne)
    rw [Fintype.card_fin] at h
    exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpos)).2 h
  have hfin : {P | CClose N D W xs a u P}.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hc⟩ := (show Set.Infinite _ from hinf).exists_subset_card_eq
      (Code.pairwiseJohnsonListBound N (D - 1) a + 1)
    have := hb T fun P hP => hT hP
    omega
  refine ⟨hfin.toFinset.toList, ?_, fun P hP => by simpa using hP⟩
  rw [Finset.length_toList]
  exact hb _ fun P hP => by simpa using hP

/-! ## The fold -/

theorem getD_bindFirst' (r : EF) {l : List EF} {W b : ℕ} (hl : l.length = 2 * W) (hb : b < W) :
    (bindFirst r l).getD b 0 = (1 - r) * l.getD b 0 + r * l.getD (W + b) 0 := by
  have hhalf : l.length / 2 = W := by omega
  have hlen : b < (bindFirst r l).length := by
    simp only [bindFirst, List.length_zipWith, List.length_take, List.length_drop]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [bindFirst, List.getElem_zipWith, List.getElem_take, List.getElem_drop, hhalf]

/-- **Folding, from ArkLib's level witness** for the code at the points. -/
theorem colFold_of_witness {N D : ℕ} {xs : ℕ → EF}
    (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j) (hD : 1 ≤ D) (hN : D ≤ N) {a e : ℕ}
    (dom : Fin N ↪ EF) (hdom : ∀ j, dom j = xs j)
    (hlev : TensorMCA.FullSetLevelWitness (ReedSolomon.code dom D) a e) (W : ℕ)
    (u : ℕ → List EF) (hu : ∀ j < N, (u j).length = 2 * W) :
    ∃ bad : Finset EF, bad.card ≤ e ∧ ∀ r ∉ bad, ∀ Q,
      CClose N D W xs a (fun j => bindFirst r (u j)) Q →
      ∃ P, CClose N D (2 * W) xs a u P ∧ foldCols r P = Q := by
  obtain ⟨bad, hbad, h⟩ := hlev (Fin W) (fun b j => (u j).getD b 0)
    (fun b j => (u j).getD (W + b) 0)
  refine ⟨bad, hbad, fun r hr Q hQ => ?_⟩
  obtain ⟨hQl, hQd, hQa⟩ := hQ
  have hQm : ∀ b : Fin W, Q.getD b 0 ∈ Q := fun b => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hQl ▸ b.2), Option.getD_some]
    exact List.getElem_mem _
  have hmem : ∀ b : Fin W, (fun j : Fin N => (Q.getD b 0).eval (xs j))
      ∈ ReedSolomon.code dom D := fun b =>
    ReedSolomon.mem_code_iff_eval.mpr ⟨Q.getD b 0, hQd _ (hQm b), fun j => by rw [hdom]⟩
  have hagr : a ≤ (TensorMCA.familyAgreementSet
      (fun (b : Fin W) (j : Fin N) => (Q.getD b 0).eval (xs j))
      fun b => TensorMCA.binaryLineFold r (fun j : Fin N => (u j).getD b 0)
        (fun j : Fin N => (u j).getD (W + b) 0)).card := by
    refine le_trans hQa ?_
    rw [← card_CAgrF]
    refine Finset.card_le_card fun j hj => ?_
    rw [mem_CAgrF] at hj
    rw [TensorMCA.mem_familyAgreementSet]
    intro b
    have e := congrArg (fun l => l.getD b 0) hj
    simp only [getD_colLeaf (show (b : ℕ) < Q.length by rw [hQl]; exact b.2),
      getD_bindFirst' r (hu j j.2) b.2] at e
    simp only [TensorMCA.binaryLineFold, smul_eq_mul]
    exact e.symm
  obtain ⟨c₀, c₁, hc₀, hc₁, hfold, hset⟩ := h r hr _ hmem hagr
  choose p₀ hp₀d hp₀e using fun b => ReedSolomon.mem_code_iff_eval.mp (hc₀ b)
  choose p₁ hp₁d hp₁e using fun b => ReedSolomon.mem_code_iff_eval.mp (hc₁ b)
  have hlen : (List.ofFn p₀ ++ List.ofFn p₁).length = 2 * W := by simp; omega
  refine ⟨List.ofFn p₀ ++ List.ofFn p₁, ⟨hlen, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨b, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      exact hp₀d b
    · obtain ⟨b, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      exact hp₁d b
  · -- the tree holds the rows where the tree folded holds the fold's
    rw [← card_CAgrF]
    refine le_trans hagr (hset ▸ Finset.card_le_card fun j hj => ?_)
    rw [Finset.mem_inter, TensorMCA.mem_familyAgreementSet, TensorMCA.mem_familyAgreementSet] at hj
    rw [mem_CAgrF]
    apply List.ext_getElem (by rw [hu j j.2, length_colLeaf, hlen])
    intro i h1 h2
    rw [hu j j.2] at h1
    have hi : (u j)[i] = (u j).getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hu j j.2]; exact h1),
        Option.getD_some]
    rw [hi]
    by_cases hlt : i < W
    · have he : (colLeaf (List.ofFn p₀ ++ List.ofFn p₁) (xs j))[i] = (p₀ ⟨i, hlt⟩).eval (xs j) := by
        simp [colLeaf, hlt]
      rw [he, ← hdom, hp₀e, hj.1 ⟨i, hlt⟩]
    · have hlt' : i - W < W := by omega
      have he : (colLeaf (List.ofFn p₀ ++ List.ofFn p₁) (xs j))[i]
          = (p₁ ⟨i - W, hlt'⟩).eval (xs j) := by
        simp [colLeaf, List.getElem_append, hlt]
      rw [he, ← hdom, hp₁e, hj.2 ⟨i - W, hlt'⟩]
      simp only [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
  · -- the fold is the columns close to the tree folded
    have h2 : (List.ofFn p₀ ++ List.ofFn p₁).length / 2 = W := by omega
    rw [foldCols, h2, List.take_left' (by simp), List.drop_left' (by simp)]
    apply List.ext_getElem (by simp [hQl])
    intro i h1 h2'
    have hi : i < W := by simpa using h1
    simp only [List.getElem_zipWith, List.getElem_ofFn]
    have hQi : Q[i] = Q.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2', Option.getD_some]
    rw [hQi]
    by_contra hne
    have hcard := card_eval_eq_le hinj (D := D)
      (lt_of_le_of_lt (degree_add_le _ _) (max_lt
        (degree_C_mul_lt (hp₀d ⟨i, hi⟩)) (degree_C_mul_lt (hp₁d ⟨i, hi⟩))))
      (hQd _ (hQm ⟨i, hi⟩)) hne Finset.univ fun j _ => by
        have := congrFun (hfold ⟨i, hi⟩) j
        simp only [TensorMCA.binaryLineFold, smul_eq_mul] at this
        rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, ← hdom j, hp₀e, hp₁e, hdom j]
        exact this.symm
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega

/-! ## Up to the Johnson radius -/

open ReedSolomon.HiddenDerivative in
/-- **A code of columns, up to the Johnson radius.** At `N` distinct points, for polynomials of
degree below `D ≥ 2` and an agreement `a` of at least `(√((D - 1)/N) + η) N`: the list is the
pairwise Johnson count, and the exceptions twice the Johnson count for lines. -/
theorem colCode_johnson {N D a e : ℕ} {xs : ℕ → EF} {η : ℝ}
    (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j) (hD : 2 ≤ D) (hN : D + 1 ≤ N)
    (hη : 0 < η) (ha : johnsonAgreement N (D - 1) η * N ≤ a) (ha' : D ≤ a)
    (hpos : N * (D - 1) < a * a) (he : 2 * johnsonExceptionCount N (D - 1) a η ≤ e) :
    ColCode N D xs a (Code.pairwiseJohnsonListBound N (D - 1) a) e where
  list := colList_of_pairwise hinj hpos
  fold := by
    have h := fullSetLevelWitness_johnson (N := N)
      ⟨fun j => xs j, fun i j h => Fin.ext (hinj i i.2 j j.2 h)⟩ (D := D - 1) (by omega)
      (by omega) hη ha he (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact colFold_of_witness hinj (by omega) (by omega) _ (fun _ => rfl) h

open ReedSolomon.HiddenDerivative in
/-- **The code of columns at a tree's points, up to the Johnson radius.** -/
theorem colCode_domPt {lh D a e : ℕ} {η : ℝ} (hlh : lh ≤ 24) (hD : 2 ≤ D)
    (hN : D + 1 ≤ 2 ^ lh) (hη : 0 < η)
    (ha : johnsonAgreement (2 ^ lh) (D - 1) η * (2 ^ lh : ℕ) ≤ a) (ha' : D ≤ a)
    (hpos : 2 ^ lh * (D - 1) < a * a)
    (he : 2 * johnsonExceptionCount (2 ^ lh) (D - 1) a η ≤ e) :
    ColCode (2 ^ lh) D (domPt lh) a (Code.pairwiseJohnsonListBound (2 ^ lh) (D - 1) a) e :=
  colCode_johnson (domPt_inj hlh) hD hN hη ha ha' hpos he

/-! ## The base field -/

/-- **Columns close to a word of the base field, at points of the base field, have
coefficients of the base field**: their image under the Frobenius map is as close, on the same
rows, and two different columns' rows agree at fewer than `D` indices. -/
theorem base_of_cclose {N D W a : ℕ} {xs : ℕ → EF} {u : ℕ → List EF} {P : List EF[X]}
    (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j) (ha : D ≤ a) (hD : 1 ≤ D)
    (hxs : ∀ j < N, frob (xs j) = xs j) (hu : ∀ j < N, (u j).map frob = u j)
    (hP : CClose N D W xs a u P) : ∀ p ∈ P, ∀ i, IsBase (p.coeff i) := by
  have hfix : P.map (Polynomial.map frob) = P := by
    by_contra hne
    have hsub : CAgrF N xs u P ⊆ CAgrF N xs u (P.map (Polynomial.map frob)) := fun j hj => by
      rw [mem_CAgrF] at hj ⊢
      have := congrArg (List.map frob) hj
      rw [hu j j.2] at this
      rw [this]
      simp only [colLeaf, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      show frob (p.eval (xs j)) = (p.map frob).eval (xs j)
      conv_rhs => rw [eval_map, ← hxs j j.2, eval₂_at_apply]
    have hcard := card_inter_CAgrF_le hinj u (W := W) hP.1 (by rw [List.length_map]; exact hP.1)
      hP.2.1 (fun p hp => by
        obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        exact lt_of_le_of_lt (degree_map_le) (hP.2.1 p' hp')) (Ne.symm hne)
    rw [Finset.inter_eq_left.mpr hsub, card_CAgrF] at hcard
    have := hP.2.2
    omega
  intro p hp i
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  have e := congrArg (fun l => (l.getD k 0).coeff i) hfix
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some, Option.getD_some, coeff_map] at e
  exact isBase_of_frob e

end ZkLeanVM.Whir
