module

public import LeanVM.Whir.Leaf
public import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved.TensorFoldAgreement
public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.CurveBridge
public import ArkLib.Data.CodingTheory.JohnsonBound.Pairwise

@[expose] public section

/-!
# A round's code, from ArkLib

`RoundCode` is what the opening's soundness asks of a round's code. Here it is proved of the
Reed–Solomon code the trees hold, at distinct points:

* the list (`list_of_pairwise`): two polynomials' leaves agree at fewer than `2^m` points, so by
  the count of sets with small pairwise intersections (`Code.pairwiseJohnsonListBound`) a tree is
  close to few polynomials;
* the fold (`level_of_witness`): from ArkLib's level witness for the code
  (`TensorMCA.FullSetLevelWitness`), which holds up to the Johnson radius
  (`fullSetLevelWitness_johnson`, from `ProximityGap.exists_johnson_curve_exactPowerAgreement_of_fintype`).
-/

namespace LeanVM.Whir

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs Polynomial

/-! ## Blocks -/

theorem getD_blockAt (P : List EF) {m i : ℕ} (b : ℕ) (hi : i < 2 ^ m) :
    (blockAt P m b).getD i 0 = P.getD (b * 2 ^ m + i) 0 := by
  simp [blockAt, List.getD_eq_getElem?_getD, hi]

/-- Two tables with the same blocks are the same. -/
theorem eq_of_blockAt {P P' : List EF} {m B : ℕ} (hP : P.length = B * 2 ^ m)
    (hP' : P'.length = B * 2 ^ m) (h : ∀ b < B, blockAt P m b = blockAt P' m b) : P = P' := by
  apply List.ext_getElem (hP.trans hP'.symm)
  intro i h1 h2
  have hpos : 0 < 2 ^ m := by positivity
  have hb : i / 2 ^ m < B := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have e := congrArg (fun T => T.getD (i % 2 ^ m) 0) (h _ hb)
  simp only [getD_blockAt _ _ (Nat.mod_lt _ hpos), Nat.div_add_mod'] at e
  simpa [List.getD_eq_getElem?_getD, h1, h2] using e

/-- The table with the blocks `tbl`. -/
def ofBlocks (m B : ℕ) (tbl : ℕ → List EF) : List EF :=
  (List.range (B * 2 ^ m)).map fun i => (tbl (i / 2 ^ m)).getD (i % 2 ^ m) 0

theorem length_ofBlocks (m B : ℕ) (tbl : ℕ → List EF) : (ofBlocks m B tbl).length = B * 2 ^ m := by
  simp [ofBlocks]

theorem blockAt_ofBlocks {m B b : ℕ} {tbl : ℕ → List EF} (hb : b < B)
    (ht : (tbl b).length = 2 ^ m) : blockAt (ofBlocks m B tbl) m b = tbl b := by
  apply List.ext_getElem (by rw [length_blockAt, ht])
  intro i h1 h2
  rw [length_blockAt] at h1
  have hpos : 0 < 2 ^ m := by positivity
  have hlt : b * 2 ^ m + i < B * 2 ^ m :=
    lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb))
  have hd : (b * 2 ^ m + i) / 2 ^ m = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h1, Nat.zero_add]
  have hm : (b * 2 ^ m + i) % 2 ^ m = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
  simp only [blockAt, ofBlocks, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
    Option.getD_some, hd, hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some]

theorem getD_encLeaf (m : ℕ) {s b : ℕ} (P : List EF) (x : EF) (hb : b < 2 ^ s) :
    (encLeaf m s P x).getD b 0
      = evalMultilinearByEvals (blockAt P m b) (expandFromUnivariate x m) := by
  simp [encLeaf, List.getD_eq_getElem?_getD, hb]

theorem degree_uni_lt (m : ℕ) (T : List EF) : (uni m T).degree < (2 ^ m : ℕ) :=
  lt_of_le_of_lt degree_le_natDegree (by
    have h1 := natDegree_uni_le m T
    have h2 : 0 < 2 ^ m := by positivity
    exact_mod_cast (show (uni m T).natDegree < 2 ^ m by omega))

theorem natDegree_le_of_degree_lt_nat {p : EF[X]} {n : ℕ} (h : p.degree < n) :
    p.natDegree ≤ n - 1 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have := (natDegree_lt_iff_degree_lt hp).mpr h
    omega

/-- The table of a polynomial of degree below `2^m`, at a point's powers. -/
theorem evalML_unInv {m : ℕ} {p : EF[X]} (h : p.degree < (2 ^ m : ℕ)) (x : EF) :
    evalMultilinearByEvals (unInv m p) (expandFromUnivariate x m) = p.eval x := by
  rw [← eval_uni m _ x (length_unInv m p), uni_unInv m p (natDegree_le_of_degree_lt_nat h)]

/-! ## Agreement, at the indices as a finite type -/

/-- Where a tree holds a polynomial's leaves, among the indices below `N`. -/
def AgrF (N m s : ℕ) (xs : ℕ → EF) (u : ℕ → List EF) (P : List EF) : Finset (Fin N) :=
  open Classical in Finset.univ.filter fun j => u j = encLeaf m s P (xs j)

theorem mem_AgrF {N m s : ℕ} {xs : ℕ → EF} {u : ℕ → List EF} {P : List EF} {j : Fin N} :
    j ∈ AgrF N m s xs u P ↔ u j = encLeaf m s P (xs j) := by
  simp [AgrF]

theorem card_AgrF (N m s : ℕ) (xs : ℕ → EF) (u : ℕ → List EF) (P : List EF) :
    (AgrF N m s xs u P).card = (Agr N m s xs u P).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, mem_AgrF, mem_Agr, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.2, hi⟩
  · rintro ⟨hj, h⟩
    exact ⟨⟨j, hj⟩, h, rfl⟩

/-- Two tables agree at fewer than `2^m` of the points. -/
theorem card_points_le {N m : ℕ} {xs : ℕ → EF} (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j)
    {T T' : List EF} (hT : T.length = 2 ^ m) (hT' : T'.length = 2 ^ m) (h : T ≠ T')
    (S : Finset (Fin N))
    (hS : ∀ j ∈ S, evalMultilinearByEvals T (expandFromUnivariate (xs j) m)
      = evalMultilinearByEvals T' (expandFromUnivariate (xs j) m)) : S.card ≤ 2 ^ m - 1 :=
  le_trans (Finset.card_le_card_of_injOn (fun j => xs j) (fun j hj => by simpa using hS j hj)
    fun i _ j _ hij => Fin.ext (hinj i i.2 j j.2 hij)) (card_agree_le hT hT' h)

/-- **Two polynomials' leaves agree at fewer than `2^m` indices.** -/
theorem card_inter_AgrF_le {N m s : ℕ} {xs : ℕ → EF}
    (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j) (u : ℕ → List EF) {P P' : List EF}
    (hP : P.length = 2 ^ (s + m)) (hP' : P'.length = 2 ^ (s + m)) (hne : P ≠ P') :
    (AgrF N m s xs u P ∩ AgrF N m s xs u P').card ≤ 2 ^ m - 1 := by
  obtain ⟨b, hb, hbne⟩ : ∃ b < 2 ^ s, blockAt P m b ≠ blockAt P' m b := by
    by_contra hc
    push Not at hc
    exact hne (eq_of_blockAt (by rw [hP, pow_add]) (by rw [hP', pow_add]) hc)
  refine card_points_le hinj (length_blockAt _ _ _) (length_blockAt _ _ _) hbne _ fun j hj => ?_
  rw [Finset.mem_inter, mem_AgrF, mem_AgrF] at hj
  have e := congrArg (fun l => l.getD b 0) (hj.1.symm.trans hj.2)
  simpa only [getD_encLeaf m _ _ hb] using e

/-! ## The list -/

/-- **A tree is close to few polynomials**: at an agreement whose square is more than the
indices times the points two polynomials agree at. -/
theorem list_of_pairwise {N m : ℕ} {xs : ℕ → EF} (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j)
    {a : ℕ} (hpos : N * (2 ^ m - 1) < a * a) (s : ℕ) (u : ℕ → List EF) :
    ∃ cs : List (List EF), cs.length ≤ Code.pairwiseJohnsonListBound N (2 ^ m - 1) a ∧
      ∀ P, Close N m s xs a u P → P ∈ cs := by
  classical
  have hb : ∀ T : Finset (List EF), (∀ P ∈ T, Close N m s xs a u P) →
      T.card ≤ Code.pairwiseJohnsonListBound N (2 ^ m - 1) a := by
    intro T hT
    have h := Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le T
      (fun P => AgrF N m s xs u P) a (2 ^ m - 1)
      (fun P hP => by rw [card_AgrF]; exact (hT P hP).2)
      (fun P hP P' hP' hne => card_inter_AgrF_le hinj u (hT P hP).1 (hT P' hP').1 hne)
    rw [Fintype.card_fin] at h
    exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpos)).2 h
  have hfin : {P | Close N m s xs a u P}.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hc⟩ := (show Set.Infinite _ from hinf).exists_subset_card_eq
      (Code.pairwiseJohnsonListBound N (2 ^ m - 1) a + 1)
    have := hb T fun P hP => hT hP
    omega
  refine ⟨hfin.toFinset.toList, ?_, fun P hP => by simpa using hP⟩
  rw [Finset.length_toList]
  exact hb _ fun P hP => by simpa using hP

/-! ## The fold -/

/-- **Folding, from ArkLib's level witness** for the code at the points. -/
theorem level_of_witness {N m : ℕ} {xs : ℕ → EF} (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j)
    (hN : 2 ^ m ≤ N) {a e : ℕ} (dom : Fin N ↪ EF) (hdom : ∀ j, dom j = xs j)
    (hlev : TensorMCA.FullSetLevelWitness (ReedSolomon.code dom (2 ^ m)) a e) (s : ℕ)
    (u : ℕ → List EF) (hu : ∀ j < N, (u j).length = 2 ^ (s + 1)) :
    ∃ bad : Finset EF, bad.card ≤ e ∧ ∀ r ∉ bad, ∀ Q,
      Close N m s xs a (fun j => bindFirst r (u j)) Q →
      ∃ P, Close N m (s + 1) xs a u P ∧ bindFirst r P = Q := by
  obtain ⟨bad, hbad, h⟩ := hlev (Fin (2 ^ s)) (fun b j => (u j).getD b 0)
    (fun b j => (u j).getD (2 ^ s + b) 0)
  refine ⟨bad, hbad, fun r hr Q hQ => ?_⟩
  have hpos : 0 < 2 ^ s := by positivity
  have hmem : ∀ T : List EF, T.length = 2 ^ m →
      (fun j : Fin N => evalMultilinearByEvals T (expandFromUnivariate (xs j) m))
        ∈ ReedSolomon.code dom (2 ^ m) := fun T hT =>
    ReedSolomon.mem_code_iff_eval.mpr
      ⟨uni m T, degree_uni_lt m T, fun j => by rw [hdom, eval_uni m T _ hT]⟩
  have hagr : a ≤ (TensorMCA.familyAgreementSet
      (fun (b : Fin (2 ^ s)) (j : Fin N) =>
        evalMultilinearByEvals (blockAt Q m b) (expandFromUnivariate (xs j) m))
      fun b => TensorMCA.binaryLineFold r (fun j : Fin N => (u j).getD b 0)
        (fun j : Fin N => (u j).getD (2 ^ s + b) 0)).card := by
    refine le_trans hQ.2 ?_
    rw [← card_AgrF]
    refine Finset.card_le_card fun j hj => ?_
    rw [mem_AgrF] at hj
    rw [TensorMCA.mem_familyAgreementSet]
    intro b
    have e := congrArg (fun l => l.getD b 0) hj
    simp only [getD_encLeaf m _ _ b.2, getD_bindFirst r (hu j j.2) b.2] at e
    simp only [TensorMCA.binaryLineFold, smul_eq_mul]
    exact e.symm
  obtain ⟨c₀, c₁, hc₀, hc₁, hfold, hset⟩ := h r hr _ (fun b => hmem _ (length_blockAt _ _ _)) hagr
  choose p₀ hp₀d hp₀e using fun b => ReedSolomon.mem_code_iff_eval.mp (hc₀ b)
  choose p₁ hp₁d hp₁e using fun b => ReedSolomon.mem_code_iff_eval.mp (hc₁ b)
  -- the polynomial folded
  let fin : ℕ → Fin (2 ^ s) := fun k => ⟨k % 2 ^ s, Nat.mod_lt _ hpos⟩
  let tbl : ℕ → List EF := fun b =>
    if b < 2 ^ s then unInv m (p₀ (fin b)) else unInv m (p₁ (fin (b - 2 ^ s)))
  have hfin : ∀ b : Fin (2 ^ s), fin b = b := fun b => Fin.ext (Nat.mod_eq_of_lt b.2)
  have htl : ∀ b, (tbl b).length = 2 ^ m := fun b => by
    show (if b < 2 ^ s then _ else _ : List EF).length = _
    split <;> exact length_unInv _ _
  have hB : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; omega
  have hPl : (ofBlocks m (2 ^ (s + 1)) tbl).length = 2 ^ (s + 1 + m) := by
    rw [length_ofBlocks, ← pow_add]
  have hb₀ : ∀ b : Fin (2 ^ s), blockAt (ofBlocks m (2 ^ (s + 1)) tbl) m b = unInv m (p₀ b) :=
    fun b => by
      rw [blockAt_ofBlocks (by have := b.2; omega) (htl _)]
      show (if (b : ℕ) < 2 ^ s then _ else _ : List EF) = _
      rw [ite_eq_left b.2, hfin]
  have hb₁ : ∀ b : Fin (2 ^ s),
      blockAt (ofBlocks m (2 ^ (s + 1)) tbl) m (2 ^ s + b) = unInv m (p₁ b) := fun b => by
    rw [blockAt_ofBlocks (by have := b.2; omega) (htl _)]
    show (if 2 ^ s + (b : ℕ) < 2 ^ s then _ else _ : List EF) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hfin]
  refine ⟨ofBlocks m (2 ^ (s + 1)) tbl, ⟨hPl, ?_⟩, ?_⟩
  · -- the tree holds its leaves where the tree folded holds the fold's
    rw [← card_AgrF]
    refine le_trans hagr (hset ▸ Finset.card_le_card fun j hj => ?_)
    rw [Finset.mem_inter, TensorMCA.mem_familyAgreementSet, TensorMCA.mem_familyAgreementSet] at hj
    rw [mem_AgrF]
    apply List.ext_getElem (by rw [hu j j.2, length_encLeaf])
    intro i h1 _
    rw [hu j j.2] at h1
    have hi : (u j)[i] = (u j).getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hu j j.2]; exact h1),
        Option.getD_some]
    have he : (encLeaf m (s + 1) (ofBlocks m (2 ^ (s + 1)) tbl) (xs j))[i]'(by
          rw [length_encLeaf]; exact h1)
        = evalMultilinearByEvals (blockAt (ofBlocks m (2 ^ (s + 1)) tbl) m i)
          (expandFromUnivariate (xs j) m) := by simp [encLeaf]
    rw [hi, he]
    by_cases hlt : i < 2 ^ s
    · have := hb₀ ⟨i, hlt⟩
      simp only at this
      rw [this, evalML_unInv (hp₀d _), ← hdom, hp₀e, hj.1 ⟨i, hlt⟩]
    · have hlt' : i - 2 ^ s < 2 ^ s := by omega
      have := hb₁ ⟨i - 2 ^ s, hlt'⟩
      simp only [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)] at this
      rw [this, evalML_unInv (hp₁d _), ← hdom, hp₁e, hj.2 ⟨i - 2 ^ s, hlt'⟩]
      simp only [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
  · -- the fold is the polynomial close to the tree folded
    refine eq_of_blockAt (m := m) (B := 2 ^ s)
      (by rw [length_bindFirst r (k := s + m) (by rw [hPl]; congr 1; omega), pow_add])
      (by rw [hQ.1, pow_add]) fun b hb => ?_
    rw [blockAt_bindFirst r hPl hb]
    have h0 := hb₀ ⟨b, hb⟩
    have h1 := hb₁ ⟨b, hb⟩
    simp only at h0 h1
    rw [h0, h1]
    by_contra hne
    have hcard := card_points_le hinj (by simp [length_unInv]) (length_blockAt Q m b) hne
      Finset.univ fun j _ => by
        rw [evalML_zipWith _ _ _ _ _ (by rw [length_unInv, length_unInv]),
          evalML_unInv (hp₀d _), evalML_unInv (hp₁d _), ← hdom j, hp₀e, hp₁e, hdom j]
        have := congrFun (hfold ⟨b, hb⟩) j
        simp only [TensorMCA.binaryLineFold, smul_eq_mul] at this
        exact this.symm
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have : 0 < 2 ^ m := by positivity
    omega

/-! ## Up to the Johnson radius -/

open ReedSolomon.HiddenDerivative in
/-- **ArkLib's level witness, up to the Johnson radius**: for the code of degree at most `D` at
`N` points, at an agreement `A` of at least `(√(D/N) + η) N`, with twice the Johnson count of
exceptions. -/
theorem fullSetLevelWitness_johnson {N : ℕ} (dom : Fin N ↪ EF) {D A e : ℕ} {η : ℝ} (hD : 1 ≤ D)
    (hDn : D ≤ N - 2) (hη : 0 < η) (hA : johnsonAgreement N D η * N ≤ A)
    (he : 2 * johnsonExceptionCount N D A η ≤ e) (hk : D + 1 ≤ A) :
    TensorMCA.FullSetLevelWitness (ReedSolomon.code dom (D + 1)) A e :=
  ReedSolomon.fullSetLevelWitness_code dom (fun w => by
    obtain ⟨ex, hc, hg⟩ := ProximityGap.exists_johnson_curve_exactPowerAgreement_of_fintype
      (ℓ := 1) dom w hD (by simpa using hDn) hη (by simpa using hA)
    exact ⟨ex, by exact_mod_cast (show (ex.card : ℝ) ≤ e from le_trans (by simpa using hc) he),
      hg⟩) hk

open ReedSolomon.HiddenDerivative in
/-- **A round's code, up to the Johnson radius.** At `N` distinct points, for polynomials of
`m ≥ 1` variables once folded and an agreement `a` of at least `(√((2^m - 1)/N) + η) N`: the
list is the pairwise Johnson count, and the exceptions twice the Johnson count for lines. -/
theorem roundCode_johnson {N m a e : ℕ} {xs : ℕ → EF} {η : ℝ}
    (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j) (hm : 1 ≤ m) (hN : 2 ^ m + 1 ≤ N)
    (hη : 0 < η) (ha : johnsonAgreement N (2 ^ m - 1) η * N ≤ a) (ha' : 2 ^ m ≤ a)
    (hpos : N * (2 ^ m - 1) < a * a) (he : 2 * johnsonExceptionCount N (2 ^ m - 1) a η ≤ e) :
    RoundCode N m xs a (Code.pairwiseJohnsonListBound N (2 ^ m - 1) a) e where
  list := list_of_pairwise hinj hpos
  level := by
    have h2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have h := fullSetLevelWitness_johnson (N := N)
      ⟨fun j => xs j, fun i j h => Fin.ext (hinj i i.2 j j.2 h)⟩ (D := 2 ^ m - 1) (by omega)
      (by omega) hη ha he (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact level_of_witness hinj (by omega) _ (fun _ => rfl) h

end LeanVM.Whir
