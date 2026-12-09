module

public import ZkLeanVM.Whir.Ark
public import ZkLeanVM.Whir.Steps
public import ZkLeanVM.Vm.Link

@[expose] public section

/-!
# The points, and the base field

The points of a tree's indices are distinct (`domPt_inj`): the powers of an element of order
`2^lh`. And a polynomial close to a word of the base field, at points of the base field, is of
the base field (`base_of_close`): its image under the Frobenius map is as close, on the same
leaves, and two polynomials' leaves agree at fewer than `2^m` indices.
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Vm Polynomial

/-! ## The points -/

theorem iterate_sq (g : F) : ∀ k, (fun x : F => x * x)^[k] g = g ^ 2 ^ k
  | 0 => by simp
  | k + 1 => by rw [Function.iterate_succ_apply', iterate_sq g k, pow_succ 2 k, pow_mul, sq]

/-- The generator's order is `2^24`. -/
theorem orderOf_gen : _root_.orderOf (natToF 0x6AC49F88) = 2 ^ 24 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime_pow ?_ ?_
  · rw [← iterate_sq]; decide +kernel
  · rw [← iterate_sq]; decide +kernel

theorem orderOf_twoAdicGenerator {lh : ℕ} (h : lh ≤ 24) :
    _root_.orderOf (twoAdicGenerator lh) = 2 ^ lh := by
  unfold twoAdicGenerator
  rw [F_pow_eq, orderOf_pow_of_dvd (by positivity)
    (by rw [orderOf_gen]; exact pow_dvd_pow 2 (Nat.sub_le _ _)), orderOf_gen,
    Nat.pow_div (Nat.sub_le _ _) (by norm_num)]
  congr 1
  omega

/-- **The points of a tree's indices are distinct.** -/
theorem domPt_inj {lh : ℕ} (h : lh ≤ 24) :
    ∀ i < 2 ^ lh, ∀ j < 2 ^ lh, domPt lh i = domPt lh j → i = j := by
  intro i hi j hj e
  have e' : twoAdicGenerator lh ^ i = twoAdicGenerator lh ^ j := by
    rw [← F_pow_eq, ← F_pow_eq]
    exact ofBaseHom.injective e
  exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, orderOf_twoAdicGenerator h]; exact hi)
    (by rw [Set.mem_Iio, orderOf_twoAdicGenerator h]; exact hj) e'

open ReedSolomon.HiddenDerivative in
/-- **A round's code, at a tree's points, up to the Johnson radius** (`roundCode_johnson`). -/
theorem roundCode_domPt {lh m a e : ℕ} {η : ℝ} (hlh : lh ≤ 24) (hm : 1 ≤ m)
    (hN : 2 ^ m + 1 ≤ 2 ^ lh) (hη : 0 < η)
    (ha : johnsonAgreement (2 ^ lh) (2 ^ m - 1) η * (2 ^ lh : ℕ) ≤ a) (ha' : 2 ^ m ≤ a)
    (hpos : 2 ^ lh * (2 ^ m - 1) < a * a)
    (he : 2 * johnsonExceptionCount (2 ^ lh) (2 ^ m - 1) a η ≤ e) :
    RoundCode (2 ^ lh) m (domPt lh) a (Code.pairwiseJohnsonListBound (2 ^ lh) (2 ^ m - 1) a) e :=
  roundCode_johnson (domPt_inj hlh) hm hN hη ha ha' hpos he

/-! ## The Frobenius map -/

instance : CharP F P := inferInstanceAs (CharP (ZMod P) P)

instance : CharP EF P := charP_of_injective_ringHom ofBaseHom.injective P

/-- The Frobenius map of the extension. -/
noncomputable def frob : EF →+* EF := frobenius EF P

theorem frob_apply (x : EF) : frob x = x ^ P := rfl

theorem frob_ofBase (a : F) : frob (EF.ofBase a) = EF.ofBase a := by
  rw [frob_apply, ← ofBaseHom_apply, ← map_pow]
  congr 1
  exact ZMod.pow_card (p := P) a

/-- **What the Frobenius map fixes is of the base field.** -/
theorem isBase_of_frob {x : EF} (h : frob x = x) : IsBase x := by
  classical
  have hP : 1 < P := (Fact.out : Nat.Prime P).one_lt
  have hne : (X ^ P - X : EF[X]) ≠ 0 := X_pow_sub_X_ne_zero hP
  have hsub : (Finset.univ.image EF.ofBase : Finset EF) ⊆ (X ^ P - X : EF[X]).roots.toFinset := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X, ← frob_apply,
      frob_ofBase, sub_self]
  have hcard : (X ^ P - X : EF[X]).roots.toFinset.card ≤ (Finset.univ.image EF.ofBase).card := by
    rw [Finset.card_image_of_injective _
      (show Function.Injective EF.ofBase from ofBaseHom.injective), Finset.card_univ, Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (natDegree_X_pow_sub_X hP).le)
  have hx : x ∈ (X ^ P - X : EF[X]).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X, ← frob_apply,
      h, sub_self]
  rw [← Finset.eq_of_subset_of_card_le hsub hcard] at hx
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  rfl

/-! ## A field map, through a leaf -/

theorem bindFirst_map (σ : EF →+* EF) (c : EF) (T : List EF) :
    bindFirst (σ c) (T.map σ) = (bindFirst c T).map σ := by
  simp [bindFirst, List.map_zipWith, List.zipWith_map_left, List.zipWith_map_right,
    ← List.map_take, ← List.map_drop]

theorem evalML_map (σ : EF →+* EF) : ∀ (y T : List EF), T.length = 2 ^ y.length →
    evalMultilinearByEvals (T.map σ) (y.map σ) = σ (evalMultilinearByEvals T y)
  | [], T, h => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using h)
    rfl
  | c :: y, T, h => by
    rw [List.map_cons, evalML_cons _ (by simpa using h), evalML_cons c h, bindFirst_map,
      evalML_map σ y _ (length_bindFirst c h)]

theorem expand_map (σ : EF →+* EF) : ∀ (m : ℕ) (x : EF),
    expandFromUnivariate (σ x) m = (expandFromUnivariate x m).map σ
  | 0, _ => rfl
  | m + 1, x => by
    rw [expandFromUnivariate, expandFromUnivariate, List.map_cons, ← map_mul, expand_map σ m]

theorem blockAt_map (σ : EF →+* EF) (P : List EF) (m b : ℕ) :
    blockAt (P.map σ) m b = (blockAt P m b).map σ := by
  simp only [blockAt, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases P[b * 2 ^ m + i]? <;> simp

theorem encLeaf_map (σ : EF →+* EF) (m s : ℕ) (P : List EF) (x : EF) :
    encLeaf m s (P.map σ) (σ x) = (encLeaf m s P x).map σ := by
  simp only [encLeaf, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  rw [Function.comp_apply, blockAt_map, expand_map,
    evalML_map σ _ _ (by rw [length_blockAt, length_expand])]

/-! ## Close to a word of the base field -/

/-- **A polynomial close to a tree of the base field, at points of the base field, is of the
base field**, the agreement being at least `2^m`. -/
theorem base_of_close {N m s a : ℕ} {xs : ℕ → EF} {u : ℕ → List EF}
    (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j) (ha : 2 ^ m ≤ a)
    (hxs : ∀ j < N, frob (xs j) = xs j) (hu : ∀ j < N, (u j).map frob = u j) {P : List EF}
    (hP : Close N m s xs a u P) : ∀ i, IsBase (P.getD i 0) := by
  have hsub : AgrF N m s xs u P ⊆ AgrF N m s xs u (P.map frob) := fun j hj => by
    rw [mem_AgrF] at hj ⊢
    rw [← hxs j j.2, encLeaf_map, ← hj, hu j j.2]
  have heq : P.map frob = P := by
    by_contra hne
    have h1 := card_inter_AgrF_le hinj u hP.1 (by rw [List.length_map]; exact hP.1) (Ne.symm hne)
    rw [Finset.inter_eq_left.mpr hsub, card_AgrF] at h1
    have h2 := hP.2
    have h3 : 0 < 2 ^ m := by positivity
    omega
  intro i
  apply isBase_of_frob
  have e := congrArg (fun l => l.getD i 0) heq
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at e ⊢
  cases hi : P[i]? with
  | none => simp
  | some x => simpa [hi] using e

/-- A committed word's leaves, read in the base field, are of the base field. -/
theorem tableOf_base (w : Word) (lh k j : ℕ) :
    (tableOf w lh true k j).map frob = tableOf w lh true k j := by
  unfold tableOf leafOf
  cases w lh j with
  | none => simp
  | some data =>
    simp only [Option.bind_some, ↓reduceIte]
    split
    · simp only [Option.getD_some, List.map_map]
      exact List.map_congr_left fun a _ => frob_ofBase a
    · simp

end ZkLeanVM.Whir
