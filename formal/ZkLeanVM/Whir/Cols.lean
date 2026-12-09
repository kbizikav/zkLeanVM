module

public import ZkLeanVM.Whir.Steps

@[expose] public section

/-!
# Columns of polynomials close to a tree

The hiding opening's trees hold, at each index, a row: one value of each of several polynomials
of bounded degree, at the index's point. The degree is not a power of two (a message's
coefficients, then blinding ones), so the polynomials are kept as they are (`CClose`), not as
tables.

* `ColCode` is what the hiding opening's soundness asks of such a code: a tree is close to few
  columns, and outside a few challenges, columns close to a tree folded once are the fold of
  columns close to the tree. From the fold, the same of a line (`ColCode.line`).
* `CLifts`: columns close to a tree folded several times come from columns close to the tree.
* `colTable`: the table of the columns' messages, which folding binds the first variable of
  (`colTable_foldAll`).
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs Polynomial

/-! ## Columns and their rows -/

/-- The row of columns at a point. -/
noncomputable def colLeaf (cols : List EF[X]) (x : EF) : List EF := cols.map (·.eval x)

@[simp] theorem length_colLeaf (cols : List EF[X]) (x : EF) :
    (colLeaf cols x).length = cols.length := by
  simp [colLeaf]

theorem colLeaf_append (A B : List EF[X]) (x : EF) :
    colLeaf (A ++ B) x = colLeaf A x ++ colLeaf B x := by
  simp [colLeaf]

/-- Where a tree holds the columns' rows. -/
noncomputable def CAgr (N : ℕ) (xs : ℕ → EF) (u : ℕ → List EF) (cols : List EF[X]) : Finset ℕ :=
  open Classical in (Finset.range N).filter fun j => u j = colLeaf cols (xs j)

theorem mem_CAgr {N : ℕ} {xs : ℕ → EF} {u : ℕ → List EF} {cols : List EF[X]} {j : ℕ} :
    j ∈ CAgr N xs u cols ↔ j < N ∧ u j = colLeaf cols (xs j) := by
  simp [CAgr]

/-- **Columns close to a tree**: `W` polynomials of degree below `D`, and the tree holds at
least `a` of their rows. -/
def CClose (N D W : ℕ) (xs : ℕ → EF) (a : ℕ) (u : ℕ → List EF) (cols : List EF[X]) : Prop :=
  cols.length = W ∧ (∀ p ∈ cols, p.degree < D) ∧ a ≤ (CAgr N xs u cols).card

theorem CAgr_congr {N : ℕ} {xs : ℕ → EF} {u u' : ℕ → List EF} (h : ∀ j < N, u j = u' j)
    (cols : List EF[X]) : CAgr N xs u cols = CAgr N xs u' cols := by
  ext j
  rw [mem_CAgr, mem_CAgr]
  exact and_congr_right fun hj => by rw [h j hj]

theorem CClose.congr {N D W a : ℕ} {xs : ℕ → EF} {u u' : ℕ → List EF} {cols : List EF[X]}
    (h : ∀ j < N, u j = u' j) (hc : CClose N D W xs a u cols) : CClose N D W xs a u' cols :=
  ⟨hc.1, hc.2.1, by rw [← CAgr_congr h]; exact hc.2.2⟩

/-- Columns close to a tree of two rows side by side: each side's are close to its row. -/
theorem CClose.split {N D W₁ W₂ a : ℕ} {xs : ℕ → EF} {u₁ u₂ : ℕ → List EF} {P₁ P₂ : List EF[X]}
    (h₁ : P₁.length = W₁) (hu : ∀ j < N, (u₁ j).length = W₁)
    (hc : CClose N D (W₁ + W₂) xs a (fun j => u₁ j ++ u₂ j) (P₁ ++ P₂)) :
    CClose N D W₁ xs a u₁ P₁ ∧ CClose N D W₂ xs a u₂ P₂ := by
  obtain ⟨hl, hd, ha⟩ := hc
  have hsub : ∀ j ∈ CAgr N xs (fun j => u₁ j ++ u₂ j) (P₁ ++ P₂),
      u₁ j = colLeaf P₁ (xs j) ∧ u₂ j = colLeaf P₂ (xs j) := fun j hj => by
    rw [mem_CAgr, colLeaf_append] at hj
    exact List.append_inj hj.2 (by rw [hu j hj.1, length_colLeaf, h₁])
  refine ⟨⟨h₁, fun p hp => hd p (List.mem_append_left _ hp), le_trans ha
      (Finset.card_le_card fun j hj => mem_CAgr.mpr ⟨(mem_CAgr.mp hj).1, (hsub j hj).1⟩)⟩,
    ⟨by rw [List.length_append] at hl; omega, fun p hp => hd p (List.mem_append_right _ hp),
      le_trans ha
        (Finset.card_le_card fun j hj => mem_CAgr.mpr ⟨(mem_CAgr.mp hj).1, (hsub j hj).2⟩)⟩⟩

/-! ## Folding -/

/-- Columns folded once: the first half and the second, combined. -/
noncomputable def foldCols (r : EF) (cols : List EF[X]) : List EF[X] :=
  List.zipWith (fun p q => C (1 - r) * p + C r * q) (cols.take (cols.length / 2))
    (cols.drop (cols.length / 2))

theorem colLeaf_foldCols (r : EF) (cols : List EF[X]) (x : EF) :
    colLeaf (foldCols r cols) x = bindFirst r (colLeaf cols x) := by
  simp only [colLeaf, foldCols, bindFirst, List.map_zipWith, List.length_map, ← List.map_take,
    ← List.map_drop, List.zipWith_map, eval_add, eval_mul, eval_C]

theorem length_foldCols (r : EF) {cols : List EF[X]} {W : ℕ} (h : cols.length = 2 * W) :
    (foldCols r cols).length = W := by
  simp only [foldCols, List.length_zipWith, List.length_take, List.length_drop]
  omega

/-- Columns folded at several challenges. -/
noncomputable def foldAll (cs : List EF) (cols : List EF[X]) : List EF[X] :=
  cs.foldl (fun c r => foldCols r c) cols

theorem foldAll_cons (c : EF) (cs : List EF) (cols : List EF[X]) :
    foldAll (c :: cs) cols = foldAll cs (foldCols c cols) := rfl

theorem foldAll_snoc (cs : List EF) (r : EF) (cols : List EF[X]) :
    foldAll (cs ++ [r]) cols = foldCols r (foldAll cs cols) := by
  simp [foldAll, List.foldl_append]

/-- **What the hiding opening's soundness asks of a code**, for trees of `N` rows at the points
`xs` and polynomials of degree below `D`: a tree is close to at most `ℓ` columns, and outside
`e` challenges all columns close to a tree folded once are the fold of columns close to the
tree. -/
structure ColCode (N D : ℕ) (xs : ℕ → EF) (a ℓ e : ℕ) : Prop where
  list : ∀ (W : ℕ) (u : ℕ → List EF), ∃ cs : List (List EF[X]), cs.length ≤ ℓ ∧
    ∀ P, CClose N D W xs a u P → P ∈ cs
  fold : ∀ (W : ℕ) (u : ℕ → List EF), (∀ j < N, (u j).length = 2 * W) →
    ∃ bad : Finset EF, bad.card ≤ e ∧ ∀ r ∉ bad, ∀ Q,
      CClose N D W xs a (fun j => bindFirst r (u j)) Q →
      ∃ P, CClose N D (2 * W) xs a u P ∧ foldCols r P = Q

theorem bindFirst_append (r : EF) {A B : List EF} (h : A.length = B.length) :
    bindFirst r (A ++ B) = List.zipWith (fun a b => (1 - r) * a + r * b) A B := by
  have h2 : (A ++ B).length / 2 = A.length := by rw [List.length_append]; omega
  rw [bindFirst, h2, List.take_left' rfl, List.drop_left' rfl]

/-- **A line**: outside the code's exceptions, columns close to one row plus a challenge times
another are such a combination of columns close to both rows. -/
theorem ColCode.line {N D a ℓ e : ℕ} {xs : ℕ → EF} (hc : ColCode N D xs a ℓ e) (W : ℕ)
    (u₀ u₁ : ℕ → List EF) (h₀ : ∀ j < N, (u₀ j).length = W) (h₁ : ∀ j < N, (u₁ j).length = W) :
    ∃ bad : Finset EF, bad.card ≤ e ∧ ∀ r ∉ bad, ∀ Q,
      CClose N D W xs a (fun j => List.zipWith (fun x y => x + r * y) (u₀ j) (u₁ j)) Q →
      ∃ P₀ P₁, P₀.length = W ∧ P₁.length = W ∧
        CClose N D (W + W) xs a (fun j => u₀ j ++ u₁ j) (P₀ ++ P₁) ∧
        Q = List.zipWith (fun p q => p + C r * q) P₀ P₁ := by
  obtain ⟨bad, hb, h⟩ := hc.fold W (fun j => u₀ j ++ List.zipWith (· + ·) (u₀ j) (u₁ j))
    fun j hj => by simp [h₀ j hj, h₁ j hj]; omega
  refine ⟨bad, hb, fun r hr Q hQ => ?_⟩
  obtain ⟨P, ⟨hPl, hPd, hPa⟩, rfl⟩ := h r hr Q (hQ.congr fun j hj => by
    rw [bindFirst_append r (by simp [h₀ j hj, h₁ j hj])]
    apply List.ext_getElem (by simp [h₀ j hj, h₁ j hj])
    intro i _ _
    simp only [List.getElem_zipWith]
    ring)
  have hlt : (P.take W).length = W := by rw [List.length_take]; omega
  have hld : (P.drop W).length = W := by rw [List.length_drop]; omega
  refine ⟨P.take W, List.zipWith (fun p q => q - p) (P.take W) (P.drop W), hlt, by simp; omega,
    ⟨by simp; omega, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hPd p (List.mem_of_mem_take hp)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      rw [List.getElem_zipWith]
      exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt
        (hPd _ (List.mem_of_mem_drop (List.getElem_mem _)))
        (hPd _ (List.mem_of_mem_take (List.getElem_mem _))))
  · refine le_trans hPa (Finset.card_le_card fun j hj => ?_)
    rw [mem_CAgr] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hsplit := hj.2
    rw [← List.take_append_drop W P, colLeaf_append] at hsplit
    obtain ⟨e₀, e₁⟩ := List.append_inj hsplit (by rw [h₀ j hj.1, length_colLeaf, hlt])
    rw [colLeaf_append, ← e₀]
    congr 1
    apply List.ext_getElem (by simp [h₁ j hj.1]; omega)
    intro i hi _
    have ei := congrArg (fun l => l[i]?) e₁
    have ei₀ := congrArg (fun l => l[i]?) e₀
    have hi' : i < W := by rw [h₁ j hj.1] at hi; exact hi
    simp only [colLeaf, List.getElem?_zipWith, List.getElem?_map,
      List.getElem?_eq_getElem (show i < (u₀ j).length by rw [h₀ j hj.1]; exact hi'),
      List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i < (P.take W).length by rw [hlt]; exact hi'),
      List.getElem?_eq_getElem (show i < (P.drop W).length by rw [hld]; exact hi'),
      Option.map_some, Option.some.injEq] at ei ei₀
    simp only [colLeaf, List.getElem_map, List.getElem_zipWith, eval_sub]
    rw [← ei, ← ei₀]
    ring
  · have h2 : P.length / 2 = W := by omega
    rw [foldCols, h2]
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_zipWith, map_sub, map_one]
    ring

/-! ## Columns close to a tree folded several times -/

/-- **Columns close to the tree folded so far come from columns close to the tree.** -/
def CLifts (N D k : ℕ) (xs : ℕ → EF) (a : ℕ) (u : ℕ → List EF) (cs : List EF) : Prop :=
  cs.length ≤ k → ∀ Q, CClose N D (2 ^ (k - cs.length)) xs a (fun j => bindAll cs (u j)) Q →
    ∃ P, CClose N D (2 ^ k) xs a u P ∧ foldAll cs P = Q

theorem clifts_nil (N D k : ℕ) (xs : ℕ → EF) (a : ℕ) (u : ℕ → List EF) :
    CLifts N D k xs a u [] :=
  fun _ Q hQ => ⟨Q, hQ, rfl⟩

theorem clifts_snoc {N D k a ℓ e : ℕ} {xs : ℕ → EF} (hc : ColCode N D xs a ℓ e)
    {u : ℕ → List EF} (hu : ∀ j < N, (u j).length = 2 ^ k) {cs : List EF}
    (h : CLifts N D k xs a u cs) :
    ∃ bad : Finset EF, bad.card ≤ e ∧ ∀ r ∉ bad, CLifts N D k xs a u (cs ++ [r]) := by
  by_cases hl : cs.length < k
  · obtain ⟨bad, hb, hbad⟩ := hc.fold (2 ^ (k - cs.length - 1)) (fun j => bindAll cs (u j))
      fun j hj => by
        rw [length_bindAll cs (hu j hj) hl.le, ← pow_succ']
        congr 1
        omega
    refine ⟨bad, hb, fun r hr _ Q hQ => ?_⟩
    have e1 : k - (cs ++ [r]).length = k - cs.length - 1 := by simp; omega
    rw [e1] at hQ
    simp only [bindAll_snoc] at hQ
    obtain ⟨P', hP', rfl⟩ := hbad r hr Q hQ
    rw [← pow_succ', show k - cs.length - 1 + 1 = k - cs.length by omega] at hP'
    obtain ⟨P, hP, rfl⟩ := h hl.le P' hP'
    exact ⟨P, hP, foldAll_snoc cs r P⟩
  · exact ⟨∅, by simp, fun r _ hlen => by simp at hlen; omega⟩

/-! ## The columns' messages, as a table -/

/-- A polynomial's table depends on its coefficients below `2^m`. -/
theorem unInv_congr : ∀ (m : ℕ) {p q : EF[X]}, (∀ i < 2 ^ m, p.coeff i = q.coeff i) →
    unInv m p = unInv m q
  | 0, p, q, h => by simp [unInv, h 0 (by norm_num)]
  | m + 1, p, q, h => by
    have h1 : ∀ i < 2 ^ m, (contract 2 p).coeff i = (contract 2 q).coeff i := fun i hi => by
      rw [coeff_contract (by norm_num), coeff_contract (by norm_num)]
      exact h _ (by rw [pow_succ]; omega)
    have h2 : ∀ i < 2 ^ m, (contract 2 (divX p)).coeff i = (contract 2 (divX q)).coeff i :=
      fun i hi => by
        rw [coeff_contract (by norm_num), coeff_contract (by norm_num), coeff_divX, coeff_divX]
        exact h _ (by rw [pow_succ]; omega)
    rw [unInv, unInv, unInv_congr m h1, unInv_congr m
      (p := contract 2 p + contract 2 (divX p)) (q := contract 2 q + contract 2 (divX q))
      fun i hi => by
        rw [coeff_add, coeff_add, h1 i hi, h2 i hi]]

/-- The table is linear in the polynomial. -/
theorem unInv_lin (a b : EF) : ∀ (m : ℕ) (p q : EF[X]),
    unInv m (C a * p + C b * q) = List.zipWith (fun x y => a * x + b * y) (unInv m p) (unInv m q)
  | 0, p, q => by simp [unInv]
  | m + 1, p, q => by
    have hc : contract 2 (C a * p + C b * q) = C a * contract 2 p + C b * contract 2 q := by
      ext n
      simp only [coeff_contract (show (2 : ℕ) ≠ 0 by norm_num), coeff_add, coeff_C_mul]
    have hd : contract 2 (divX (C a * p + C b * q))
        = C a * contract 2 (divX p) + C b * contract 2 (divX q) := by
      ext n
      simp only [coeff_contract (show (2 : ℕ) ≠ 0 by norm_num), coeff_add, coeff_C_mul,
        coeff_divX]
    rw [unInv, hc, hd, show C a * contract 2 p + C b * contract 2 q
        + (C a * contract 2 (divX p) + C b * contract 2 (divX q))
      = C a * (contract 2 p + contract 2 (divX p)) + C b * (contract 2 q + contract 2 (divX q)) by
        ring, unInv_lin a b m, unInv_lin a b m, unInv, unInv,
      List.zipWith_append (by rw [length_unInv, length_unInv])]

/-- **The table of the columns' messages**: each column's coefficients below `2^m`, as the
table of a polynomial of `m` variables, one after the other. -/
noncomputable def colTable (m : ℕ) (cols : List EF[X]) : List EF := cols.flatMap (unInv m)

theorem colTable_append (m : ℕ) (A B : List EF[X]) :
    colTable m (A ++ B) = colTable m A ++ colTable m B := by
  simp [colTable]

theorem length_colTable (m : ℕ) : ∀ cols : List EF[X],
    (colTable m cols).length = cols.length * 2 ^ m
  | [] => by simp [colTable]
  | p :: cols => by
    have := length_colTable m cols
    simp only [colTable, List.flatMap_cons, List.length_append, length_unInv, List.length_cons]
      at this ⊢
    rw [this]
    ring

theorem colTable_zipWith (m : ℕ) (a b : EF) : ∀ l₁ l₂ : List EF[X], l₁.length = l₂.length →
    colTable m (List.zipWith (fun p q => C a * p + C b * q) l₁ l₂)
      = List.zipWith (fun x y => a * x + b * y) (colTable m l₁) (colTable m l₂)
  | [], [], _ => rfl
  | p :: l₁, q :: l₂, h => by
    have ih := colTable_zipWith m a b l₁ l₂ (by simpa using h)
    simp only [colTable, List.zipWith_cons_cons, List.flatMap_cons] at ih ⊢
    rw [unInv_lin, List.zipWith_append (by rw [length_unInv, length_unInv]), ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **Folding the columns binds the first variable of their table.** -/
theorem colTable_foldCols (m : ℕ) (r : EF) {cols : List EF[X]} {W : ℕ} (h : cols.length = 2 * W) :
    colTable m (foldCols r cols) = bindFirst r (colTable m cols) := by
  have h2 : cols.length / 2 = W := by omega
  have hlt : (colTable m (cols.take W)).length = W * 2 ^ m := by
    rw [length_colTable, List.length_take]
    congr 1
    omega
  have hl : (colTable m cols).length / 2 = W * 2 ^ m := by
    rw [length_colTable, h, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  have hsplit : colTable m cols = colTable m (cols.take W) ++ colTable m (cols.drop W) := by
    rw [← colTable_append, List.take_append_drop]
  rw [foldCols, h2, colTable_zipWith _ _ _ _ _ (by simp; omega), bindFirst, hl]
  conv_rhs => rw [hsplit, List.take_left' hlt, List.drop_left' hlt]

theorem colTable_foldAll (m : ℕ) : ∀ (cs : List EF) (s : ℕ) (cols : List EF[X]),
    cols.length = 2 ^ (cs.length + s) →
    colTable m (foldAll cs cols) = bindAll cs (colTable m cols) ∧ (foldAll cs cols).length = 2 ^ s
  | [], s, cols, h => ⟨rfl, by simpa [foldAll] using h⟩
  | c :: cs, s, cols, h => by
    have h' : cols.length = 2 * 2 ^ (cs.length + s) := by
      rw [h, List.length_cons, ← pow_succ']
      congr 1
      omega
    obtain ⟨e, hl⟩ := colTable_foldAll m cs s (foldCols c cols) (length_foldCols c h')
    exact ⟨by rw [foldAll_cons, e, colTable_foldCols m c h']; rfl, hl⟩

theorem colTable_singleton (m : ℕ) (p : EF[X]) : colTable m [p] = unInv m p := by
  simp [colTable]

end ZkLeanVM.Whir
