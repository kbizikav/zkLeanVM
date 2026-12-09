module

public import ZkLeanVM.Whir.Uni
public import ZkLeanVM.Weights
public import ZkLeanVM.Fs.Kept

@[expose] public section

/-!
# The opening's code, leaf by leaf

A tree of the opening holds, at the index `j`, a leaf of `2^s` cells. An honest leaf is that of a
polynomial `P` of `s + m` variables: the cell `b` is the extension of `P`'s block `b` at the
powers of the index's point (`encLeaf`). Folding a leaf at a challenge binds the polynomial's
first variable (`bindFirst_encLeaf`), and a leaf folded at all its challenges is the bound
polynomial's value at the point (`bindAll_eq_encLeaf_iff`).

`Agr` is where a tree holds a polynomial's leaves, and `RoundCode` is what the opening's
soundness asks of the code, for a threshold `a` on the agreement: a tree is close to at most `ℓ`
polynomials (`list`), and outside `e` challenges every polynomial close to the folded tree is the
fold of one close to the tree (`level`).
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs

/-- **The leaf of a polynomial** of `s + m` variables at a point: its `2^s` blocks, each at the
point's powers. -/
def encLeaf (m s : ℕ) (P : List EF) (x : EF) : List EF :=
  (List.range (2 ^ s)).map fun b =>
    evalMultilinearByEvals (blockAt P m b) (expandFromUnivariate x m)

theorem length_encLeaf (m s : ℕ) (P : List EF) (x : EF) : (encLeaf m s P x).length = 2 ^ s := by
  simp [encLeaf]

theorem blockAt_zero {Q : List EF} {m : ℕ} (h : Q.length = 2 ^ m) : blockAt Q m 0 = Q := by
  rw [← take_drop_eq_blockAt (by rw [h]; omega), Nat.zero_mul, List.drop_zero,
    List.take_of_length_le h.le]

/-- A polynomial with nothing left to fold has one cell: its value at the point's powers. -/
theorem encLeaf_zero {Q : List EF} {m : ℕ} (h : Q.length = 2 ^ m) (x : EF) :
    encLeaf m 0 Q x = [evalMultilinearByEvals Q (expandFromUnivariate x m)] := by
  simp [encLeaf, blockAt_zero h]

theorem getD_bindFirst (r : EF) {P : List EF} {n i : ℕ} (hP : P.length = 2 ^ (n + 1))
    (hi : i < 2 ^ n) :
    (bindFirst r P).getD i 0 = (1 - r) * P.getD i 0 + r * P.getD (2 ^ n + i) 0 := by
  have h2 : P.length = 2 * 2 ^ n := by rw [hP, pow_succ, mul_comm]
  have hhalf : P.length / 2 = 2 ^ n := by omega
  have hl : i < (bindFirst r P).length := by rw [length_bindFirst r hP]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [bindFirst, List.getElem_zipWith, List.getElem_take, List.getElem_drop, hhalf]

theorem blockAt_bindFirst (r : EF) {P : List EF} {m s b : ℕ} (hP : P.length = 2 ^ (s + 1 + m))
    (hb : b < 2 ^ s) :
    blockAt (bindFirst r P) m b
      = List.zipWith (fun a c => (1 - r) * a + r * c) (blockAt P m b) (blockAt P m (2 ^ s + b)) := by
  have hP' : P.length = 2 ^ (s + m + 1) := by rw [hP]; congr 1; omega
  apply List.ext_getElem
  · simp [length_blockAt]
  · intro i h1 _
    rw [length_blockAt] at h1
    have hlt : b * 2 ^ m + i < 2 ^ (s + m) := by
      rw [pow_add]
      calc b * 2 ^ m + i < b * 2 ^ m + 2 ^ m := by omega
        _ = (b + 1) * 2 ^ m := by ring
        _ ≤ 2 ^ s * 2 ^ m := Nat.mul_le_mul_right _ hb
    have e := getD_bindFirst r hP' hlt
    simp only [blockAt, List.getElem_zipWith, List.getElem_map, List.getElem_range]
    rw [e]
    congr 3
    rw [pow_add]
    ring

/-- **Folding a leaf binds the polynomial's first variable.** -/
theorem bindFirst_encLeaf (r : EF) {P : List EF} {m s : ℕ} (hP : P.length = 2 ^ (s + 1 + m))
    (x : EF) : bindFirst r (encLeaf m (s + 1) P x) = encLeaf m s (bindFirst r P) x := by
  have hl : (encLeaf m (s + 1) P x).length = 2 * 2 ^ s := by
    rw [length_encLeaf, pow_succ, mul_comm]
  apply List.ext_getElem
  · rw [length_bindFirst r (length_encLeaf m (s + 1) P x), length_encLeaf]
  · intro i h1 h2
    rw [length_encLeaf] at h2
    have hhalf : 2 ^ (s + 1) / 2 = 2 ^ s := by rw [pow_succ]; omega
    rw [show (encLeaf m s (bindFirst r P) x)[i] = evalMultilinearByEvals
        (blockAt (bindFirst r P) m i) (expandFromUnivariate x m) by simp [encLeaf],
      blockAt_bindFirst r hP h2,
      evalML_zipWith _ _ _ _ _ (by rw [length_blockAt, length_blockAt])]
    simp only [bindFirst, List.getElem_zipWith, List.getElem_take, List.getElem_drop]
    simp only [encLeaf, List.getElem_map, List.getElem_range, List.length_map, List.length_range,
      hhalf]

theorem bindAll_cons (c : EF) (cs A : List EF) : bindAll (c :: cs) A = bindAll cs (bindFirst c A) :=
  rfl

/-- A leaf folded at several challenges is the bound polynomial's leaf. -/
theorem bindAll_encLeaf (m : ℕ) (x : EF) : ∀ (cs : List EF) (s : ℕ) (P : List EF),
    P.length = 2 ^ (cs.length + s + m) →
    bindAll cs (encLeaf m (cs.length + s) P x) = encLeaf m s (bindAll cs P) x
  | [], s, P, _ => by simp [bindAll]
  | c :: cs, s, P, hP => by
    have hP' : P.length = 2 ^ (cs.length + s + 1 + m) := by
      rw [hP, List.length_cons]; congr 1; omega
    rw [bindAll_cons, bindAll_cons, List.length_cons,
      show cs.length + 1 + s = cs.length + s + 1 by omega, bindFirst_encLeaf c hP',
      bindAll_encLeaf m x cs s _ (by
        rw [length_bindFirst c (k := cs.length + s + m) (by rw [hP']; congr 1; omega)])]

/-- A table bound at all its coordinates is its extension's value. -/
theorem bindAll_eq_singleton : ∀ (cs T : List EF), T.length = 2 ^ cs.length →
    bindAll cs T = [evalMultilinearByEvals T cs]
  | [], T, h => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using h)
    rfl
  | c :: cs, T, h => by
    rw [bindAll_cons, bindAll_eq_singleton cs _ (length_bindFirst c h), evalML_cons c h]

/-- The extension of a table bound at its first coordinates. -/
theorem evalML_bindAll : ∀ (cs y T : List EF), T.length = 2 ^ (cs.length + y.length) →
    evalMultilinearByEvals (bindAll cs T) y = evalMultilinearByEvals T (cs ++ y)
  | [], _, _, _ => rfl
  | c :: cs, y, T, h => by
    have h' : T.length = 2 ^ ((cs ++ y).length + 1) := by
      rw [h, List.length_cons, List.length_append]; congr 1; omega
    rw [bindAll_cons, List.cons_append, evalML_cons c h',
      evalML_bindAll cs y _ (by rw [length_bindFirst c h', List.length_append])]

/-- **A leaf folded at all its challenges is the bound polynomial's leaf** exactly when its
value there is the polynomial's at the challenges and the point's powers. -/
theorem bindAll_eq_encLeaf_iff {m : ℕ} {cs leaf P : List EF} (hl : leaf.length = 2 ^ cs.length)
    (hP : P.length = 2 ^ (cs.length + m)) (x : EF) :
    bindAll cs leaf = encLeaf m 0 (bindAll cs P) x ↔
      evalMultilinearByEvals leaf cs
        = evalMultilinearByEvals P (cs ++ expandFromUnivariate x m) := by
  rw [bindAll_eq_singleton cs leaf hl,
    encLeaf_zero (by rw [length_bindAll cs hP (by omega), Nat.add_sub_cancel_left]),
    evalML_bindAll cs _ P (by rw [length_expand, hP])]
  simp

/-! ## Agreement -/

/-- **Where a tree holds a polynomial's leaves**, among the indices below `N`. -/
def Agr (N m s : ℕ) (xs : ℕ → EF) (u : ℕ → List EF) (P : List EF) : Finset ℕ :=
  open Classical in (Finset.range N).filter fun j => u j = encLeaf m s P (xs j)

theorem mem_Agr {N m s : ℕ} {xs : ℕ → EF} {u : ℕ → List EF} {P : List EF} {j : ℕ} :
    j ∈ Agr N m s xs u P ↔ j < N ∧ u j = encLeaf m s P (xs j) := by
  simp [Agr]

/-- **A polynomial close to a tree**: it has the tree's number of variables, and the tree holds
at least `a` of its leaves. -/
def Close (N m s : ℕ) (xs : ℕ → EF) (a : ℕ) (u : ℕ → List EF) (P : List EF) : Prop :=
  P.length = 2 ^ (s + m) ∧ a ≤ (Agr N m s xs u P).card

/-- **What the opening's soundness asks of a round's code**, for trees of `N` leaves at the
points `xs` and polynomials of `m` variables once folded: a tree is close to at most `ℓ`
polynomials, and outside `e` challenges every polynomial close to a tree folded once is the fold
of a polynomial close to the tree. -/
structure RoundCode (N m : ℕ) (xs : ℕ → EF) (a ℓ e : ℕ) : Prop where
  list : ∀ (s : ℕ) (u : ℕ → List EF), ∃ cs : List (List EF), cs.length ≤ ℓ ∧
    ∀ P, Close N m s xs a u P → P ∈ cs
  level : ∀ (s : ℕ) (u : ℕ → List EF), (∀ j < N, (u j).length = 2 ^ (s + 1)) →
    ∃ bad : Finset EF, bad.card ≤ e ∧ ∀ r ∉ bad, ∀ Q,
      Close N m s xs a (fun j => bindFirst r (u j)) Q →
      ∃ P, Close N m (s + 1) xs a u P ∧ bindFirst r P = Q

/-- **Folding at several challenges**: outside `e` values of the next challenge, every polynomial
close to the tree folded once more is the fold of one close to the tree folded so far. -/
theorem RoundCode.step {N m : ℕ} {xs : ℕ → EF} {a ℓ e : ℕ} (hc : RoundCode N m xs a ℓ e)
    (s : ℕ) (u : ℕ → List EF) (cs : List EF)
    (hu : ∀ j < N, (u j).length = 2 ^ (cs.length + (s + 1))) :
    ∃ bad : Finset EF, bad.card ≤ e ∧ ∀ r ∉ bad, ∀ Q,
      Close N m s xs a (fun j => bindAll (cs ++ [r]) (u j)) Q →
      ∃ P, Close N m (s + 1) xs a (fun j => bindAll cs (u j)) P ∧ bindFirst r P = Q := by
  obtain ⟨bad, hb, h⟩ := hc.level s (fun j => bindAll cs (u j)) fun j hj => by
    rw [length_bindAll cs (hu j hj) (by omega), Nat.add_sub_cancel_left]
  exact ⟨bad, hb, fun r hr Q hQ => h r hr Q (by simpa only [bindAll_snoc] using hQ)⟩

end ZkLeanVM.Whir
