module

public import LeanVM.Poly

@[expose] public section

/-!
# A table that evaluates to zero at a drawn point is zero

A table is its multilinear extension's values (`evalML_injective`), and at a point of zeros and
ones the extension is an entry of the table (`evalML_bool`).

A function affine in each coordinate that does not vanish everywhere does not vanish at a point
whose coordinates are drawn one by one, **in any order**, none of them bad (`drawAvoids_ne`); a
coordinate has at most one bad value, fixed by the coordinates drawn before it
(`card_drawBad_le`). The GKR hands on a point whose coordinates are not drawn first to last.

Sums over the cube: of a function of the reversed point, and of a function that is the product
of the first coordinates times a function of the last.
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier Polynomial

/-! ## A table and its extension -/

/-- **Two tables with the same multilinear extension are equal.** -/
theorem evalML_injective : ∀ (h : ℕ) {A B : List EF}, A.length = 2 ^ h → B.length = 2 ^ h →
    (∀ x : List EF, x.length = h → evalMultilinearByEvals A x = evalMultilinearByEvals B x) →
    A = B
  | 0, A, B, hA, hB, heq => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hA)
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hB)
    simpa [evalML_nil] using heq [] rfl
  | h + 1, A, B, hA, hB, heq => by
    have hbind : ∀ p : EF, bindFirst p A = bindFirst p B := fun p =>
      evalML_injective h (length_bindFirst p hA) (length_bindFirst p hB) fun x hx => by
        have := heq (p :: x) (by simp [hx])
        rwa [evalML_cons p (by rw [hx]; exact hA), evalML_cons p (by rw [hx]; exact hB)] at this
    exact eq_of_bindFirst_eq hA hB zero_ne_one (hbind 0) (hbind 1)

/-- **At a point of zeros and ones, the extension is an entry of the table**, the same entry
for every table. -/
theorem evalML_bool : ∀ {y : List EF}, IsBool y → ∃ r < 2 ^ y.length, ∀ T : List EF,
    T.length = 2 ^ y.length → evalMultilinearByEvals T y = T.getD r 0
  | [], _ => ⟨0, by simp, fun T hT => by
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hT)
      simp [evalML_nil]⟩
  | b :: y, hy => by
    obtain ⟨r, hr, hT⟩ := evalML_bool (y := y) fun c hc => hy c (List.mem_cons_of_mem _ hc)
    have h2 : 2 ^ (b :: y).length = 2 * 2 ^ y.length := by
      rw [List.length_cons, pow_succ, mul_comm]
    rcases hy b List.mem_cons_self with rfl | rfl
    · refine ⟨r, by omega, fun T hlen => ?_⟩
      rw [evalML_cons 0 hlen, hT _ (length_bindFirst 0 hlen)]
      have hr' : r < T.length / 2 := by omega
      simp [bindFirst, List.getD, List.getElem?_zipWith, hr',
        show r < T.length by omega, show T.length / 2 + r < T.length by omega]
    · refine ⟨2 ^ y.length + r, by omega, fun T hlen => ?_⟩
      rw [evalML_cons 1 hlen, hT _ (length_bindFirst 1 hlen)]
      have hhalf : T.length / 2 = 2 ^ y.length := by omega
      simp [bindFirst, List.getD, List.getElem?_zipWith, hr, hhalf,
        show r < T.length by omega, show 2 ^ y.length + r < T.length by omega]

/-! ## Coordinates drawn in any order -/

/-- `f` does not vanish for some point that has the coordinates `drawn` of `z`. -/
def Possible (f : List EF → EF) (z : List EF) (drawn : List ℕ) : Prop :=
  ∃ x : List EF, x.length = z.length ∧ (∀ i ∈ drawn, x[i]? = z[i]?) ∧ f x ≠ 0

/-- No coordinate of `z`, drawn in the order `order` after `drawn`, is bad: none makes `f`
vanish for every value of the coordinates not drawn yet, unless it already did. -/
def DrawAvoids (f : List EF → EF) (z : List EF) : (drawn order : List ℕ) → Prop
  | _, [] => True
  | drawn, i :: rest =>
    (Possible f z drawn → Possible f z (i :: drawn)) ∧ DrawAvoids f z (i :: drawn) rest

/-- **A function that does not vanish everywhere does not vanish at a point no coordinate of
which is bad**, the coordinates drawn in any order. -/
theorem drawAvoids_ne {f : List EF → EF} {z : List EF} : ∀ (order drawn : List ℕ),
    Possible f z drawn → DrawAvoids f z drawn order →
    (∀ i < z.length, i ∈ drawn ∨ i ∈ order) → f z ≠ 0
  | [], drawn, hpos, _, hall => by
    obtain ⟨x, hlen, hx, hne⟩ := hpos
    have : x = z := List.ext_getElem? fun i => by
      rcases Nat.lt_or_ge i z.length with hi | hi
      · exact hx i ((hall i hi).resolve_right List.not_mem_nil)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none hi]
    rwa [this] at hne
  | i :: rest, drawn, hpos, hav, hall =>
    drawAvoids_ne rest (i :: drawn) (hav.1 hpos) hav.2 fun j hj => by
      rcases hall j hj with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h

/-- **The order LogUp's point is drawn in**: the GKR's last sumcheck binds the coordinates before
the last, the last of them first, then the line's challenge is the last coordinate. -/
def drawOrder (n : ℕ) : List ℕ := (List.range (n - 1)).reverse ++ [n - 1]

theorem mem_drawOrder {n i : ℕ} (hi : i < n) : i ∈ drawOrder n := by
  simp only [drawOrder, List.mem_append, List.mem_reverse, List.mem_range, List.mem_singleton]
  omega

open scoped Classical in
/-- **The bad values of coordinate `i`**, the coordinates `drawn` of `z` drawn before it. -/
noncomputable def drawBad (f : List EF → EF) (z : List EF) (drawn : List ℕ) (i : ℕ) : Finset EF :=
  Finset.univ.filter fun c => Possible f z drawn ∧ ¬Possible f (z.set i c) (i :: drawn)

/-- A coordinate that is not bad keeps `f` from vanishing everywhere. -/
theorem possible_of_not_mem_drawBad {f : List EF → EF} {z : List EF} {drawn : List ℕ} {i : ℕ}
    (hi : i < z.length) (h : z[i] ∉ drawBad f z drawn i) (hpos : Possible f z drawn) :
    Possible f z (i :: drawn) := by
  simp only [drawBad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at h
  simpa using h hpos

/-- **A coordinate has at most one bad value**, `f` affine in it. -/
theorem card_drawBad_le {f : List EF → EF}
    (hf : ∀ pre suf : List EF, ∃ a b : EF, ∀ c, f (pre ++ c :: suf) = a + b * c) (z : List EF)
    {drawn : List ℕ} {i : ℕ} (hi : i < z.length) (hnot : i ∉ drawn) :
    (drawBad f z drawn i).card ≤ 1 := by
  classical
  by_cases hpos : Possible f z drawn
  · obtain ⟨x, hlen, hx, hne⟩ := hpos
    have hix : i < x.length := by omega
    have hsplit : ∀ c : EF, x.set i c = x.take i ++ c :: x.drop (i + 1) := fun c => by
      simp [List.set_eq_take_append_cons_drop, hix]
    have hxx : x.take i ++ x[i] :: x.drop (i + 1) = x := by
      rw [← hsplit, List.set_getElem_self]
    refine (Finset.card_le_card ?_).trans
      (card_coordBad_le (hf (x.take i) (x.drop (i + 1))) (x := x[i]) (by rwa [hxx]))
    intro c hc
    simp only [drawBad, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [coordBad, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hne'
    refine hc.2 ⟨x.set i c, by simp [hlen], fun j hj => ?_, by rwa [hsplit]⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · simp [hix, hi]
    · have hji : i ≠ j := fun h => hnot (h ▸ hj)
      rw [List.getElem?_set_ne hji, List.getElem?_set_ne hji]
      exact hx j hj
  · refine le_trans (le_of_eq ?_) (Nat.zero_le 1)
    rw [Finset.card_eq_zero, drawBad, Finset.filter_eq_empty_iff]
    intro c _ h
    exact hpos h.1

/-! ## Sums over the cube -/

theorem cubeSum_zero (k : ℕ) : cubeSum k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cubeSum, ih]

/-- The sum over the cube of a function of the reversed point. -/
theorem cubeSum_reverse : ∀ (k : ℕ) (f : List EF → EF),
    cubeSum k (fun y => f y.reverse) = cubeSum k f
  | 0, _ => rfl
  | k + 1, f => by
    rw [cubeSum_snoc k f, cubeSum_add, cubeSum,
      ← cubeSum_reverse k (fun y => f (y ++ [0])), ← cubeSum_reverse k (fun y => f (y ++ [1]))]
    simp only [List.reverse_cons]

/-- The sum over the cube of the product of the first `a` coordinates times a function of the
others: the function's sum, the first coordinates all one. -/
theorem cubeSum_prefix (h : ℕ) (F : List EF → EF) : ∀ a : ℕ,
    cubeSum (h + a) (fun x => Verifier.prod (x.take a) * F (x.drop a)) = cubeSum h F
  | 0 => by simp [prod_eq]
  | a + 1 => by
    show cubeSum (h + a) _ + cubeSum (h + a) _ = _
    simp only [List.take_succ_cons, List.drop_succ_cons, prod_eq, List.prod_cons, zero_mul,
      one_mul]
    rw [cubeSum_zero, zero_add]
    simpa [prod_eq] using cubeSum_prefix h F a

/-! ## Polynomials in each coordinate -/

theorem DegLE.reverse {d : ℕ} {g : List EF → EF} (h : DegLE d g) :
    DegLE d fun y => g y.reverse := by
  intro pre suf
  obtain ⟨p, hp, he⟩ := h suf.reverse pre.reverse
  exact ⟨p, hp, fun c => by simp [he]⟩

/-- The product of the first coordinates times a function of the last `h`. -/
theorem DegLE.prefix {d : ℕ} {G : List EF → EF} (hG : DegLE d G) (hd : 1 ≤ d) (h : ℕ) :
    DegLE d fun x => Verifier.prod (x.take (x.length - h)) * G (x.drop (x.length - h)) := by
  intro pre suf
  set a := (pre ++ 0 :: suf).length - h with ha
  have hlen : ∀ c : EF, (pre ++ c :: suf).length - h = a := fun c => by simp [ha]
  rcases Nat.lt_or_ge pre.length a with hlt | hge
  · -- the coordinate is one of the first
    obtain ⟨m, hm⟩ : ∃ m, a = pre.length + (m + 1) := ⟨a - pre.length - 1, by omega⟩
    refine ⟨C (pre.prod * (suf.take m).prod * G (suf.drop m)) * X,
      (natDegree_C_mul_le _ _).trans (by simpa), ?_⟩
    intro c
    have h1 : (pre ++ c :: suf).take a = pre ++ c :: suf.take m := by
      rw [hm, List.take_length_add_append, List.take_succ_cons]
    have h2 : (pre ++ c :: suf).drop a = suf.drop m := by
      rw [hm, List.drop_length_add_append, List.drop_succ_cons]
    beta_reduce
    rw [hlen, h1, h2, prod_eq]
    simp only [eval_mul, eval_C, eval_X, List.prod_append, List.prod_cons]
    ring
  · -- the coordinate is one of the last
    obtain ⟨p, hp, he⟩ := hG (pre.drop a) suf
    refine ⟨C (pre.take a).prod * p, (natDegree_C_mul_le _ _).trans hp, ?_⟩
    intro c
    have h1 : (pre ++ c :: suf).take a = pre.take a := by
      rw [List.take_append, show a - pre.length = 0 by omega, List.take_zero, List.append_nil]
    have h2 : (pre ++ c :: suf).drop a = pre.drop a ++ c :: suf := by
      rw [List.drop_append, show a - pre.length = 0 by omega, List.drop_zero]
    beta_reduce
    rw [hlen, h1, h2, prod_eq, eval_mul, eval_C, he]

end LeanVM
