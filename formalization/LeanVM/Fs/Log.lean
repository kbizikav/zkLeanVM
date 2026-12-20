module

public import LeanVM.Fs.States

@[expose] public section

/-!
# A log without accidents

The sponge and the Merkle trees read three values off an edge `(x, π x)` of the permutation: the
capacity of `π x` (the sponge's next capacity), its rate (a challenge, or a leaf's digest), and
the capacity of `π x` plus that of `x` (a node's digest). A fresh `π x` makes these three *new*:
different from every value of the edges before it, from the halves of `x`, and from the
capacities a hash starts from (`FwdOK`). A fresh `π⁻¹ y` makes the halves of `x` new (`InvOK`).
A log *fails* when an edge is neither (`NoFail`); a fresh answer fails with probability about
`15 n / P^8` on a log of `n` edges (`ex_fwd_fail`, `ex_inv_fail`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm

/-- An edge `(x, π x)` of the permutation. -/
abbrev Edge : Type := PoseidonState × PoseidonState

def capX (e : Edge) : List F := capOf e.1
def rateX (e : Edge) : List F := rateOf e.1
def capY (e : Edge) : List F := capOf e.2
def rateY (e : Edge) : List F := rateOf e.2

/-- The digest of a node: the capacity of `π x` plus that of `x`. -/
def dig (e : Edge) : List F := List.zipWith (· + ·) (capY e) (capX e)

/-- The values of an edge. -/
def vals (e : Edge) : List (List F) := [capX e, rateX e, capY e, rateY e, dig e]

/-- The values an edge makes. -/
def news (e : Edge) : List (List F) := [capY e, rateY e, dig e]

theorem news_sub_vals {e : Edge} {v : List F} (h : v ∈ news e) : v ∈ vals e := by
  simp only [news, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [vals, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem capX_mem_vals (e : Edge) : capX e ∈ vals e := by simp [vals]
theorem rateX_mem_vals (e : Edge) : rateX e ∈ vals e := by simp [vals]

/-- A capacity a hash starts from: all zero after its first element. -/
def IVform (v : List F) : Prop := ∃ a : F, v = a :: List.replicate 7 0

/-- What an edge makes is new to the edge itself. -/
def Sane (e : Edge) : Prop :=
  (∀ v ∈ news e, ¬ IVform v ∧ v ≠ capX e ∧ v ≠ rateX e) ∧ capY e ≠ rateY e ∧ rateY e ≠ dig e

/-- **A forward edge without accident**: what it makes is new. -/
def FwdOK (E : Edges) (e : Edge) : Prop := Sane e ∧ ∀ e' ∈ E, ∀ v ∈ news e, v ∉ vals e'

/-- **An inverse edge without accident**: the halves of `x` are new. -/
def InvOK (E : Edges) (e : Edge) : Prop :=
  ¬ IVform (capX e) ∧ ∀ e' ∈ E, capX e ∉ vals e' ∧ rateX e ∉ vals e'

/-- **A log without accident**: each edge, on the edges before it, is a forward or an inverse edge
without accident, at a new point. -/
def NoFail : Edges → Prop
  | [] => True
  | e :: E => (FwdOK E e ∨ InvOK E e) ∧ e.1 ∉ E.map Prod.fst ∧ NoFail E

/-! ## Counting states -/

/-- The number of states in `A`. -/
noncomputable def cnt (A : PoseidonState → Prop) : ℚ :=
  open Classical in ∑ y, if A y then 1 else 0

theorem cnt_nonneg (A : PoseidonState → Prop) : 0 ≤ cnt A := by
  classical
  unfold cnt
  exact Finset.sum_nonneg fun y _ => by split <;> norm_num

theorem cnt_mono {A B : PoseidonState → Prop} (h : ∀ y, A y → B y) : cnt A ≤ cnt B := by
  classical
  unfold cnt
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hA : A y
  · rw [ite_eq_left hA, ite_eq_left (h y hA)]
  · rw [ite_eq_right hA]; split <;> norm_num

theorem cnt_or_le (A B : PoseidonState → Prop) : cnt (fun y => A y ∨ B y) ≤ cnt A + cnt B := by
  classical
  unfold cnt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hA : A y <;> by_cases hB : B y <;> simp [hA, hB]

theorem cnt_false : cnt (fun _ => False) = 0 := by
  classical
  unfold cnt
  simp

theorem cnt_exists_mem_le {β : Type} (L : List β) (A : β → PoseidonState → Prop) (K : ℚ)
    (hK : ∀ w ∈ L, cnt (A w) ≤ K) : cnt (fun y => ∃ w ∈ L, A w y) ≤ L.length * K := by
  induction L with
  | nil =>
    simp [cnt_false]
  | cons a L ih =>
    have h1 : cnt (fun y => ∃ w ∈ a :: L, A w y) ≤ cnt (fun y => A a y ∨ ∃ w ∈ L, A w y) :=
      cnt_mono fun y h => by simpa using h
    have h2 := cnt_or_le (A a) (fun y => ∃ w ∈ L, A w y)
    have h3 := ih fun w hw => hK w (List.mem_cons_of_mem _ hw)
    have h4 := hK a List.mem_cons_self
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- The probability that a fresh state is in `A`: at most the number of states in `A` over the
number of states left. -/
theorem ex_fresh_ind_le (used : List PoseidonState) (hused : used.length < stateCount)
    (A : PoseidonState → Prop) :
    Ex (freshState used) (fun y => open Classical in if A y then (1 : ℚ) else 0)
      ≤ cnt A / ((stateCount : ℚ) - used.length) :=
  ex_freshState_le_sum used hused _ fun s => by split <;> norm_num

/-- A state's capacity, as a function. -/
def capH (s : PoseidonState) : Half := (splitEquiv s).1

/-- A state's rate, as a function. -/
def rateH (s : PoseidonState) : Half := (splitEquiv s).2

theorem capOf_eq (s : PoseidonState) : capOf s = List.ofFn (capH s) := by
  have := capOf_split (splitEquiv s).1 (splitEquiv s).2
  simpa [capH] using this

theorem rateOf_eq (s : PoseidonState) : rateOf s = List.ofFn (rateH s) := by
  have := rateOf_split (splitEquiv s).1 (splitEquiv s).2
  simpa [rateH] using this

theorem capOf_length (s : PoseidonState) : (capOf s).length = 8 := by simp [capOf_eq]
theorem rateOf_length (s : PoseidonState) : (rateOf s).length = 8 := by simp [rateOf_eq]

theorem sum_ind_le_one {α β : Type} [Fintype α] (φ : α → β) (hφ : Function.Injective φ) (w : β) :
    (open Classical in ∑ c, if φ c = w then (1 : ℚ) else 0) ≤ 1 := by
  classical
  rw [Finset.sum_boole]
  have : (Finset.univ.filter fun c => φ c = w).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      hφ (by rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
  exact_mod_cast this

theorem cnt_split (A : PoseidonState → Prop) :
    cnt A = open Classical in ∑ c : Half, ∑ r : Half,
      if A (splitEquiv.symm (c, r)) then (1 : ℚ) else 0 := by
  unfold cnt
  exact sum_states _

theorem capH_symm (c r : Half) : capH (splitEquiv.symm (c, r)) = c := by simp [capH]
theorem rateH_symm (c r : Half) : rateH (splitEquiv.symm (c, r)) = r := by simp [rateH]

/-- For each capacity, at most one rate: at most `P^8` states. -/
theorem cnt_rate_le {β : Type} (ψ : Half → β) (hψ : Function.Injective ψ) (χ : Half → β) :
    cnt (fun y => ψ (rateH y) = χ (capH y)) ≤ (P : ℚ) ^ 8 := by
  classical
  rw [cnt_split]
  simp only [capH_symm, rateH_symm]
  calc (∑ c : Half, ∑ r : Half, if ψ r = χ c then (1 : ℚ) else 0)
      ≤ ∑ _c : Half, (1 : ℚ) := Finset.sum_le_sum fun c _ => sum_ind_le_one ψ hψ (χ c)
    _ = (P : ℚ) ^ 8 := by
      rw [Finset.sum_const, Finset.card_univ, card_half, nsmul_eq_mul, Nat.cast_pow, mul_one]

/-- For at most one capacity, every rate: at most `P^8` states. -/
theorem cnt_cap_le {β : Type} (φ : Half → β) (hφ : Function.Injective φ) (w : β) :
    cnt (fun y => φ (capH y) = w) ≤ (P : ℚ) ^ 8 := by
  classical
  rw [cnt_split]
  simp only [capH_symm]
  rw [Finset.sum_comm]
  calc (∑ _r : Half, ∑ c : Half, if φ c = w then (1 : ℚ) else 0)
      ≤ ∑ _r : Half, (1 : ℚ) := Finset.sum_le_sum fun r _ => sum_ind_le_one φ hφ w
    _ = (P : ℚ) ^ 8 := by
      rw [Finset.sum_const, Finset.card_univ, card_half, nsmul_eq_mul, Nat.cast_pow, mul_one]

theorem ivform_head_inj {v w : List F} (hv : IVform v) (hw : IVform w)
    (h : v.headD 0 = w.headD 0) : v = w := by
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, rfl⟩ := hw
  simp only [List.headD_cons] at h
  rw [h]

theorem sum_ivform_le {φ : Half → List F} (hφ : Function.Injective φ) :
    (open Classical in ∑ c : Half, if IVform (φ c) then (1 : ℚ) else 0) ≤ P := by
  classical
  rw [Finset.sum_boole]
  have h1 := Fintype.card_le_of_injective
    (fun c : {c : Half // IVform (φ c)} => (φ c.1).headD 0)
    (fun a b hab => Subtype.ext (hφ (ivform_head_inj a.2 b.2 hab)))
  rw [Fintype.card_subtype, Fintype.card_fin] at h1
  exact Nat.cast_le.mpr h1

theorem cnt_cap_iv_le {φ : Half → List F} (hφ : Function.Injective φ) :
    cnt (fun y => IVform (φ (capH y))) ≤ (P : ℚ) ^ 9 := by
  classical
  rw [cnt_split]
  simp only [capH_symm]
  rw [Finset.sum_comm]
  calc (∑ _r : Half, ∑ c : Half, if IVform (φ c) then (1 : ℚ) else 0)
      ≤ ∑ _r : Half, (P : ℚ) := Finset.sum_le_sum fun r _ => sum_ivform_le hφ
    _ = (P : ℚ) ^ 9 := by
      rw [Finset.sum_const, Finset.card_univ, card_half, nsmul_eq_mul, Nat.cast_pow]; ring

theorem cnt_rate_iv_le {ψ : Half → List F} (hψ : Function.Injective ψ) :
    cnt (fun y => IVform (ψ (rateH y))) ≤ (P : ℚ) ^ 9 := by
  classical
  rw [cnt_split]
  simp only [rateH_symm]
  calc (∑ _c : Half, ∑ r : Half, if IVform (ψ r) then (1 : ℚ) else 0)
      ≤ ∑ _c : Half, (P : ℚ) := Finset.sum_le_sum fun c _ => sum_ivform_le hψ
    _ = (P : ℚ) ^ 9 := by
      rw [Finset.sum_const, Finset.card_univ, card_half, nsmul_eq_mul, Nat.cast_pow]; ring

theorem cnt_eq_le (w : PoseidonState) : cnt (fun y => y = w) ≤ 1 := by
  unfold cnt
  exact sum_ind_le_one id Function.injective_id w

/-! ## The three values a state makes -/

theorem ofFn_half_injective : Function.Injective (List.ofFn : Half → List F) :=
  fun _ _ h => List.ofFn_injective h

theorem zipWith_add_injective (a : List F) (ha : a.length = 8) :
    Function.Injective fun c : Half => List.zipWith (· + ·) (List.ofFn c) a := by
  intro c c' h
  funext i
  have h1 := congrArg (fun l => l[i.val]?) h
  simp only [List.getElem?_zipWith] at h1
  have hi : i.val < a.length := by rw [ha]; exact i.isLt
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, List.getElem?_eq_getElem hi,
    Option.some.injEq, Fin.eta] at h1
  exact add_right_cancel h1

/-- A way to read a value off a state: off its capacity, or off its rate. -/
structure Slot where
  read : PoseidonState → List F
  eq_le : ∀ w, cnt (fun y => read y = w) ≤ (P : ℚ) ^ 8
  iv_le : cnt (fun y => IVform (read y)) ≤ (P : ℚ) ^ 9

def Slot.cap : Slot where
  read := capOf
  eq_le w := by simpa [capOf_eq] using cnt_cap_le _ ofFn_half_injective w
  iv_le := by simpa [capOf_eq] using cnt_cap_iv_le ofFn_half_injective

def Slot.rate : Slot where
  read := rateOf
  eq_le w := by simpa [rateOf_eq] using cnt_rate_le _ ofFn_half_injective fun _ => w
  iv_le := by simpa [rateOf_eq] using cnt_rate_iv_le ofFn_half_injective

def Slot.dig (a : List F) (ha : a.length = 8) : Slot where
  read y := List.zipWith (· + ·) (capOf y) a
  eq_le w := by simpa [capOf_eq] using cnt_cap_le _ (zipWith_add_injective a ha) w
  iv_le := by simpa [capOf_eq] using cnt_cap_iv_le (zipWith_add_injective a ha)

/-- A value read off a fresh state is an initial capacity or one of `L` on at most
`P^9 + |L| P^8` states. -/
theorem Slot.cnt_bad (σ : Slot) (L : List (List F)) :
    cnt (fun y => IVform (σ.read y) ∨ σ.read y ∈ L) ≤ (P : ℚ) ^ 9 + L.length * (P : ℚ) ^ 8 := by
  have h1 := cnt_or_le (fun y => IVform (σ.read y)) (fun y => σ.read y ∈ L)
  have h2 : cnt (fun y => σ.read y ∈ L) ≤ L.length * (P : ℚ) ^ 8 := by
    have := cnt_exists_mem_le L (fun w y => σ.read y = w) _ fun w _ => σ.eq_le w
    refine le_trans (cnt_mono fun y hy => ?_) this
    exact ⟨_, hy, rfl⟩
  have h3 := σ.iv_le
  linarith

/-- The values of the edges of a log. -/
def allVals (E : Edges) : List (List F) := E.flatMap vals

theorem length_allVals (E : Edges) : (allVals E).length = 5 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [allVals, vals, List.flatMap_cons] at ih ⊢; omega

theorem mem_allVals {E : Edges} {v : List F} : v ∈ allVals E ↔ ∃ e ∈ E, v ∈ vals e := by
  simp [allVals, List.mem_flatMap]

/-- The states on which a fresh `π x` is an accident: at most `3 P^9 + (15 n + 8) P^8`. -/
theorem cnt_fwd_fail (E : Edges) (x : PoseidonState) :
    cnt (fun y => ¬ FwdOK E (x, y)) ≤ 3 * (P : ℚ) ^ 9 + (15 * E.length + 8) * (P : ℚ) ^ 8 := by
  have hx : (capOf x).length = 8 := capOf_length x
  set L : List (List F) := capOf x :: rateOf x :: allVals E with hL
  have hlen : (L.length : ℚ) = 5 * E.length + 2 := by
    simp [hL, length_allVals]; ring
  have hsub : ∀ y, ¬ FwdOK E (x, y) →
      (∃ σ ∈ [Slot.cap, Slot.rate, Slot.dig (capOf x) hx], IVform (σ.read y) ∨ σ.read y ∈ L)
        ∨ (capOf y = rateOf y ∨ rateOf y = List.zipWith (· + ·) (capOf y) (capOf x)) := by
    intro y hy
    by_contra hcon
    simp only [not_or, not_exists, not_and] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    refine hy ⟨⟨fun v hv => ?_, h2, h3⟩, fun e' he' v hv hmem => ?_⟩
    · simp only [news, List.mem_cons, List.not_mem_nil, or_false] at hv
      have key : ∀ σ ∈ [Slot.cap, Slot.rate, Slot.dig (capOf x) hx], v = σ.read y →
          ¬ IVform v ∧ v ≠ capX (x, y) ∧ v ≠ rateX (x, y) := by
        intro σ hσ hveq
        have := h1 σ hσ
        rw [← hveq] at this
        refine ⟨this.1, fun h => this.2 ?_, fun h => this.2 ?_⟩
        · rw [h, hL]; simp [capX]
        · rw [h, hL]; simp [rateX]
      rcases hv with rfl | rfl | rfl
      · exact key Slot.cap (by simp) rfl
      · exact key Slot.rate (by simp) rfl
      · exact key (Slot.dig (capOf x) hx) (by simp) rfl
    · simp only [news, List.mem_cons, List.not_mem_nil, or_false] at hv
      have key : ∀ σ ∈ [Slot.cap, Slot.rate, Slot.dig (capOf x) hx], v = σ.read y → False := by
        intro σ hσ hveq
        have := (h1 σ hσ).2
        rw [← hveq] at this
        exact this (by rw [hL]; simp only [List.mem_cons]; right; right
                       exact mem_allVals.mpr ⟨e', he', hmem⟩)
      rcases hv with rfl | rfl | rfl
      · exact key Slot.cap (by simp) rfl
      · exact key Slot.rate (by simp) rfl
      · exact key (Slot.dig (capOf x) hx) (by simp) rfl
  have h1 := cnt_mono hsub
  have h2 := cnt_or_le
    (fun y => ∃ σ ∈ [Slot.cap, Slot.rate, Slot.dig (capOf x) hx], IVform (σ.read y) ∨ σ.read y ∈ L)
    (fun y => capOf y = rateOf y ∨ rateOf y = List.zipWith (· + ·) (capOf y) (capOf x))
  have h3 := cnt_exists_mem_le [Slot.cap, Slot.rate, Slot.dig (capOf x) hx]
    (fun σ y => IVform (σ.read y) ∨ σ.read y ∈ L) _ fun σ _ => σ.cnt_bad L
  have h4 := cnt_or_le (fun y => capOf y = rateOf y)
    (fun y => rateOf y = List.zipWith (· + ·) (capOf y) (capOf x))
  have h5 : cnt (fun y => capOf y = rateOf y) ≤ (P : ℚ) ^ 8 := by
    have := cnt_rate_le _ ofFn_half_injective (fun c : Half => List.ofFn c)
    refine le_trans (cnt_mono fun y hy => ?_) this
    rw [← capOf_eq, ← rateOf_eq]; exact hy.symm
  have h6 : cnt (fun y => rateOf y = List.zipWith (· + ·) (capOf y) (capOf x)) ≤ (P : ℚ) ^ 8 := by
    have := cnt_rate_le _ ofFn_half_injective
      (fun c : Half => List.zipWith (· + ·) (List.ofFn c) (capOf x))
    refine le_trans (cnt_mono fun y hy => ?_) this
    rw [← capOf_eq, ← rateOf_eq]; exact hy
  simp only [List.length_cons, List.length_nil] at h3
  have hP : (0 : ℚ) ≤ (P : ℚ) ^ 8 := by positivity
  rw [hlen] at h3
  push_cast at h3
  nlinarith

/-- The states on which a fresh `π⁻¹ y` is an accident, or not a new point: at most
`P^9 + 10 n P^8 + n`. -/
theorem cnt_inv_fail (E : Edges) (y : PoseidonState) :
    cnt (fun x => ¬ (InvOK E (x, y) ∧ x ∉ E.map Prod.fst))
      ≤ (P : ℚ) ^ 9 + 10 * E.length * (P : ℚ) ^ 8 + E.length := by
  have hsub : ∀ x, ¬ (InvOK E (x, y) ∧ x ∉ E.map Prod.fst) →
      ((IVform (Slot.cap.read x) ∨ Slot.cap.read x ∈ allVals E) ∨ Slot.rate.read x ∈ allVals E)
        ∨ ∃ w ∈ E.map Prod.fst, x = w := by
    intro x hx
    by_contra hcon
    simp only [not_or, not_exists, not_and] at hcon
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcon
    refine hx ⟨⟨h1, fun e' he' => ⟨fun h => h2 (mem_allVals.mpr ⟨e', he', h⟩),
      fun h => h3 (mem_allVals.mpr ⟨e', he', h⟩)⟩⟩, fun h => h4 x h rfl⟩
  have h1 := cnt_mono hsub
  have h2 := cnt_or_le
    (fun x => (IVform (Slot.cap.read x) ∨ Slot.cap.read x ∈ allVals E)
      ∨ Slot.rate.read x ∈ allVals E) (fun x => ∃ w ∈ E.map Prod.fst, x = w)
  have h3 := cnt_or_le (fun x => IVform (Slot.cap.read x) ∨ Slot.cap.read x ∈ allVals E)
    (fun x => Slot.rate.read x ∈ allVals E)
  have h4 := Slot.cap.cnt_bad (allVals E)
  have h5 : cnt (fun x => Slot.rate.read x ∈ allVals E) ≤ (allVals E).length * (P : ℚ) ^ 8 := by
    have := cnt_exists_mem_le (allVals E) (fun w x => Slot.rate.read x = w) _
      fun w _ => Slot.rate.eq_le w
    exact le_trans (cnt_mono fun x hx => ⟨_, hx, rfl⟩) this
  have h6 := cnt_exists_mem_le (E.map Prod.fst) (fun w x => x = w) 1 fun w _ => cnt_eq_le w
  rw [length_allVals] at h4 h5
  simp only [List.length_map, mul_one] at h6
  push_cast at h4 h5
  nlinarith

/-- The probability of an accident at a fresh `π x`, on a log of `n` edges. -/
noncomputable def failF (n : ℕ) : ℚ :=
  (3 * (P : ℚ) ^ 9 + (15 * n + 8) * (P : ℚ) ^ 8) / ((stateCount : ℚ) - n)

/-- The probability of an accident at a fresh `π⁻¹ y`, on a log of `n` edges. -/
noncomputable def failI (n : ℕ) : ℚ :=
  ((P : ℚ) ^ 9 + 10 * n * (P : ℚ) ^ 8 + n) / ((stateCount : ℚ) - n)

theorem ex_fwd_fail (E : Edges) (hE : E.length < stateCount) (x : PoseidonState) :
    Ex (freshState (E.map Prod.snd))
      (fun y => open Classical in if FwdOK E (x, y) then (0 : ℚ) else 1) ≤ failF E.length := by
  have hlen : (E.map Prod.snd).length = E.length := List.length_map _
  have h := ex_fresh_ind_le (E.map Prod.snd) (by rw [hlen]; exact hE) fun y => ¬ FwdOK E (x, y)
  rw [hlen] at h
  refine le_trans (le_trans (ex_mono _ fun y => ?_) h) ?_
  · by_cases hc : FwdOK E (x, y) <;> simp [hc]
  have hpos : (0 : ℚ) < (stateCount : ℚ) - E.length := by
    have : (E.length : ℚ) < stateCount := Nat.cast_lt.mpr hE
    linarith
  exact div_le_div_of_nonneg_right (cnt_fwd_fail E x) hpos.le

theorem ex_inv_fail (E : Edges) (hE : E.length < stateCount) (y : PoseidonState) :
    Ex (freshState (E.map Prod.fst))
      (fun x => open Classical in
        if InvOK E (x, y) ∧ x ∉ E.map Prod.fst then (0 : ℚ) else 1) ≤ failI E.length := by
  have hlen : (E.map Prod.fst).length = E.length := List.length_map _
  have h := ex_fresh_ind_le (E.map Prod.fst) (by rw [hlen]; exact hE)
    fun x => ¬ (InvOK E (x, y) ∧ x ∉ E.map Prod.fst)
  rw [hlen] at h
  refine le_trans (le_trans (ex_mono _ fun x => ?_) h) ?_
  · by_cases hc : InvOK E (x, y) ∧ x ∉ E.map Prod.fst
    · rw [ite_eq_left hc, ite_eq_right (not_not.mpr hc)]
    · rw [ite_eq_right hc, ite_eq_left hc]
  have hpos : (0 : ℚ) < (stateCount : ℚ) - E.length := by
    have : (E.length : ℚ) < stateCount := Nat.cast_lt.mpr hE
    linarith
  exact div_le_div_of_nonneg_right (cnt_inv_fail E y) hpos.le

/-- The mean over a fresh state of a function of its rate: at most `P^8` times the sum over the
rates, over the number of states left. -/
theorem ex_fresh_rate_le (used : List PoseidonState) (hused : used.length < stateCount)
    (g : List F → ℚ) (hg : ∀ r, 0 ≤ g r) :
    Ex (freshState used) (fun y => g (rateOf y))
      ≤ (P : ℚ) ^ 8 * (∑ r : Half, g (List.ofFn r)) / ((stateCount : ℚ) - used.length) := by
  have h := ex_freshState_le_sum used hused (fun y => g (rateOf y)) fun s => hg _
  rw [sum_states] at h
  simp only [rateOf_split] at h
  rw [Finset.sum_const, Finset.card_univ, card_half, nsmul_eq_mul, Nat.cast_pow] at h
  exact h

end LeanVM.Fs
