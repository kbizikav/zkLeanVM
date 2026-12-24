module

public import LeanVM.Hiding.Means

@[expose] public section

/-!
# Edges a game does not read

Run one game against the lazily sampled permutation from two sets of edges, the first holding
the edges `H` beyond the second. The runs return alike until the game asks a query that reads an
edge of `H` (`hitPr`). Apart from that, a fresh answer is drawn outside a range or a domain that
`H` makes larger, which costs at most `|H| / (P^16 - N)` a call (`ex_hidden`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs

variable {α : Type}

/-! ## A game run from edges -/

theorem ex_run_pure (a : α) (E : Edges) (g : α × Edges → ℚ) :
    Ex (((Free.pure a : Comp α).interp lazyPermutation).run E) g = g (a, E) :=
  ex_pure' (a, E) g

theorem ex_run_query (q : Query) (k : q.Answer → Comp α) (E : Edges) (g : α × Edges → ℚ) :
    Ex (((Free.query q k : Comp α).interp lazyPermutation).run E) g
      = Ex (lazyPermutation q E) fun p => Ex (((k p.1).interp lazyPermutation).run p.2) g := by
  show Ex (lazyPermutation q E >>= fun p => ((k p.1).interp lazyPermutation).run p.2) g = _
  rw [ex_bind]

/-! ## Edges of a permutation -/

/-- Edges of a permutation: no input twice and no output twice. -/
def Inj (E : Edges) : Prop := (E.map Prod.fst).Nodup ∧ (E.map Prod.snd).Nodup

theorem lookup_eq_some {x y : PoseidonState} :
    ∀ {E : Edges}, (E.map Prod.fst).Nodup → (List.lookup x E = some y ↔ (x, y) ∈ E)
  | [], _ => by simp
  | (a, b) :: E, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.lookup_cons, List.mem_cons]
    split
    · next heq =>
      have hx : x = a := by simpa using heq
      subst hx
      constructor
      · intro hy; cases hy; exact Or.inl rfl
      · rintro (hy | hy)
        · cases hy; rfl
        · exact absurd (List.mem_map.mpr ⟨_, hy, rfl⟩) h.1
    · next hne =>
      have hx : x ≠ a := by simpa using hne
      rw [lookup_eq_some h.2]
      constructor
      · exact Or.inr
      · rintro (hy | hy)
        · cases hy; exact absurd rfl hx
        · exact hy

theorem lookup_eq_none {x : PoseidonState} :
    ∀ {E : Edges}, List.lookup x E = none ↔ x ∉ E.map Prod.fst
  | [] => by simp
  | (a, b) :: E => by
    rw [List.lookup_cons, List.map_cons, List.mem_cons, not_or]
    split
    · next heq =>
      have hx : x = a := by simpa using heq
      simp [hx]
    · next hne =>
      have hx : x ≠ a := by simpa using hne
      rw [lookup_eq_none]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

theorem inj_swap {E : Edges} (h : Inj E) : Inj (E.map Prod.swap) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_map]; exact h.2
  · rw [List.map_map]; exact h.1

theorem mem_swap {E : Edges} {x y : PoseidonState} : (y, x) ∈ E.map Prod.swap ↔ (x, y) ∈ E := by
  rw [List.mem_map]
  exact ⟨fun ⟨⟨a, b⟩, h, he⟩ => by cases he; exact h, fun h => ⟨(x, y), h, rfl⟩⟩

theorem fst_swap (E : Edges) : (E.map Prod.swap).map Prod.fst = E.map Prod.snd := by
  rw [List.map_map]; rfl

/-! ## Fresh states -/

/-- The states outside `used`, as a set. Built from the list of every state: a `Finset.univ`
would bring a second enumeration of the states, which Lean unfolds to compare with the first. -/
noncomputable def outside (used : List PoseidonState) : Finset PoseidonState :=
  (allStates.filter (· ∉ used)).toFinset

theorem mem_outside {used : List PoseidonState} {s : PoseidonState} :
    s ∈ outside used ↔ s ∉ used := by
  rw [outside, List.mem_toFinset, List.mem_filter]
  exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨mem_allStates s, decide_eq_true h⟩⟩

theorem card_outside (used : List PoseidonState) :
    stateCount - used.length ≤ (outside used).card := by
  have hnd : (allStates.filter (· ∉ used)).Nodup := allStates_nodup.filter _
  have hfin : (allStates.filter (· ∉ used)).toFinset = outside used := rfl
  have h1 := List.length_eq_length_filter_add (l := allStates) (fun s => decide (s ∉ used))
  have h2 : (allStates.filter fun s => !decide (s ∉ used)).length ≤ used.length := by
    have hnd' : (allStates.filter fun s => !decide (s ∉ used)).Nodup := allStates_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnd']
    refine (Finset.card_le_card (t := used.toFinset) fun s hs => ?_).trans
      (List.toFinset_card_le used)
    rw [List.mem_toFinset, List.mem_filter] at hs
    rw [List.mem_toFinset]
    simpa using hs.2
  rw [length_allStates] at h1
  rw [← hfin, List.toFinset_card_of_nodup hnd]
  omega

theorem ex_freshState (used : List PoseidonState) (h : (outside used).Nonempty)
    (f : PoseidonState → ℚ) :
    Ex (freshState used) f = (∑ s ∈ outside used, f s) / (outside used).card := by
  have hnd : (allStates.filter (· ∉ used)).Nodup := allStates_nodup.filter _
  have hfin : (allStates.filter (· ∉ used)).toFinset = outside used := rfl
  have hne : allStates.filter (· ∉ used) ≠ [] := by
    obtain ⟨s, hs⟩ := h
    intro he
    have : s ∈ allStates.filter (· ∉ used) :=
      List.mem_filter.mpr ⟨mem_allStates s, decide_eq_true (mem_outside.mp hs)⟩
    rw [he] at this
    simp at this
  unfold freshState
  rw [ex_uniformElementOr _ _ hne, ← List.sum_toFinset f hnd, ← List.toFinset_card_of_nodup hnd,
    hfin]

/-- Means over two sets, the first inside the second, of two functions close on the first. -/
theorem abs_mean_sub_le {A B : Finset PoseidonState} (hAB : A ⊆ B) (hA : A.Nonempty)
    {g₁ g₂ b : PoseidonState → ℚ} (h₁ : ∀ s, 0 ≤ g₁ s ∧ g₁ s ≤ 1)
    (h₂ : ∀ s, 0 ≤ g₂ s ∧ g₂ s ≤ 1) (hb : ∀ s, 0 ≤ b s) (h : ∀ s ∈ A, |g₁ s - g₂ s| ≤ b s) :
    |(∑ s ∈ A, g₁ s) / A.card - (∑ s ∈ B, g₂ s) / B.card|
      ≤ (∑ s ∈ B, b s) / B.card + ((B.card : ℚ) - A.card) / B.card := by
  have ha : (0 : ℚ) < A.card := by exact_mod_cast hA.card_pos
  have hn : (0 : ℚ) < B.card := by exact_mod_cast (hA.mono hAB).card_pos
  have han : (A.card : ℚ) ≤ B.card := by exact_mod_cast Finset.card_le_card hAB
  have hsplit : ∑ s ∈ B, g₂ s = ∑ s ∈ A, g₂ s + ∑ s ∈ B \ A, g₂ s := by
    rw [add_comm, Finset.sum_sdiff hAB]
  have hcard : ((B \ A).card : ℚ) = B.card - A.card := by
    rw [Finset.card_sdiff_of_subset hAB, Nat.cast_sub (Finset.card_le_card hAB)]
  have hA1 : 0 ≤ ∑ s ∈ A, g₁ s := Finset.sum_nonneg fun s _ => (h₁ s).1
  have hA2 : ∑ s ∈ A, g₁ s ≤ A.card := by
    simpa using Finset.sum_le_sum (s := A) fun s _ => (h₁ s).2
  have hD1 : 0 ≤ ∑ s ∈ B \ A, g₂ s := Finset.sum_nonneg fun s _ => (h₂ s).1
  have hD2 : ∑ s ∈ B \ A, g₂ s ≤ B.card - A.card := by
    rw [← hcard]; simpa using Finset.sum_le_sum (s := B \ A) fun s _ => (h₂ s).2
  have hdiff : |∑ s ∈ A, g₁ s - ∑ s ∈ A, g₂ s| ≤ ∑ s ∈ B, b s := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s hs => h s hs).trans ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun s _ _ => hb s
  rw [hsplit]
  set SA1 := ∑ s ∈ A, g₁ s
  set SA2 := ∑ s ∈ A, g₂ s
  set SD := ∑ s ∈ B \ A, g₂ s
  set SB := ∑ s ∈ B, b s
  set a : ℚ := (A.card : ℚ)
  set n : ℚ := (B.card : ℚ)
  -- n * X = (SA1 - SA2) + SA1 * (n - a) / a - SD
  have hkey : SA1 / a - (SA2 + SD) / n = ((SA1 - SA2) + SA1 * (n - a) / a - SD) / n := by
    field_simp
    ring
  have ht : 0 ≤ SA1 * (n - a) / a ∧ SA1 * (n - a) / a ≤ n - a := by
    refine ⟨div_nonneg (mul_nonneg hA1 (by linarith)) ha.le, ?_⟩
    rw [div_le_iff₀ ha]
    nlinarith
  rw [hkey, ← add_div, abs_div, abs_of_pos hn]
  refine div_le_div_of_nonneg_right ?_ hn.le
  rw [abs_le] at hdiff ⊢
  constructor <;> linarith [hdiff.1, hdiff.2, ht.1, ht.2]

/-- One fresh draw in each run, from outside `used₁` and outside `used₂`, where `used₁` holds
`used₂` and at most `m` states more. -/
theorem fresh_step {used₁ used₂ X : List PoseidonState} {N : ℕ}
    (hsub : ∀ s ∈ used₂, s ∈ used₁) (hX : ∀ s ∈ used₁, s ∈ used₂ ∨ s ∈ X)
    (hlen : used₂.length ≤ N) (hN : N + X.length < stateCount)
    {g₁ g₂ b : PoseidonState → ℚ} (h₁ : ∀ s, 0 ≤ g₁ s ∧ g₁ s ≤ 1)
    (h₂ : ∀ s, 0 ≤ g₂ s ∧ g₂ s ≤ 1) (hb : ∀ s, 0 ≤ b s)
    (h : ∀ s, s ∉ used₁ → |g₁ s - g₂ s| ≤ b s) :
    |Ex (freshState used₁) g₁ - Ex (freshState used₂) g₂|
      ≤ Ex (freshState used₂) b + X.length / ((stateCount : ℚ) - N) := by
  have hAB : outside used₁ ⊆ outside used₂ := by
    intro s hs
    rw [mem_outside] at hs ⊢
    exact fun h2 => hs (hsub s h2)
  have hdiff : outside used₂ \ outside used₁ ⊆ X.toFinset := fun s hs => by
    rw [Finset.mem_sdiff, mem_outside, mem_outside, not_not] at hs
    rcases hX s hs.2 with h | h
    · exact absurd h hs.1
    · exact List.mem_toFinset.mpr h
  have hcB : stateCount - N ≤ (outside used₂).card := (Nat.sub_le_sub_left hlen _).trans
    (card_outside used₂)
  have hcA : (outside used₂).card ≤ (outside used₁).card + X.length := by
    have := Finset.card_le_card hdiff
    rw [Finset.card_sdiff_of_subset hAB] at this
    have := List.toFinset_card_le X
    omega
  have hA : (outside used₁).Nonempty := Finset.card_pos.mp (by omega)
  rw [ex_freshState _ hA, ex_freshState _ (hA.mono hAB), ex_freshState _ (hA.mono hAB)]
  refine (abs_mean_sub_le hAB hA h₁ h₂ hb fun s hs => h s (mem_outside.mp hs)).trans ?_
  refine add_le_add le_rfl ?_
  have hpos : (0 : ℚ) < (stateCount : ℚ) - N := by
    have : (N : ℚ) < stateCount := by exact_mod_cast (by omega : N < stateCount)
    linarith
  have hle : N ≤ stateCount := by omega
  have hcB' : (stateCount : ℚ) - N ≤ (outside used₂).card := by
    have : ((stateCount - N : ℕ) : ℚ) ≤ (outside used₂).card := by exact_mod_cast hcB
    rwa [Nat.cast_sub hle] at this
  have hnum : ((outside used₂).card : ℚ) - (outside used₁).card ≤ X.length := by
    have : ((outside used₂).card : ℚ) ≤ (outside used₁).card + X.length := by exact_mod_cast hcA
    linarith
  have hnum0 : 0 ≤ ((outside used₂).card : ℚ) - (outside used₁).card := by
    have := Finset.card_le_card hAB
    have : ((outside used₁).card : ℚ) ≤ (outside used₂).card := by exact_mod_cast this
    linarith
  calc (((outside used₂).card : ℚ) - (outside used₁).card) / (outside used₂).card
      ≤ X.length / (outside used₂).card := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    _ ≤ X.length / ((stateCount : ℚ) - N) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hcB'

/-! ## Reading an edge of `H` -/

/-- A query that reads an edge of `H`. -/
def Hits (H : Edges) : Query → Prop
  | .coin _ => False
  | .permutation (.forward x) => x ∈ H.map Prod.fst
  | .permutation (.inverse y) => y ∈ H.map Prod.snd

open Classical in
/-- The probability that a game, run from the edges `E`, asks a query that reads an edge of `H`. -/
noncomputable def hitPr (H : Edges) : Comp α → Edges → ℚ
  | .pure _, _ => 0
  | .query q k, E =>
    if Hits H q then 1 else Ex (lazyPermutation q E) fun p => hitPr H (k p.1) p.2

theorem hitPr_unit (H : Edges) (k : Comp α) : ∀ E, 0 ≤ hitPr H k E ∧ hitPr H k E ≤ 1 := by
  induction k with
  | pure a => intro E; simp [hitPr]
  | query q k ih =>
    intro E
    rw [hitPr]
    split
    · simp
    · exact ex_unit _ fun p => ih p.1 p.2

open Classical in
theorem ex_hits_coin {Θ : Type} (T : Coins Θ) (H : Θ → Edges) (n : ℕ) :
    Ex T (fun θ => ind (Hits (H θ) (.coin n))) = 0 := by
  have : (fun θ => ind (Hits (H θ) (.coin n))) = fun _ => 0 := by
    funext θ
    exact ind_of_not not_false
  rw [this, ex_const]

open Classical in
/-- **Edges that are hard to find are rarely read.** If, for every query, the edges `H θ` drawn
by `T` answer it with probability at most `δ`, a game that does not see `θ` reads one of them
with probability at most `δ` a call of the permutation. -/
theorem ex_hitPr_le {Θ : Type} (T : Coins Θ) (H : Θ → Edges) {δ : ℚ}
    (hδ : ∀ q, Ex T (fun θ => ind (Hits (H θ) q)) ≤ δ) (k : Comp α) :
    ∀ (Q : ℕ) (E : Edges), Free.QueryCostAtMost permutationCallCost k Q →
      Ex T (fun θ => hitPr (H θ) k E) ≤ Q * δ := by
  have hδ0 : 0 ≤ δ := by
    have := hδ (.coin 0)
    rwa [ex_hits_coin] at this
  induction k with
  | pure a =>
    intro Q E _
    simp only [hitPr]
    rw [ex_const]
    exact mul_nonneg (Nat.cast_nonneg _) hδ0
  | query q k ih =>
    intro Q E hQ
    obtain ⟨hcost, hk⟩ := hQ
    have hle : ∀ θ, hitPr (H θ) (.query q k) E ≤ ind (Hits (H θ) q)
        + Ex (lazyPermutation q E) (fun p => hitPr (H θ) (k p.1) p.2) := by
      intro θ
      rw [hitPr]
      split
      · next h =>
        have := (ex_unit (lazyPermutation q E) fun p => hitPr_unit (H θ) (k p.1) p.2).1
        rw [ind_of h]
        linarith
      · next h => rw [ind_of_not h]; linarith
    refine (ex_mono T hle).trans ?_
    rw [ex_add, ex_comm]
    cases q with
    | coin n =>
      rw [ex_hits_coin, zero_add]
      exact ex_le_const _ fun p => ih p.1 Q p.2 (by simpa [permutationCallCost] using hk p.1)
    | permutation pq =>
      have h1 : 1 ≤ Q := hcost
      have hrest := ex_le_const (lazyPermutation (.permutation pq) E)
        fun p => ih p.1 (Q - 1) p.2 (hk p.1)
      have hQ' : ((Q - 1 : ℕ) : ℚ) * δ + δ = Q * δ := by
        rw [Nat.cast_sub h1, Nat.cast_one]; ring
      linarith [hδ (.permutation pq)]

/-! ## The permutation's steps -/

theorem ex_lazy_coin (n : ℕ) (E : Edges) (g : Fin (n + 1) × Edges → ℚ) :
    Ex (lazyPermutation (.coin n) E) g = Ex (coin n) fun i => g (i, E) := by
  show Ex (coin n >>= fun a => pure (a, E)) g = _
  rw [ex_bind]
  simp only [ex_pure']

theorem lazy_forward_some {x y : PoseidonState} {E : Edges} (h : List.lookup x E = some y) :
    lazyPermutation (.permutation (.forward x)) E = pure (y, E) := by
  simp only [lazyPermutation, h]

theorem lazy_forward_none {x : PoseidonState} {E : Edges} (h : List.lookup x E = none) :
    lazyPermutation (.permutation (.forward x)) E
      = (fun y => (y, (x, y) :: E)) <$> freshState (E.map Prod.snd) := by
  simp only [lazyPermutation, h]

theorem lazy_inverse_some {x y : PoseidonState} {E : Edges}
    (h : List.lookup y (E.map Prod.swap) = some x) :
    lazyPermutation (.permutation (.inverse y)) E = pure (x, E) := by
  simp only [lazyPermutation, h]

theorem lazy_inverse_none {y : PoseidonState} {E : Edges}
    (h : List.lookup y (E.map Prod.swap) = none) :
    lazyPermutation (.permutation (.inverse y)) E
      = (fun x => (x, (x, y) :: E)) <$> freshState (E.map Prod.fst) := by
  simp only [lazyPermutation, h]

/-! ## Two runs -/

/-- Edges `E₁` that are those of `E₂` and of `H`. -/
def Splits (E₁ E₂ H : Edges) : Prop := ∀ p, p ∈ E₁ ↔ p ∈ E₂ ∨ p ∈ H

theorem splits_cons {E₁ E₂ H : Edges} (h : Splits E₁ E₂ H) (e : PoseidonState × PoseidonState) :
    Splits (e :: E₁) (e :: E₂) H := fun p => by
  rw [List.mem_cons, List.mem_cons, h p, or_assoc]

theorem splits_swap {E₁ E₂ H : Edges} (h : Splits E₁ E₂ H) :
    Splits (E₁.map Prod.swap) (E₂.map Prod.swap) (H.map Prod.swap) := fun ⟨y, x⟩ => by
  rw [mem_swap, mem_swap, mem_swap]
  exact h (x, y)

/-- Away from `H`, the two sets of edges answer alike. -/
theorem lookup_agree {E₁ E₂ H : Edges} (hi₁ : Inj E₁) (hi₂ : Inj E₂) (hs : Splits E₁ E₂ H)
    {x : PoseidonState} (hx : x ∉ H.map Prod.fst) : List.lookup x E₁ = List.lookup x E₂ := by
  cases h₂ : List.lookup x E₂ with
  | some y =>
    exact (lookup_eq_some hi₁.1).mpr ((hs _).mpr (Or.inl ((lookup_eq_some hi₂.1).mp h₂)))
  | none =>
    rw [lookup_eq_none] at h₂ ⊢
    intro h
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp h
    rcases (hs _).mp hab with h' | h'
    · exact h₂ (List.mem_map.mpr ⟨_, h', rfl⟩)
    · exact hx (List.mem_map.mpr ⟨_, h', rfl⟩)

theorem splits_fst {E₁ E₂ H : Edges} (hs : Splits E₁ E₂ H) :
    (∀ s ∈ E₂.map Prod.fst, s ∈ E₁.map Prod.fst) ∧
      ∀ s ∈ E₁.map Prod.fst, s ∈ E₂.map Prod.fst ∨ s ∈ H.map Prod.fst := by
  refine ⟨fun s hs₂ => ?_, fun s hs₁ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs₂
    exact List.mem_map.mpr ⟨p, (hs p).mpr (Or.inl hp), rfl⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs₁
    rcases (hs p).mp hp with h | h
    · exact Or.inl (List.mem_map.mpr ⟨p, h, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨p, h, rfl⟩)

theorem splits_snd {E₁ E₂ H : Edges} (hs : Splits E₁ E₂ H) :
    (∀ s ∈ E₂.map Prod.snd, s ∈ E₁.map Prod.snd) ∧
      ∀ s ∈ E₁.map Prod.snd, s ∈ E₂.map Prod.snd ∨ s ∈ H.map Prod.snd := by
  have h := splits_fst (splits_swap hs)
  simp only [fst_swap] at h
  exact h

theorem inj_cons {E : Edges} (h : Inj E) {x y : PoseidonState} (hx : x ∉ E.map Prod.fst)
    (hy : y ∉ E.map Prod.snd) : Inj ((x, y) :: E) :=
  ⟨List.nodup_cons.mpr ⟨hx, h.1⟩, List.nodup_cons.mpr ⟨hy, h.2⟩⟩

/-- **A game cannot tell edges it does not read.** From edges `E₁` that hold those of `E₂` and
the edges `H`, a game making at most `Q` calls of the permutation, ending with at most `N` edges,
returns as from `E₂` but for the probability that it reads an edge of `H`, from `E₂`, and
`|H| / (P^16 - N)` a call. -/
theorem ex_hidden (H : Edges) {f : α → ℚ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) {N : ℕ}
    (hN : N + H.length < stateCount) (k : Comp α) :
    ∀ (Q : ℕ) (E₁ E₂ : Edges), Free.QueryCostAtMost permutationCallCost k Q →
      Inj E₁ → Inj E₂ → Splits E₁ E₂ H → E₂.length + Q ≤ N →
      |Ex ((k.interp lazyPermutation).run E₁) (fun p => f p.1)
        - Ex ((k.interp lazyPermutation).run E₂) (fun p => f p.1)|
        ≤ hitPr H k E₂ + Q * (H.length / ((stateCount : ℚ) - N)) := by
  have hpos : (0 : ℚ) < (stateCount : ℚ) - N := by
    have : (N : ℚ) < stateCount := by exact_mod_cast (by omega : N < stateCount)
    linarith
  have hc : 0 ≤ (H.length : ℚ) / ((stateCount : ℚ) - N) := div_nonneg (Nat.cast_nonneg _) hpos.le
  set c := (H.length : ℚ) / ((stateCount : ℚ) - N)
  have hunit : ∀ (k : Comp α) E, 0 ≤ Ex ((k.interp lazyPermutation).run E) (fun p => f p.1) ∧
      Ex ((k.interp lazyPermutation).run E) (fun p => f p.1) ≤ 1 :=
    fun k E => ex_unit _ fun p => hf p.1
  have hX : (H.map Prod.snd).length = H.length := List.length_map _
  have hY : (H.map Prod.fst).length = H.length := List.length_map _
  induction k with
  | pure a =>
    intro Q E₁ E₂ _ _ _ _ _
    rw [ex_run_pure, ex_run_pure, sub_self, abs_zero, hitPr, zero_add]
    exact mul_nonneg (Nat.cast_nonneg Q) hc
  | query q k ih =>
    intro Q E₁ E₂ hQ hi₁ hi₂ hs hlen
    by_cases hhit : Hits H q
    · rw [hitPr]
      simp only [hhit, ↓reduceIte]
      have h1 := hunit (.query q k) E₁
      have h2 := hunit (.query q k) E₂
      have := mul_nonneg (Nat.cast_nonneg Q) hc
      rw [abs_le]
      constructor <;> linarith
    rw [hitPr, ex_run_query, ex_run_query]
    simp only [hhit, ↓reduceIte]
    obtain ⟨hcost, hk⟩ := hQ
    have hbnd : ∀ r E, 0 ≤ hitPr H (k r) E + ((Q - 1 : ℕ) : ℚ) * c := fun r E =>
      add_nonneg (hitPr_unit H (k r) E).1 (mul_nonneg (Nat.cast_nonneg _) hc)
    have hle : 1 ≤ Q → ((Q - 1 : ℕ) : ℚ) * c + c ≤ Q * c := fun h => by
      rw [Nat.cast_sub h, Nat.cast_one]; linarith
    cases q with
    | coin n =>
      rw [ex_lazy_coin, ex_lazy_coin, ex_lazy_coin]
      refine (abs_ex_sub_le _ fun i => ih i Q E₁ E₂ (by simpa [permutationCallCost] using hk i)
        hi₁ hi₂ hs hlen).trans ?_
      rw [ex_add_const]
    | permutation pq =>
      cases pq with
      | forward x =>
        have hx : x ∉ H.map Prod.fst := hhit
        have h1Q : 1 ≤ Q := hcost
        have := hle h1Q
        have hl := lookup_agree hi₁ hi₂ hs hx
        cases hl₂ : List.lookup x E₂ with
        | some y =>
          rw [lazy_forward_some (hl.trans hl₂), lazy_forward_some hl₂, ex_pure', ex_pure',
            ex_pure']
          refine (ih y (Q - 1) E₁ E₂ (hk y) hi₁ hi₂ hs (by omega)).trans ?_
          linarith
        | none =>
          have hl₁ := hl.trans hl₂
          rw [lazy_forward_none hl₁, lazy_forward_none hl₂, ex_map, ex_map, ex_map]
          have hsn := splits_snd hs
          refine (fresh_step (X := H.map Prod.snd) (N := N)
            (b := fun y => hitPr H (k y) ((x, y) :: E₂) + ((Q - 1 : ℕ) : ℚ) * c) hsn.1 hsn.2
            (by rw [List.length_map]; omega) (by rw [hX]; exact hN)
            (fun y => hunit _ _) (fun y => hunit _ _) (fun y => hbnd y _) fun y hy => ?_).trans ?_
          · have hx₁ := lookup_eq_none.mp hl₁
            have hx₂ := lookup_eq_none.mp hl₂
            exact ih y (Q - 1) _ _ (hk y) (inj_cons hi₁ hx₁ hy)
              (inj_cons hi₂ hx₂ fun h => hy (hsn.1 _ h)) (splits_cons hs _)
              (by rw [List.length_cons]; omega)
          · rw [hX, Function.comp_def, ex_add_const]
            linarith
      | inverse y =>
        have hy : y ∉ (H.map Prod.swap).map Prod.fst := by rw [fst_swap]; exact hhit
        have h1Q : 1 ≤ Q := hcost
        have := hle h1Q
        have hl := lookup_agree (inj_swap hi₁) (inj_swap hi₂) (splits_swap hs) hy
        cases hl₂ : List.lookup y (E₂.map Prod.swap) with
        | some x =>
          rw [lazy_inverse_some (hl.trans hl₂), lazy_inverse_some hl₂, ex_pure', ex_pure',
            ex_pure']
          refine (ih x (Q - 1) E₁ E₂ (hk x) hi₁ hi₂ hs (by omega)).trans ?_
          linarith
        | none =>
          have hl₁ := hl.trans hl₂
          rw [lazy_inverse_none hl₁, lazy_inverse_none hl₂, ex_map, ex_map, ex_map]
          have hsf := splits_fst hs
          refine (fresh_step (X := H.map Prod.fst) (N := N)
            (b := fun x => hitPr H (k x) ((x, y) :: E₂) + ((Q - 1 : ℕ) : ℚ) * c) hsf.1 hsf.2
            (by rw [List.length_map]; omega) (by rw [hY]; exact hN)
            (fun x => hunit _ _) (fun x => hunit _ _) (fun x => hbnd x _) fun x hx => ?_).trans ?_
          · have hy₁ := lookup_eq_none.mp hl₁
            have hy₂ := lookup_eq_none.mp hl₂
            rw [fst_swap] at hy₁ hy₂
            exact ih x (Q - 1) _ _ (hk x) (inj_cons hi₁ hx hy₁)
              (inj_cons hi₂ (fun h => hx (hsf.1 _ h)) hy₂) (splits_cons hs _)
              (by rw [List.length_cons]; omega)
          · rw [hY, Function.comp_def, ex_add_const]
            linarith

end LeanVM.Hiding
