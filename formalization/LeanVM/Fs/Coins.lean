module

public import LeanVM.Field
public import LeanVMStatement.Probability

@[expose] public section

/-!
# Means over coins, and a potential on the lazily sampled permutation

The statement's probabilities (`LeanVMStatement/Probability.lean`) are computed on trees of coins.
Here: the mean of a function over such a tree (`Ex`), of which a probability is a case
(`pr_eq_ex`); what a computation may return (`May`), and a game run against the lazily sampled
permutation with the edges it leaves (`Runs`); and the engine of the Fiat-Shamir argument
(`pr_le_of_potential`): a function of the edges that starts at zero, rises by at most `δ` in the
mean at each fresh call of `π` or `π⁻¹` while there are fewer than `N` edges, and is at least one
wherever an event holds, with at most `N` edges there, bounds the event's probability by `N δ`.
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm

variable {α β : Type}

/-! ## Means -/

/-- **The mean of `f` over the coins of `c`**, every answer of each coin equally likely. -/
noncomputable def Ex (c : Coins α) (f : α → ℚ) : ℚ :=
  match c with
  | .pure a => f a
  | .query n k => (List.ofFn fun i => Ex (k i) f).sum / (n + 1)

theorem ex_pure (a : α) (f : α → ℚ) : Ex (Free.pure a : Coins α) f = f a := by
  rw [Ex]

theorem ex_pure' (a : α) (f : α → ℚ) : Ex (pure a : Coins α) f = f a := ex_pure a f

theorem ex_query (n : ℕ) (k : Fin (n + 1) → Coins α) (f : α → ℚ) :
    Ex (Free.query n k : Coins α) f = (∑ i, Ex (k i) f) / (n + 1) := by
  rw [Ex, List.sum_ofFn]

/-- A probability is the mean of an indicator. -/
theorem pr_eq_ex (c : Coins α) (p : α → Prop) :
    Pr c p = Ex c (fun a => open Classical in if p a then 1 else 0) := by
  induction c with
  | pure a => rw [Pr, ex_pure]
  | query n k ih =>
    rw [Pr, ex_query, List.sum_ofFn]
    simp only [ih]

theorem ex_mono (c : Coins α) {f g : α → ℚ} (h : ∀ a, f a ≤ g a) : Ex c f ≤ Ex c g := by
  induction c with
  | pure a => simpa only [ex_pure] using h a
  | query n k ih =>
    rw [ex_query, ex_query]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ih i) (by positivity)

theorem ex_const (c : Coins α) (r : ℚ) : Ex c (fun _ => r) = r := by
  induction c with
  | pure a => rw [ex_pure]
  | query n k ih =>
    rw [ex_query]
    simp only [ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

theorem ex_add_const (c : Coins α) (f : α → ℚ) (r : ℚ) :
    Ex c (fun a => f a + r) = Ex c f + r := by
  induction c with
  | pure a => rw [ex_pure, ex_pure]
  | query n k ih =>
    rw [ex_query, ex_query]
    simp only [ih, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

theorem ex_add (c : Coins α) (f g : α → ℚ) :
    Ex c (fun a => f a + g a) = Ex c f + Ex c g := by
  induction c with
  | pure a => rw [ex_pure, ex_pure, ex_pure]
  | query n k ih =>
    rw [ex_query, ex_query, ex_query]
    simp only [ih, Finset.sum_add_distrib]
    ring

theorem ex_nonneg (c : Coins α) {f : α → ℚ} (h : ∀ a, 0 ≤ f a) : 0 ≤ Ex c f := by
  have := ex_mono c (f := fun _ => 0) h
  rwa [ex_const] at this

theorem ex_le_const (c : Coins α) {f : α → ℚ} {r : ℚ} (h : ∀ a, f a ≤ r) : Ex c f ≤ r := by
  have := ex_mono c (g := fun _ => r) h
  rwa [ex_const] at this

theorem ex_bind (c : Coins α) (g : α → Coins β) (f : β → ℚ) :
    Ex (c >>= g) f = Ex c fun a => Ex (g a) f := by
  induction c with
  | pure a => rw [ex_pure]; rfl
  | query n k ih =>
    show Ex (Free.query n fun r => (k r).bind g) f = _
    rw [ex_query, ex_query]
    exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => ih i)

theorem ex_map (c : Coins α) (g : α → β) (f : β → ℚ) : Ex (g <$> c) f = Ex c (f ∘ g) := by
  show Ex (c >>= fun a => pure (g a)) f = _
  rw [ex_bind]
  rfl

/-- The mean over a coin. -/
theorem ex_coin (n : ℕ) (f : Fin (n + 1) → ℚ) : Ex (coin n) f = (∑ i, f i) / (n + 1) := by
  show Ex (Free.query n Free.pure) f = _
  rw [ex_query]
  simp only [ex_pure]

/-- The mean over a uniform element of a list that is not empty: the list's mean. -/
theorem ex_uniformElementOr (otherwise : Coins α) (l : List α) (hl : l ≠ []) (f : α → ℚ) :
    Ex (uniformElementOr otherwise l) f = (l.map f).sum / l.length := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [uniformElementOr, ex_map, ex_coin, ← List.sum_ofFn]
    congr 1
    · congr 1
      apply List.ext_getElem <;> simp
    · simp

attribute [irreducible] Ex

/-! ## What a computation may return -/

/-- **What a computation may return**: its value at some answers of its coins. -/
inductive May : Coins α → α → Prop
  | pure (a : α) : May (Free.pure a) a
  | query {n : ℕ} {k : Fin (n + 1) → Coins α} {b : α} (i : Fin (n + 1)) :
      May (k i) b → May (Free.query n k) b

theorem may_pure (a b : α) : May (pure a : Coins α) b ↔ b = a := by
  show May (Free.pure a) b ↔ _
  exact ⟨fun h => by cases h; rfl, fun h => h ▸ May.pure a⟩

theorem may_bind (c : Coins α) (g : α → Coins β) (b : β) :
    May (c >>= g) b ↔ ∃ a, May c a ∧ May (g a) b := by
  induction c with
  | pure a =>
    show May (g a) b ↔ _
    exact ⟨fun h => ⟨a, May.pure a, h⟩, fun ⟨a', h₁, h⟩ => by cases h₁; exact h⟩
  | query n k ih =>
    show May (Free.query n fun r => (k r).bind g) b ↔ _
    constructor
    · intro h
      cases h with
      | query i h =>
        obtain ⟨a, ha, hb⟩ := (ih i).mp h
        exact ⟨a, May.query i ha, hb⟩
    · rintro ⟨a, ha, hb⟩
      cases ha with
      | query i ha => exact May.query i ((ih i).mpr ⟨a, ha, hb⟩)

theorem may_map (c : Coins α) (g : α → β) (b : β) :
    May (g <$> c) b ↔ ∃ a, May c a ∧ b = g a := by
  show May (c >>= fun a => pure (g a)) b ↔ _
  simp only [may_bind, may_pure]

theorem may_coin (n : ℕ) (i : Fin (n + 1)) : May (coin n) i := May.query i (May.pure i)

/-- The mean is monotone in a function's values on what the computation may return. -/
theorem ex_mono_may (c : Coins α) {f g : α → ℚ} (h : ∀ a, May c a → f a ≤ g a) :
    Ex c f ≤ Ex c g := by
  induction c with
  | pure a => simpa only [ex_pure] using h a (May.pure a)
  | query n k ih =>
    rw [ex_query, ex_query]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => ih i fun a ha => h a (May.query i ha)) (by positivity)

/-! ## What a game may return, with the edges it leaves -/

theorem stateCount_pos : 0 < stateCount := Nat.pow_pos (by unfold P; norm_num)

theorem mem_allStates_stateOfNat {n : ℕ} (h : n < stateCount) : stateOfNat n ∈ allStates :=
  List.mem_map.mpr ⟨n, List.mem_range.mpr h, rfl⟩

/-- The states a fresh answer is drawn from: those outside `used`, or every state when none is
left. -/
noncomputable def drawSet (used : List PoseidonState) : List PoseidonState :=
  if allStates.filter (· ∉ used) = [] then allStates else allStates.filter (· ∉ used)

theorem may_uniformElementOr (otherwise : Coins α) (l : List α) (a : α)
    (h : May (uniformElementOr otherwise l) a) : a ∈ l ∨ l = [] ∧ May otherwise a := by
  cases l with
  | nil => exact Or.inr ⟨rfl, h⟩
  | cons x xs =>
    obtain ⟨i, -, rfl⟩ := (may_map _ _ _).mp h
    exact Or.inl (List.get_mem _ _)

theorem may_freshState {used : List PoseidonState} {y : PoseidonState}
    (h : May (freshState used) y) : y ∈ drawSet used := by
  unfold drawSet
  rcases may_uniformElementOr _ _ _ h with h | ⟨hl, h⟩
  · rw [ite_eq_right (List.ne_nil_of_mem h)]; exact h
  · rw [ite_eq_left hl]
    obtain ⟨i, -, rfl⟩ := (may_map _ _ _).mp h
    refine mem_allStates_stateOfNat ?_
    exact Nat.lt_of_lt_of_eq i.isLt (Nat.sub_add_cancel stateCount_pos)

/-- **A game, from the edges `E`, may return `a` and leave the edges `E'`.** -/
def Runs (game : Comp α) (E : Edges) (a : α) (E' : Edges) : Prop :=
  May ((game.interp lazyPermutation).run E) (a, E')

/-- A query's answer and the edges after it, from the edges `E`. -/
def StepTo (q : Query) (E : Edges) (r : q.Answer) (E' : Edges) : Prop :=
  May (lazyPermutation q E) (r, E')

theorem runs_pure (a b : α) (E E' : Edges) :
    Runs (Free.pure a : Comp α) E b E' ↔ b = a ∧ E' = E := by
  show May (pure (a, E)) (b, E') ↔ _
  rw [may_pure, Prod.mk.injEq]

theorem runs_query (q : Query) (k : q.Answer → Comp α) (E : Edges) (a : α) (E' : Edges) :
    Runs (Free.query q k) E a E' ↔ ∃ r E₁, StepTo q E r E₁ ∧ Runs (k r) E₁ a E' := by
  show May (lazyPermutation q E >>= fun p => ((k p.1).interp lazyPermutation).run p.2) (a, E') ↔ _
  rw [may_bind]
  exact ⟨fun ⟨p, h₁, h₂⟩ => ⟨p.1, p.2, h₁, h₂⟩, fun ⟨r, E₁, h₁, h₂⟩ => ⟨(r, E₁), h₁, h₂⟩⟩

theorem stepTo_coin {n : ℕ} {E E' : Edges} {i : Fin (n + 1)} (h : StepTo (.coin n) E i E') :
    E' = E := by
  obtain ⟨j, -, h⟩ := (may_bind _ _ _).mp h
  exact (Prod.mk.inj ((may_pure _ _).mp h)).2

/-- A call of `π`: a recorded answer, or a state drawn outside the range, with the edge added. -/
theorem stepTo_forward {x y : PoseidonState} {E E' : Edges}
    (h : StepTo (.permutation (.forward x)) E y E') :
    (List.lookup x E = some y ∧ E' = E)
      ∨ (List.lookup x E = none ∧ y ∈ drawSet (E.map Prod.snd) ∧ E' = (x, y) :: E) := by
  simp only [StepTo, lazyPermutation] at h
  split at h
  · next y' hy =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((may_pure _ _).mp h)
    exact Or.inl ⟨hy, rfl⟩
  · next hy =>
    obtain ⟨y', hy', h⟩ := (may_map _ _ _).mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Or.inr ⟨hy, may_freshState hy', rfl⟩

/-- A call of `π⁻¹`: a recorded answer, or a state drawn outside the domain, with the edge
added. -/
theorem stepTo_inverse {x y : PoseidonState} {E E' : Edges}
    (h : StepTo (.permutation (.inverse y)) E x E') :
    (List.lookup y (E.map Prod.swap) = some x ∧ E' = E)
      ∨ (List.lookup y (E.map Prod.swap) = none ∧ x ∈ drawSet (E.map Prod.fst)
        ∧ E' = (x, y) :: E) := by
  simp only [StepTo, lazyPermutation] at h
  split at h
  · next x' hx =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((may_pure _ _).mp h)
    exact Or.inl ⟨hx, rfl⟩
  · next hx =>
    obtain ⟨x', hx', h⟩ := (may_map _ _ _).mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Or.inr ⟨hx, may_freshState hx', rfl⟩

/-! ## The free monad is lawful -/

instance {Q : Type} {A : Q → Type} : LawfulMonad (Free Q A) := LawfulMonad.mk'
  (id_map := fun x => by
    show Free.bind x (Free.pure ∘ id) = x
    induction x with
    | pure a => rfl
    | query q k ih => simp only [Free.bind]; congr; funext r; exact ih r)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    show Free.bind (Free.bind x f) g = Free.bind x (fun a => Free.bind (f a) g)
    induction x with
    | pure a => rfl
    | query q k ih => simp only [Free.bind]; congr; funext r; exact ih r)

/-! ## The potential -/

/-- A potential, zero past `N` edges. -/
noncomputable def capped (Ψ : Edges → ℚ) (N : ℕ) (E : Edges) : ℚ :=
  if E.length ≤ N then Ψ E else 0

/-- What is left of the potential's budget at the edges `E`. -/
noncomputable def budget (N : ℕ) (δ : ℚ) (E : Edges) : ℚ := ((N - E.length : ℕ) : ℚ) * δ

/-- One fresh call: the capped potential and what is left of the budget, in the mean, are at
most what they were. -/
theorem ex_fresh_step (Ψ : Edges → ℚ) (hΨ : ∀ E, 0 ≤ Ψ E) (N : ℕ) (δ : ℚ) (hδ : 0 ≤ δ)
    (E : Edges) (used : List PoseidonState) (edge : PoseidonState → PoseidonState × PoseidonState)
    (h : E.length < N → Ex (freshState used) (fun z => Ψ (edge z :: E)) ≤ Ψ E + δ) :
    Ex (freshState used) (fun z => capped Ψ N (edge z :: E) + budget N δ (edge z :: E))
      ≤ capped Ψ N E + budget N δ E := by
  by_cases hE : E.length < N
  · have h1 : ∀ z, capped Ψ N (edge z :: E) + budget N δ (edge z :: E)
        = Ψ (edge z :: E) + ((N - (E.length + 1) : ℕ) : ℚ) * δ := fun z => by
      simp only [capped, budget, List.length_cons, ite_eq_left (Nat.succ_le_of_lt hE)]
    rw [funext h1, ex_add_const, capped, budget, ite_eq_left hE.le]
    have h3 : ((N - E.length : ℕ) : ℚ) = ((N - (E.length + 1) : ℕ) : ℚ) + 1 := by
      have : N - E.length = N - (E.length + 1) + 1 := by omega
      rw [this]; push_cast; ring
    rw [h3]
    linarith [h hE]
  · have h1 : ∀ z, capped Ψ N (edge z :: E) + budget N δ (edge z :: E) = 0 := fun z => by
      have h4 : ¬ E.length + 1 ≤ N := by omega
      have h5 : N - (E.length + 1) = 0 := by omega
      simp only [capped, budget, List.length_cons, ite_eq_right h4, h5, Nat.cast_zero, zero_mul,
        add_zero]
    rw [funext h1, ex_const]
    refine add_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) hδ)
    unfold capped
    split
    · exact hΨ E
    · exact le_rfl

/-- **The potential along a game**, to any function of the game's end that the capped potential
and what is left of the budget bound. If `Ψ`, never negative, rises by at most `δ` in the mean at
each fresh call of `π` or `π⁻¹` from fewer than `N` edges, the function's mean is at most `Ψ`
before the game plus `δ` for each edge short of `N`. -/
theorem ex_run_le_of (Ψ : Edges → ℚ) (hΨ : ∀ E, 0 ≤ Ψ E) (N : ℕ) (δ : ℚ) (hδ : 0 ≤ δ)
    (hfwd : ∀ E x, E.length < N → List.lookup x E = none →
      Ex (freshState (E.map Prod.snd)) (fun y => Ψ ((x, y) :: E)) ≤ Ψ E + δ)
    (hinv : ∀ E y, E.length < N → List.lookup y (E.map Prod.swap) = none →
      Ex (freshState (E.map Prod.fst)) (fun x => Ψ ((x, y) :: E)) ≤ Ψ E + δ)
    (game : Comp α) (E : Edges) (f : α × Edges → ℚ)
    (hf : ∀ a E', Runs game E a E' → f (a, E') ≤ capped Ψ N E' + budget N δ E') :
    Ex ((game.interp lazyPermutation).run E) f ≤ capped Ψ N E + budget N δ E := by
  induction game generalizing E with
  | pure a =>
    show Ex (pure (a, E)) _ ≤ _
    rw [ex_pure']
    exact hf a E ((runs_pure _ _ _ _).mpr ⟨rfl, rfl⟩)
  | query q k ih =>
    show Ex (lazyPermutation q E >>= fun p => ((k p.1).interp lazyPermutation).run p.2) _ ≤ _
    rw [ex_bind]
    have step : ∀ p : q.Answer × Edges, May (lazyPermutation q E) p →
        Ex (((k p.1).interp lazyPermutation).run p.2) f
          ≤ capped Ψ N p.2 + budget N δ p.2 := fun p hp =>
      ih p.1 p.2 fun a E' hr => hf a E' ((runs_query _ _ _ _ _).mpr ⟨p.1, p.2, hp, hr⟩)
    refine (ex_mono_may _ step).trans ?_
    cases q with
    | coin n =>
      show Ex (coin n >>= fun i => pure (i, E)) _ ≤ _
      rw [ex_bind]
      simp only [ex_pure', ex_const, le_refl]
    | permutation q =>
      cases q with
      | forward x =>
        simp only [lazyPermutation]
        split
        · rw [ex_pure']
        · next hx =>
          rw [ex_map]
          exact ex_fresh_step Ψ hΨ N δ hδ E _ (fun y => (x, y)) fun hE => hfwd E x hE hx
      | inverse y =>
        simp only [lazyPermutation]
        split
        · rw [ex_pure']
        · next hy =>
          rw [ex_map]
          exact ex_fresh_step Ψ hΨ N δ hδ E _ (fun x => (x, y)) fun hE => hinv E y hE hy

/-- **The potential along a game.** The mean of `Ψ` after a game, counted as zero past `N` edges,
is at most `Ψ` before it plus `δ` for each edge short of `N`. -/
theorem ex_run_le_potential (Ψ : Edges → ℚ) (hΨ : ∀ E, 0 ≤ Ψ E) (N : ℕ) (δ : ℚ) (hδ : 0 ≤ δ)
    (hfwd : ∀ E x, E.length < N → List.lookup x E = none →
      Ex (freshState (E.map Prod.snd)) (fun y => Ψ ((x, y) :: E)) ≤ Ψ E + δ)
    (hinv : ∀ E y, E.length < N → List.lookup y (E.map Prod.swap) = none →
      Ex (freshState (E.map Prod.fst)) (fun x => Ψ ((x, y) :: E)) ≤ Ψ E + δ)
    (game : Comp α) (E : Edges) :
    Ex ((game.interp lazyPermutation).run E) (fun r => capped Ψ N r.2)
      ≤ capped Ψ N E + budget N δ E :=
  ex_run_le_of Ψ hΨ N δ hδ hfwd hinv game E _ fun _ _ _ =>
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ)

/-- **A potential bounds an event's probability.** Let `Ψ`, a function of the edges that is never
negative, be zero on no edge and rise by at most `δ` in the mean at each fresh call of `π` or
`π⁻¹` from fewer than `N` edges. If, wherever a game's event holds, there are at most `N` edges
and `Ψ` is at least one, the event's probability is at most `N δ`. -/
theorem pr_le_of_potential (Ψ : Edges → ℚ) (hΨ : ∀ E, 0 ≤ Ψ E) (h0 : Ψ [] = 0) (N : ℕ) (δ : ℚ)
    (hδ : 0 ≤ δ)
    (hfwd : ∀ E x, E.length < N → List.lookup x E = none →
      Ex (freshState (E.map Prod.snd)) (fun y => Ψ ((x, y) :: E)) ≤ Ψ E + δ)
    (hinv : ∀ E y, E.length < N → List.lookup y (E.map Prod.swap) = none →
      Ex (freshState (E.map Prod.fst)) (fun x => Ψ ((x, y) :: E)) ≤ Ψ E + δ)
    (game : Comp α) (bad : α → Prop)
    (hbad : ∀ a E, Runs game [] a E → bad a → E.length ≤ N ∧ 1 ≤ Ψ E) :
    Pr (Rpm.run game) bad ≤ N * δ := by
  have h := ex_run_le_potential Ψ hΨ N δ hδ hfwd hinv game []
  simp only [capped, budget, List.length_nil, Nat.zero_le, ↓reduceIte, h0, zero_add,
    Nat.sub_zero] at h
  refine le_trans ?_ h
  show Pr (Prod.fst <$> (game.interp lazyPermutation).run []) bad ≤ _
  rw [pr_eq_ex, ex_map]
  refine ex_mono_may _ fun r hr => ?_
  by_cases hb : bad r.1
  · obtain ⟨hlen, hΨ1⟩ := hbad r.1 r.2 hr hb
    simp only [Function.comp, ite_eq_left hb, ite_eq_left hlen]
    exact hΨ1
  · simp only [Function.comp, ite_eq_right hb]
    split
    · exact hΨ _
    · exact le_rfl

/-! ## Two phases -/

/-- A game in two phases runs the first, then the second from the edges the first leaves. -/
theorem run_bind_eq (A : Comp β) (V : β → Comp α) (E : Edges) :
    ((A >>= V).interp lazyPermutation).run E
      = (A.interp lazyPermutation).run E >>=
        fun p => ((V p.1).interp lazyPermutation).run p.2 := by
  show ((Free.bind A V).interp lazyPermutation).run E = _
  induction A generalizing E with
  | pure b => rfl
  | query q k ih =>
    show (lazyPermutation q E >>=
        fun p => ((Free.bind (k p.1) V).interp lazyPermutation).run p.2)
      = (lazyPermutation q E >>= fun p => ((k p.1).interp lazyPermutation).run p.2) >>= _
    rw [bind_assoc]
    congr 1
    funext p
    exact ih p.1 p.2

/-- **A potential for each phase bounds an event's probability.** A game runs `A`, then `V` on
its value. `Ψ` is a potential of the whole game, rising by at most `δ₁`; `Φ`, of `A`'s value and
edges, is a potential of the second phase, zero when it starts and rising by at most `δ₂`. If,
wherever the event holds, there are at most `N` edges and the two add up to at least one, the
event's probability is at most `N (δ₁ + δ₂)`. -/
theorem pr_two_phase (Ψ : Edges → ℚ) (hΨ : ∀ E, 0 ≤ Ψ E) (h0 : Ψ [] = 0) (N : ℕ) (δ₁ δ₂ : ℚ)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hfwd : ∀ E x, E.length < N → List.lookup x E = none →
      Ex (freshState (E.map Prod.snd)) (fun y => Ψ ((x, y) :: E)) ≤ Ψ E + δ₁)
    (hinv : ∀ E y, E.length < N → List.lookup y (E.map Prod.swap) = none →
      Ex (freshState (E.map Prod.fst)) (fun x => Ψ ((x, y) :: E)) ≤ Ψ E + δ₁)
    (Φ : β → Edges → Edges → ℚ) (hΦ : ∀ b E₁ E, 0 ≤ Φ b E₁ E) (hΦ0 : ∀ b E₁, Φ b E₁ E₁ = 0)
    (hΦfwd : ∀ b E₁ E x, E.length < N → List.lookup x E = none →
      Ex (freshState (E.map Prod.snd)) (fun y => Φ b E₁ ((x, y) :: E)) ≤ Φ b E₁ E + δ₂)
    (hΦinv : ∀ b E₁ E y, E.length < N → List.lookup y (E.map Prod.swap) = none →
      Ex (freshState (E.map Prod.fst)) (fun x => Φ b E₁ ((x, y) :: E)) ≤ Φ b E₁ E + δ₂)
    (A : Comp β) (V : β → Comp α) (bad : α → Prop)
    (hbad : ∀ b E₁ a E, Runs A [] b E₁ → Runs (V b) E₁ a E → bad a →
      E.length ≤ N ∧ 1 ≤ Ψ E + Φ b E₁ E) :
    Pr (Rpm.run (A >>= V)) bad ≤ N * (δ₁ + δ₂) := by
  have hδ : 0 ≤ δ₁ + δ₂ := add_nonneg hδ₁ hδ₂
  -- the second phase, from where the first ends
  have hsecond : ∀ b E₁, Runs A [] b E₁ →
      Ex (((V b).interp lazyPermutation).run E₁)
          ((fun a => open Classical in if bad a then (1 : ℚ) else 0) ∘ Prod.fst)
        ≤ capped Ψ N E₁ + budget N (δ₁ + δ₂) E₁ := by
    intro b E₁ hrun₁
    have h2 := ex_run_le_potential (fun E => Ψ E + Φ b E₁ E)
      (fun E => add_nonneg (hΨ E) (hΦ b E₁ E)) N (δ₁ + δ₂) hδ
      (fun E x hE hx => by
        show Ex _ (fun y => Ψ ((x, y) :: E) + Φ b E₁ ((x, y) :: E)) ≤ Ψ E + Φ b E₁ E + (δ₁ + δ₂)
        rw [ex_add]
        linarith [hfwd E x hE hx, hΦfwd b E₁ E x hE hx])
      (fun E y hE hy => by
        show Ex _ (fun x => Ψ ((x, y) :: E) + Φ b E₁ ((x, y) :: E)) ≤ Ψ E + Φ b E₁ E + (δ₁ + δ₂)
        rw [ex_add]
        linarith [hinv E y hE hy, hΦinv b E₁ E y hE hy])
      (V b) E₁
    refine le_trans (ex_mono_may _ fun r hr => ?_) (h2.trans ?_)
    · by_cases hb : bad r.1
      · obtain ⟨hlen, h1⟩ := hbad b E₁ r.1 r.2 hrun₁ hr hb
        simp only [Function.comp, ite_eq_left hb, capped, ite_eq_left hlen]
        exact h1
      · simp only [Function.comp, ite_eq_right hb, capped]
        split
        · exact add_nonneg (hΨ _) (hΦ _ _ _)
        · exact le_rfl
    · simp only [capped, hΦ0, add_zero, le_refl]
  have h := ex_run_le_of Ψ hΨ N (δ₁ + δ₂) hδ
    (fun E x hE hx => (hfwd E x hE hx).trans (by linarith))
    (fun E y hE hy => (hinv E y hE hy).trans (by linarith)) A []
    (fun p => Ex (((V p.1).interp lazyPermutation).run p.2)
      ((fun a => open Classical in if bad a then (1 : ℚ) else 0) ∘ Prod.fst))
    hsecond
  simp only [capped, budget, List.length_nil, Nat.zero_le, ↓reduceIte, h0, zero_add,
    Nat.sub_zero] at h
  refine le_trans (le_of_eq ?_) h
  show Pr (Prod.fst <$> ((A >>= V).interp lazyPermutation).run []) bad = _
  rw [pr_eq_ex, ex_map, run_bind_eq, ex_bind]

end LeanVM.Fs
