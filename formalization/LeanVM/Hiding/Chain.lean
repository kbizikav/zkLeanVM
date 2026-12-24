module

public import LeanVM.Hiding.Hidden

@[expose] public section

/-!
# The sponge's chain of calls

The overwrite sponge (`absorb`) calls the permutation once a chunk, on the capacity of the last
answer and the chunk. Against the lazily sampled permutation it runs as a chain whose answers
are uniform states, each recorded as an edge (`chain`), unless an input was already asked or an
answer was already given (`bad`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs

variable {α : Type}

/-- The input of a step of the overwrite sponge: the capacity of `s`, then the chunk `c`. -/
def stepInput (s : PoseidonState) (c : Half) : PoseidonState :=
  splitEquiv.symm ((splitEquiv s).1, c)

/-- The overwrite sponge from `s`: one call of the permutation a chunk. -/
def absorb : PoseidonState → List Half → Comp PoseidonState
  | s, [] => pure s
  | s, c :: cs => Free.query (.permutation (.forward (stepInput s c))) fun y => absorb y cs

/-- A uniform state. -/
noncomputable def anyState : Coins PoseidonState := freshState []

/-- The sponge's chain with every answer a uniform state, recorded as an edge on `H`. -/
noncomputable def chain : PoseidonState → List Half → Edges → Coins (PoseidonState × Edges)
  | s, [], H => pure (s, H)
  | s, c :: cs, H => anyState >>= fun y => chain y cs ((stepInput s c, y) :: H)

/-- What the chain may run into from the edges `E`: an input already asked, and twice the share
of the states already used. -/
noncomputable def bad : PoseidonState → List Half → Edges → ℚ
  | _, [], _ => 0
  | s, c :: cs, E =>
    ind (stepInput s c ∈ E.map Prod.fst) + 2 * E.length / stateCount
      + Ex anyState fun y => bad y cs ((stepInput s c, y) :: E)

theorem bad_nonneg (s : PoseidonState) (cs : List Half) (E : Edges) : 0 ≤ bad s cs E := by
  induction cs generalizing s E with
  | nil => simp [bad]
  | cons c cs ih =>
    rw [bad]
    have h1 := ind_nonneg (stepInput s c ∈ E.map Prod.fst)
    have h2 : (0 : ℚ) ≤ 2 * E.length / stateCount := by positivity
    have h3 := ex_nonneg anyState fun y => ih y ((stepInput s c, y) :: E)
    linarith

theorem stateCount_pos' : (0 : ℚ) < stateCount := by exact_mod_cast stateCount_pos

/-- **The sponge runs as its ideal chain**, from the edges `H ++ E`, but for `bad`. -/
theorem ex_absorb (E : Edges) {G : PoseidonState → Edges → ℚ} (hG : ∀ s E', 0 ≤ G s E' ∧ G s E' ≤ 1)
    (cs : List Half) : ∀ (s : PoseidonState) (H : Edges),
    |Ex (((absorb s cs).interp lazyPermutation).run (H ++ E)) (fun p => G p.1 p.2)
      - Ex (chain s cs H) (fun p => G p.1 (p.2 ++ E))| ≤ bad s cs (H ++ E) := by
  induction cs with
  | nil =>
    intro s H
    show |Ex (pure (s, H ++ E) : Coins _) _ - Ex (pure (s, H) : Coins _) _| ≤ _
    rw [ex_pure', ex_pure', sub_self, abs_zero]
    exact bad_nonneg _ _ _
  | cons c cs ih =>
    intro s H
    set x := stepInput s c
    have hreal : ∀ E', 0 ≤ Ex (((absorb s (c :: cs)).interp lazyPermutation).run E')
        (fun p => G p.1 p.2) ∧
        Ex (((absorb s (c :: cs)).interp lazyPermutation).run E') (fun p => G p.1 p.2) ≤ 1 :=
      fun E' => ex_unit _ fun p => hG p.1 p.2
    have hideal := ex_unit (chain s (c :: cs) H) fun p => hG p.1 (p.2 ++ E)
    have hrest := ex_nonneg anyState fun y => bad_nonneg y cs ((x, y) :: (H ++ E))
    -- an input already asked, or more edges than states: the bound is at least one
    by_cases htriv : x ∈ (H ++ E).map Prod.fst ∨ stateCount ≤ (H ++ E).length
    · have hone : 1 ≤ bad s (c :: cs) (H ++ E) := by
        rw [bad]
        rcases htriv with h | h
        · rw [ind_of h]
          have : (0 : ℚ) ≤ 2 * (H ++ E).length / stateCount := by positivity
          linarith
        · have : (1 : ℚ) ≤ 2 * (H ++ E).length / stateCount := by
            rw [le_div_iff₀ stateCount_pos']
            have : (stateCount : ℚ) ≤ (H ++ E).length := by exact_mod_cast h
            linarith
          have h0 := ind_nonneg (x ∈ (H ++ E).map Prod.fst)
          linarith
      have := hreal (H ++ E)
      rw [abs_le]
      constructor <;> linarith [hideal.1, hideal.2]
    rw [not_or, not_le] at htriv
    obtain ⟨hx, hlen⟩ := htriv
    have hl : List.lookup x (H ++ E) = none := lookup_eq_none.mpr hx
    show |Ex (((Free.query (.permutation (.forward x)) fun y => absorb y cs : Comp _).interp
        lazyPermutation).run (H ++ E)) _ - Ex (anyState >>= fun y => chain y cs ((x, y) :: H)) _|
      ≤ _
    rw [ex_run_query, lazy_forward_none hl, ex_map, ex_bind, bad, ind_of_not hx, zero_add]
    have hstep := fresh_step (used₁ := (H ++ E).map Prod.snd) (used₂ := []) (N := 0)
      (X := (H ++ E).map Prod.snd)
      (g₁ := fun y => Ex (((absorb y cs).interp lazyPermutation).run ((x, y) :: (H ++ E)))
        (fun p => G p.1 p.2))
      (g₂ := fun y => Ex (chain y cs ((x, y) :: H)) (fun p => G p.1 (p.2 ++ E)))
      (b := fun y => bad y cs ((x, y) :: (H ++ E)))
      (by simp) (fun s hs => Or.inr hs) (by simp)
      (by rw [List.length_map]; omega)
      (fun y => ex_unit _ fun p => hG p.1 p.2) (fun y => ex_unit _ fun p => hG p.1 (p.2 ++ E))
      (fun y => bad_nonneg _ _ _) (fun y _ => ih y ((x, y) :: H))
    refine hstep.trans ?_
    rw [List.length_map, Nat.cast_zero, sub_zero]
    have : ((H ++ E).length : ℚ) / stateCount ≤ 2 * (H ++ E).length / stateCount :=
      div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg _ : (0 : ℚ) ≤ (H ++ E).length)])
        stateCount_pos'.le
    show Ex anyState _ + _ ≤ _
    linarith

/-! ## Uniform states -/

theorem stateCount_eq : (stateCount : ℚ) = (P : ℚ) ^ 16 := by
  unfold stateCount; push_cast; rfl

theorem ex_anyState (g : PoseidonState → ℚ) : Ex anyState g = (∑ s, g s) / stateCount := by
  have hf : allStates.filter (· ∉ ([] : List PoseidonState)) = allStates :=
    List.filter_eq_self.mpr fun s _ => by simp
  have hne : allStates ≠ [] := List.ne_nil_of_mem (mem_allStates (stateOfNat 0))
  unfold anyState freshState
  rw [hf, ex_uniformElementOr _ _ hne, sum_allStates, length_allStates]

theorem card_half' : (Fintype.card Half : ℚ) = (P : ℚ) ^ 8 := by
  rw [card_half]; push_cast; rfl

/-- The capacity of one uniform state and the rate of another make a uniform state. -/
theorem ex_anyState_split (h : PoseidonState → ℚ) :
    Ex anyState h = Ex anyState fun u => Ex anyState fun v =>
      h (splitEquiv.symm ((splitEquiv u).1, (splitEquiv v).2)) := by
  simp only [ex_anyState, div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : ∑ u, ∑ v, h (splitEquiv.symm ((splitEquiv u).1, (splitEquiv v).2))
      = (P : ℚ) ^ 16 * ∑ y, h y := by
    rw [sum_states]
    simp only [Equiv.apply_symm_apply]
    have hin : ∀ c : Half, ∑ v, h (splitEquiv.symm (c, (splitEquiv v).2))
        = (P : ℚ) ^ 8 * ∑ r : Half, h (splitEquiv.symm (c, r)) := by
      intro c
      rw [sum_states]
      simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        card_half']
    simp only [hin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_half', ← Finset.mul_sum]
    rw [sum_states (fun y => h y)]
    ring
  rw [hsum, stateCount_eq]
  have hP : (0 : ℚ) < (P : ℚ) ^ 16 := by
    have : (0 : ℚ) < P := by unfold P; norm_num
    positivity
  field_simp

theorem ex_any_eq (z : PoseidonState) : Ex anyState (fun y => ind (y = z)) = 1 / stateCount := by
  rw [ex_anyState, Fintype.sum_eq_single z fun y hy => ind_of_not hy, ind_of rfl]

theorem ex_any_mem (D : List PoseidonState) :
    Ex anyState (fun y => ind (y ∈ D)) ≤ D.length / stateCount := by
  induction D with
  | nil => simp [ind, ex_const]
  | cons a D ih =>
    refine (ex_mono anyState fun y => ind_mem_cons y a D).trans ?_
    rw [ex_add, ex_any_eq, List.length_cons]
    push_cast
    rw [add_div]
    linarith

/-- A step's input from a uniform state: its capacity is uniform. -/
theorem ex_any_step (c : Half) (z : PoseidonState) :
    Ex anyState (fun y => ind (stepInput y c = z)) ≤ 1 / (P : ℚ) ^ 8 := by
  rw [ex_anyState, sum_states]
  have hstep : ∀ u r : Half, stepInput (splitEquiv.symm (u, r)) c = splitEquiv.symm (u, c) := by
    intro u r; simp [stepInput]
  simp only [hstep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_half']
  have hle : ∑ u : Half, ind (splitEquiv.symm (u, c) = z) ≤ 1 := by
    calc ∑ u : Half, ind (splitEquiv.symm (u, c) = z)
        ≤ ∑ u : Half, ind (u = (splitEquiv z).1) :=
          Finset.sum_le_sum fun u _ => ind_mono fun h => by rw [← h]; simp
      _ = 1 := by
          rw [Fintype.sum_eq_single _ fun u hu => ind_of_not hu, ind_of rfl]
  have hP : (0 : ℚ) < (P : ℚ) ^ 8 := by
    have : (0 : ℚ) < P := by unfold P; norm_num
    positivity
  rw [← Finset.mul_sum, stateCount_eq, show (P : ℚ) ^ 16 = (P : ℚ) ^ 8 * (P : ℚ) ^ 8 by ring,
    mul_div_mul_left _ _ hP.ne']
  exact div_le_div_of_nonneg_right hle hP.le

theorem ex_any_step_mem (c : Half) (D : List PoseidonState) :
    Ex anyState (fun y => ind (stepInput y c ∈ D)) ≤ D.length / (P : ℚ) ^ 8 := by
  induction D with
  | nil => simp [ind, ex_const]
  | cons a D ih =>
    refine (ex_mono anyState fun y => ind_mem_cons _ a D).trans ?_
    rw [ex_add, List.length_cons]
    push_cast
    rw [add_div]
    linarith [ex_any_step c a]

/-! ## The ideal chain's edges -/

theorem ind_not_inj_cons (E : Edges) (x y : PoseidonState) :
    ind (¬ Inj ((x, y) :: E)) ≤ ind (¬ Inj E) + ind (x ∈ E.map Prod.fst) + ind (y ∈ E.map Prod.snd) := by
  by_cases hE : Inj E
  · by_cases hx : x ∈ E.map Prod.fst
    · rw [ind_of hx]; linarith [ind_le_one (¬ Inj ((x, y) :: E)), ind_nonneg (¬ Inj E),
        ind_nonneg (y ∈ E.map Prod.snd)]
    · by_cases hy : y ∈ E.map Prod.snd
      · rw [ind_of hy]; linarith [ind_le_one (¬ Inj ((x, y) :: E)), ind_nonneg (¬ Inj E),
          ind_nonneg (x ∈ E.map Prod.fst)]
      · rw [ind_of_not (not_not.mpr (inj_cons hE hx hy))]
        linarith [ind_nonneg (¬ Inj E), ind_nonneg (x ∈ E.map Prod.fst),
          ind_nonneg (y ∈ E.map Prod.snd)]
  · rw [ind_of hE]; linarith [ind_le_one (¬ Inj ((x, y) :: E)), ind_nonneg (x ∈ E.map Prod.fst),
      ind_nonneg (y ∈ E.map Prod.snd)]

/-- The ideal chain's edges fit the permutation's but for `bad`. -/
theorem ex_chain_inj (E : Edges) (cs : List Half) : ∀ (s : PoseidonState) (H : Edges),
    Ex (chain s cs H) (fun p => ind (¬ Inj (p.2 ++ E)))
      ≤ ind (¬ Inj (H ++ E)) + bad s cs (H ++ E) := by
  induction cs with
  | nil =>
    intro s H
    show Ex (pure (s, H) : Coins _) _ ≤ _
    rw [ex_pure']
    linarith [bad_nonneg s [] (H ++ E)]
  | cons c cs ih =>
    intro s H
    set x := stepInput s c
    show Ex (anyState >>= fun y => chain y cs ((x, y) :: H)) _ ≤ _
    rw [ex_bind, bad]
    have hstep : ∀ y, Ex (chain y cs ((x, y) :: H)) (fun p => ind (¬ Inj (p.2 ++ E)))
        ≤ (ind (y ∈ (H ++ E).map Prod.snd) + bad y cs ((x, y) :: (H ++ E)))
          + (ind (¬ Inj (H ++ E)) + ind (x ∈ (H ++ E).map Prod.fst)) := fun y => by
      have hi := ih y ((x, y) :: H)
      simp only [List.cons_append] at hi
      linarith [ind_not_inj_cons (H ++ E) x y]
    refine (ex_mono anyState hstep).trans ?_
    rw [ex_add_const, ex_add]
    have hy := ex_any_mem ((H ++ E).map Prod.snd)
    rw [List.length_map] at hy
    have h2 : ((H ++ E).length : ℚ) / stateCount ≤ 2 * (H ++ E).length / stateCount :=
      div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg _ : (0 : ℚ) ≤ (H ++ E).length)])
        stateCount_pos'.le
    linarith

/-! ## The last answer's rate apart -/

/-- The ideal chain with the last answer's rate `d` given and its capacity uniform. -/
noncomputable def chainD : PoseidonState → List Half → Edges → Half → Coins (PoseidonState × Edges)
  | s, [], H, _ => pure (s, H)
  | s, [c], H, d => anyState >>= fun u => pure (stepInput u d, (stepInput s c, stepInput u d) :: H)
  | s, c :: c' :: cs, H, d => anyState >>= fun y => chainD y (c' :: cs) ((stepInput s c, y) :: H) d

theorem rate_stepInput (u : PoseidonState) (d : Half) : (splitEquiv (stepInput u d)).2 = d := by
  simp [stepInput]

/-- The ideal chain draws its last answer's rate first. -/
theorem ex_chain_rate (c : Half) (cs : List Half) : ∀ (s : PoseidonState) (H : Edges)
    (G : PoseidonState × Edges → ℚ),
    Ex (chain s (c :: cs) H) G = Ex anyState fun v => Ex (chainD s (c :: cs) H (splitEquiv v).2) G := by
  induction cs generalizing c with
  | nil =>
    intro s H G
    show Ex (anyState >>= fun y => (pure (y, (stepInput s c, y) :: H) : Coins _)) G
      = Ex anyState fun v => Ex (anyState >>= fun u =>
        (pure (stepInput u (splitEquiv v).2, (stepInput s c, stepInput u (splitEquiv v).2) :: H) :
          Coins _)) G
    simp only [ex_bind, ex_pure']
    rw [ex_anyState_split, ex_comm]
    rfl
  | cons c' cs ih =>
    intro s H G
    show Ex (anyState >>= fun y => chain y (c' :: cs) ((stepInput s c, y) :: H)) G
      = Ex anyState fun v => Ex (anyState >>= fun y =>
        chainD y (c' :: cs) ((stepInput s c, y) :: H) (splitEquiv v).2) G
    simp only [ex_bind, ih c']
    rw [ex_comm]

/-- An input of the chain: the first, which is known, or one after a uniform answer. -/
theorem ex_chainD_fst (z : PoseidonState) (d : Half) (c : Half) (cs : List Half) :
    ∀ (s : PoseidonState) (H : Edges),
    Ex (chainD s (c :: cs) H d) (fun p => ind (z ∈ p.2.map Prod.fst))
      ≤ ind (z ∈ H.map Prod.fst) + ind (z = stepInput s c) + cs.length / (P : ℚ) ^ 8 := by
  induction cs generalizing c with
  | nil =>
    intro s H
    show Ex (anyState >>= fun u => (pure (stepInput u d, (stepInput s c, stepInput u d) :: H) :
      Coins _)) _ ≤ _
    simp only [ex_bind, ex_pure', List.map_cons, List.length_nil, Nat.cast_zero, zero_div, add_zero]
    refine ex_le_const _ fun u => ?_
    have := ind_mem_cons z (stepInput s c) (H.map Prod.fst)
    linarith
  | cons c' cs ih =>
    intro s H
    show Ex (anyState >>= fun y => chainD y (c' :: cs) ((stepInput s c, y) :: H) d) _ ≤ _
    rw [ex_bind]
    refine (ex_mono anyState fun y => ih c' y ((stepInput s c, y) :: H)).trans ?_
    rw [ex_add_const, ex_add]
    have h1 : ∀ y : PoseidonState, ind (z ∈ ((stepInput s c, y) :: H).map Prod.fst)
        ≤ ind (z = stepInput s c) + ind (z ∈ H.map Prod.fst) := fun y => by
      rw [List.map_cons]; exact ind_mem_cons _ _ _
    have h2 := ex_le_const anyState h1
    have h3 : Ex anyState (fun y => ind (z = stepInput y c')) ≤ 1 / (P : ℚ) ^ 8 := by
      have := ex_any_step c' z
      simp only [eq_comm (a := z)] at this ⊢
      exact this
    rw [List.length_cons]
    push_cast
    rw [add_div]
    linarith

/-- An answer of the chain: a uniform state, or the last one, whose capacity is uniform. -/
theorem ex_chainD_snd (z : PoseidonState) (d : Half) (c : Half) (cs : List Half) :
    ∀ (s : PoseidonState) (H : Edges),
    Ex (chainD s (c :: cs) H d) (fun p => ind (z ∈ p.2.map Prod.snd))
      ≤ ind (z ∈ H.map Prod.snd) + cs.length / stateCount + 1 / (P : ℚ) ^ 8 := by
  induction cs generalizing c with
  | nil =>
    intro s H
    show Ex (anyState >>= fun u => (pure (stepInput u d, (stepInput s c, stepInput u d) :: H) :
      Coins _)) _ ≤ _
    simp only [ex_bind, ex_pure', List.map_cons, List.length_nil, Nat.cast_zero, zero_div, add_zero]
    have h1 : ∀ u : PoseidonState, ind (z ∈ stepInput u d :: H.map Prod.snd)
        ≤ ind (stepInput u d = z) + ind (z ∈ H.map Prod.snd) := fun u => by
      refine (ind_mem_cons _ _ _).trans ?_
      rw [eq_comm (a := z)]
    refine (ex_mono anyState h1).trans ?_
    rw [ex_add_const]
    linarith [ex_any_step d z]
  | cons c' cs ih =>
    intro s H
    show Ex (anyState >>= fun y => chainD y (c' :: cs) ((stepInput s c, y) :: H) d) _ ≤ _
    rw [ex_bind]
    refine (ex_mono anyState fun y => ih c' y ((stepInput s c, y) :: H)).trans ?_
    rw [ex_add_const, ex_add_const]
    have h1 : ∀ y : PoseidonState, ind (z ∈ ((stepInput s c, y) :: H).map Prod.snd)
        ≤ ind (y = z) + ind (z ∈ H.map Prod.snd) := fun y => by
      rw [List.map_cons]; refine (ind_mem_cons _ _ _).trans ?_; rw [eq_comm (a := z)]
    have hA : Ex anyState (fun y => ind (z ∈ ((stepInput s c, y) :: H).map Prod.snd))
        ≤ 1 / stateCount + ind (z ∈ H.map Prod.snd) :=
      (ex_mono anyState h1).trans (by rw [ex_add_const, ex_any_eq])
    rw [List.length_cons]
    push_cast
    rw [add_div]
    linarith

/-! ## What the chain leaves -/

theorem ex_chain_length (φ : ℕ → ℚ) (cs : List Half) : ∀ (s : PoseidonState) (H : Edges),
    Ex (chain s cs H) (fun p => φ p.2.length) = φ (H.length + cs.length) := by
  induction cs with
  | nil => intro s H; exact ex_pure' (s, H) _
  | cons c cs ih =>
    intro s H
    show Ex (anyState >>= fun y => chain y cs ((stepInput s c, y) :: H)) _ = _
    rw [ex_bind]
    simp only [ih, List.length_cons]
    rw [ex_const]
    congr 1
    omega

/-- In `chainD`, the last answer has the rate `d`. -/
theorem ex_chainD_congr (d c : Half) (cs : List Half) (Φ : Half → PoseidonState × Edges → ℚ) :
    ∀ (s : PoseidonState) (H : Edges),
    Ex (chainD s (c :: cs) H d) (fun p => Φ (splitEquiv p.1).2 p)
      = Ex (chainD s (c :: cs) H d) (fun p => Φ d p) := by
  induction cs generalizing c with
  | nil =>
    intro s H
    show Ex (anyState >>= fun u => (pure (stepInput u d, (stepInput s c, stepInput u d) :: H) :
      Coins _)) _ = Ex (anyState >>= fun u =>
        (pure (stepInput u d, (stepInput s c, stepInput u d) :: H) : Coins _)) _
    simp only [ex_bind, ex_pure', rate_stepInput]
  | cons c' cs ih =>
    intro s H
    show Ex (anyState >>= fun y => chainD y (c' :: cs) ((stepInput s c, y) :: H) d) _
      = Ex (anyState >>= fun y => chainD y (c' :: cs) ((stepInput s c, y) :: H) d) _
    simp only [ex_bind, ih c']

/-! ## How much the chain may run into -/

/-- Per edge, a share of the capacities and twice a share of the states. -/
noncomputable def κ : ℚ := 1 / (P : ℚ) ^ 8 + 2 / stateCount

theorem κ_nonneg : 0 ≤ κ := by unfold κ; positivity

/-- After a first input, each input follows a uniform answer. -/
theorem ex_bad_after (rest : List Half) : ∀ (E : Edges) (x : PoseidonState),
    Ex anyState (fun y => bad y rest ((x, y) :: E))
      ≤ rest.length * (E.length + rest.length) * κ := by
  induction rest with
  | nil => intro E x; simp only [bad, ex_const, List.length_nil]; norm_num
  | cons c rest ih =>
    intro E x
    simp only [bad]
    have h1 : Ex anyState (fun y => ind (stepInput y c ∈ ((x, y) :: E).map Prod.fst))
        ≤ (E.length + 1) / (P : ℚ) ^ 8 := by
      have := ex_any_step_mem c (x :: E.map Prod.fst)
      simp only [List.length_cons, List.length_map] at this
      push_cast at this
      simpa only [List.map_cons] using this
    have h2 : Ex anyState (fun y => Ex anyState fun y' =>
        bad y' rest ((stepInput y c, y') :: (x, y) :: E))
        ≤ rest.length * (E.length + 1 + rest.length) * κ := by
      refine ex_le_const _ fun y => ?_
      have := ih ((x, y) :: E) (stepInput y c)
      simp only [List.length_cons] at this
      push_cast at this
      exact this
    simp only [List.length_cons] at h2 ⊢
    rw [ex_add, ex_add, ex_const]
    push_cast at h2 ⊢
    have hκ := κ_nonneg
    have hκ' : (E.length + 1) / (P : ℚ) ^ 8 + 2 * (E.length + 1) / stateCount
        = (E.length + 1) * κ := by unfold κ; ring
    have hr : (0 : ℚ) ≤ rest.length := Nat.cast_nonneg _
    have he : (0 : ℚ) ≤ E.length := Nat.cast_nonneg _
    nlinarith

theorem ex_ind_mem_le {Θ : Type} (T : Coins Θ) (g : Θ → PoseidonState) {ε : ℚ}
    (h : ∀ z, Ex T (fun θ => ind (z = g θ)) ≤ ε) (D : List PoseidonState) :
    Ex T (fun θ => ind (g θ ∈ D)) ≤ D.length * ε := by
  induction D with
  | nil => simp [ind, ex_const]
  | cons a D ih =>
    refine (ex_mono T fun θ => ind_mem_cons (g θ) a D).trans ?_
    rw [ex_add, List.length_cons]
    push_cast
    have := h a
    simp only [eq_comm (a := a)] at this
    linarith

/-- The chain from a first input that is hard to guess. -/
theorem ex_bad_first {Θ : Type} (T : Coins Θ) (s₀ : PoseidonState) (c : Θ → Half)
    (rest : Θ → List Half) {m : ℕ} (hm : ∀ θ, (rest θ).length = m) {ε : ℚ}
    (hsalt : ∀ z, Ex T (fun θ => ind (z = stepInput s₀ (c θ))) ≤ ε) (E : Edges) :
    Ex T (fun θ => bad s₀ (c θ :: rest θ) E)
      ≤ E.length * ε + 2 * E.length / stateCount + m * (E.length + m) * κ := by
  simp only [bad]
  have h1 := ex_ind_mem_le T (fun θ => stepInput s₀ (c θ)) hsalt (E.map Prod.fst)
  rw [List.length_map] at h1
  have h2 : Ex T (fun θ => Ex anyState fun y => bad y (rest θ) ((stepInput s₀ (c θ), y) :: E))
      ≤ m * (E.length + m) * κ :=
    ex_le_const _ fun θ => by
      have := ex_bad_after (rest θ) E (stepInput s₀ (c θ))
      rwa [hm θ] at this
  rw [ex_add, ex_add, ex_const]
  linarith

end LeanVM.Hiding
