module

public import LeanVM.Hiding.Commit
public import LeanVM.Hiding.Sponge

@[expose] public section

/-!
# Salted digests, some of them opened

A Merkle tree's opened leaves give their salts away; the others stay hidden. A game given every
digest, and the salts of the opened inputs, returns as one given the opened inputs' digests and
uniform rates for the others (`ex_shown`). The inputs are taken one at a time, first to last: an
opened input is absorbed alike on both sides, a hidden one is replaced as in `ex_many`.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs

variable {α Θ : Type}

/-! ## The table stays injective -/

theorem mem_drawSet {used : List PoseidonState} (h : used.length < stateCount) {y : PoseidonState}
    (hy : y ∈ drawSet used) : y ∉ used := by
  unfold drawSet at hy
  have hne : allStates.filter (· ∉ used) ≠ [] := by
    intro he
    have := card_outside used
    rw [outside, he] at this
    simp only [List.toFinset_nil, Finset.card_empty, nonpos_iff_eq_zero] at this
    omega
  rw [ite_eq_right hne, List.mem_filter] at hy
  exact of_decide_eq_true hy.2

theorem stepTo_inj {q : Query} {E E' : Edges} {r : q.Answer} (h : StepTo q E r E') (hi : Inj E)
    (hE : E.length < stateCount) : Inj E' := by
  have h1 : (E.map Prod.fst).length < stateCount := by rw [List.length_map]; exact hE
  have h2 : (E.map Prod.snd).length < stateCount := by rw [List.length_map]; exact hE
  cases q with
  | coin n => rw [stepTo_coin h]; exact hi
  | permutation pq =>
    cases pq with
    | forward x =>
      rcases stepTo_forward h with ⟨-, rfl⟩ | ⟨hl, hy, rfl⟩
      · exact hi
      · exact inj_cons hi (lookup_eq_none.mp hl) (mem_drawSet h2 hy)
    | inverse y =>
      rcases stepTo_inverse h with ⟨-, rfl⟩ | ⟨hl, hx, rfl⟩
      · exact hi
      · refine inj_cons hi (mem_drawSet h1 hx) ?_
        rw [← fst_swap]
        exact lookup_eq_none.mp hl

/-- A run from an injective table, short of every state, leaves it injective. -/
theorem runs_inj (x : Comp α) : ∀ {n : ℕ} {E₀ : Edges} {a : α} {E₁ : Edges},
    x.QueryCostAtMost permutationCallCost n → Runs x E₀ a E₁ → Inj E₀ →
    E₀.length + n < stateCount → Inj E₁ := by
  induction x with
  | pure a₀ =>
    intro n E₀ a E₁ _ h hi _
    rw [((runs_pure _ _ _ _).mp h).2]
    exact hi
  | query q k ih =>
    intro n E₀ a E₁ hc h hi hE
    obtain ⟨hcq, hck⟩ := hc
    obtain ⟨r, E', hs, hk⟩ := (runs_query _ _ _ _ _).mp h
    have hl := (stepTo_facts hs).2.2
    exact ih r (hck r) hk (stepTo_inj hs hi (by omega)) (by omega)

/-! ## Means of differences -/

theorem abs_ex_sub_le_of (c : Coins Θ) {f g : Θ → ℚ} {b : ℚ} (h : ∀ a, |f a - g a| ≤ b) :
    |Ex c f - Ex c g| ≤ b :=
  (abs_ex_sub_le c (b := fun _ => b) h).trans (by rw [ex_const])

theorem abs_ex_sub_le_may (c : Coins Θ) {f g : Θ → ℚ} {b : ℚ} (h : ∀ a, May c a → |f a - g a| ≤ b) :
    |Ex c f - Ex c g| ≤ b := by
  rw [← ex_sub, abs_le]
  constructor
  · have := ex_mono_may c (f := fun _ => -b) (g := fun a => f a - g a)
      fun a ha => (abs_le.mp (h a ha)).1
    rwa [ex_const] at this
  · have := ex_mono_may c (f := fun a => f a - g a) (g := fun _ => b)
      fun a ha => (abs_le.mp (h a ha)).2
    rwa [ex_const] at this

/-! ## Opened and hidden inputs -/

/-- The sponges of the inputs from `s₀` with the salts `θs`, then `K` on their digests, each
with its salt when it is opened (`true`). -/
def shownThen (s₀ : PoseidonState) (K : List (Half × Option Θ) → Comp α) :
    List (Salted Θ × Bool) → List Θ → Comp α
  | (l, b) :: ls, θ :: θs => absorb s₀ (l.c θ :: l.rest θ) >>= fun y =>
      shownThen s₀ (fun ds => K (((splitEquiv y).2, if b then some θ else none) :: ds)) ls θs
  | _, _ => K []

/-- The same, with the digest of each hidden input the rate of a uniform state. -/
noncomputable def hiddenThen (s₀ : PoseidonState) (K : List (Half × Option Θ) → Comp α) :
    List (Salted Θ × Bool) → List Θ → Comp α
  | (l, true) :: ls, θ :: θs => absorb s₀ (l.c θ :: l.rest θ) >>= fun y =>
      hiddenThen s₀ (fun ds => K (((splitEquiv y).2, some θ) :: ds)) ls θs
  | (_, false) :: ls, _ :: θs => liftC anyState >>= fun v =>
      hiddenThen s₀ (fun ds => K (((splitEquiv v).2, none) :: ds)) ls θs
  | _, _ => K []

theorem qc_shownThen (s₀ : PoseidonState) {m Q : ℕ} : ∀ (ls : List (Salted Θ × Bool))
    (θs : List Θ) (K : List (Half × Option Θ) → Comp α), (∀ l ∈ ls, ∀ θ, (l.1.rest θ).length = m) →
    (∀ ds, (K ds).QueryCostAtMost permutationCallCost Q) →
    (shownThen s₀ K ls θs).QueryCostAtMost permutationCallCost (ls.length * (m + 1) + Q)
  | [], _, K, _, hK => by simpa [shownThen] using hK []
  | _ :: _, [], K, _, hK => by
      simp only [shownThen]
      exact qc_mono (by omega) (hK [])
  | (l, b) :: ls, θ :: θs, K, hm, hK => by
      simp only [shownThen]
      have h1 := qc_absorb s₀ (l.c θ :: l.rest θ)
      rw [List.length_cons, hm _ (List.mem_cons_self ..) θ] at h1
      have h2 := fun y : PoseidonState => qc_shownThen s₀ ls θs
        (fun ds => K (((splitEquiv y).2, if b then some θ else none) :: ds))
        (fun l' hl' => hm l' (List.mem_cons_of_mem _ hl')) (fun ds => hK _)
      refine qc_mono ?_ (qc_bind _ _ h1 h2)
      rw [List.length_cons]
      ring_nf
      omega

/-- The bound of one hidden input from a table of at most `N` edges (`ex_salted`). -/
noncomputable def shownBound (ε : ℚ) (m Q N : ℕ) : ℚ :=
  2 * (N * ε + 2 * N / stateCount + m * (N + m) * κ)
    + Q * (ε + (m + 1) / (P : ℚ) ^ 8 + m / stateCount)
    + Q * ((m + 1) / ((stateCount : ℚ) - N))

theorem saltedBound_le {E : Edges} (hi : Inj E) {ε : ℚ} (hε : 0 ≤ ε) (m : ℕ) {Q Q' N : ℕ}
    (hQ : Q ≤ Q') (hE : E.length ≤ N) (hN : N < stateCount) :
    saltedBound E ε m Q N ≤ shownBound ε m Q' N := by
  refine (saltedBound_mono E hε m hQ hN).trans ?_
  unfold saltedBound shownBound
  rw [ind_of_not (not_not.mpr hi), zero_add]
  have hE' : (E.length : ℚ) ≤ N := by exact_mod_cast hE
  have := κ_nonneg
  have h1 : 2 * (E.length : ℚ) / stateCount ≤ 2 * N / stateCount :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have h2 : (m : ℚ) * (E.length + m) * κ ≤ m * (N + m) * κ := by
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg _
    have : (m : ℚ) * (E.length + m) ≤ m * (N + m) := by nlinarith
    exact mul_le_mul_of_nonneg_right this κ_nonneg
  nlinarith

theorem shownBound_nonneg {ε : ℚ} (hε : 0 ≤ ε) (m Q : ℕ) {N : ℕ} (hN : N < stateCount) :
    0 ≤ shownBound ε m Q N := by
  have hpos : (0 : ℚ) < (stateCount : ℚ) - N := by
    have : (N : ℚ) < stateCount := by exact_mod_cast hN
    linarith
  have := κ_nonneg
  unfold shownBound
  have : (0 : ℚ) ≤ (m + 1) / ((stateCount : ℚ) - N) := div_nonneg (by positivity) hpos.le
  positivity

/-- **A game given the digests of salted inputs, and the salts of those opened, returns as one
given the opened digests and uniform rates for the rest.** Every input is absorbed from `s₀`, its
salt's first chunk being any given state with probability at most `ε`, then `m` chunks more. `K`
makes at most `Q` calls, from an injective table `E`. -/
theorem ex_shown (s₀ : PoseidonState) {m Q N : ℕ} {ε : ℚ} (hε : 0 ≤ ε)
    {f : α → ℚ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    ∀ (ls : List (Salted Θ × Bool)) (K : List (Half × Option Θ) → Comp α) (E : Edges),
    (∀ l ∈ ls, ∀ θ, (l.1.rest θ).length = m) →
    (∀ l ∈ ls, ∀ z, Ex l.1.T (fun θ => ind (z = stepInput s₀ (l.1.c θ))) ≤ ε) →
    (∀ ds, (K ds).QueryCostAtMost permutationCallCost Q) → Inj E →
    E.length + ls.length * (m + 1) + Q ≤ N → N + (m + 1) < stateCount →
    |Ex (saltsC (ls.map Prod.fst)) (fun θs =>
        Ex (((shownThen s₀ K ls θs).interp lazyPermutation).run E) (fun p => f p.1))
      - Ex (saltsC (ls.map Prod.fst)) (fun θs =>
        Ex (((hiddenThen s₀ K ls θs).interp lazyPermutation).run E) (fun p => f p.1))|
      ≤ ls.length * shownBound ε m (ls.length * (m + 1) + Q) N
  | [], K, E, _, _, _, _, _, _ => by
    simp only [List.map_nil, saltsC, ex_pure', shownThen, hiddenThen, sub_self, abs_zero,
      List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | (l, b) :: ls, K, E, hm, hsalt, hK, hi, hE, hN => by
    have hNs : N < stateCount := by omega
    have hm' : ∀ l' ∈ ls, ∀ θ, (l'.1.rest θ).length = m :=
      fun l' hl' => hm l' (List.mem_cons_of_mem _ hl')
    have hsalt' := fun l' hl' => hsalt l' (List.mem_cons_of_mem _ hl')
    have hml := hm _ (List.mem_cons_self ..)
    have hE' : E.length + ls.length * (m + 1) + (m + 1) + Q ≤ N := by
      rw [List.length_cons] at hE; ring_nf at hE ⊢; omega
    have hmono := shownBound_nonneg hε m (ls.length * (m + 1) + Q) hNs
    have hmono' : shownBound ε m (ls.length * (m + 1) + Q) N
        ≤ shownBound ε m ((ls.length + 1) * (m + 1) + Q) N := by
      unfold shownBound
      have hpos : (0 : ℚ) < (stateCount : ℚ) - N := by
        have : (N : ℚ) < stateCount := by exact_mod_cast hNs
        linarith
      have h1 : 0 ≤ ε + (m + 1) / (P : ℚ) ^ 8 + m / stateCount := by positivity
      have h2 : (0 : ℚ) ≤ (m + 1) / ((stateCount : ℚ) - N) := div_nonneg (by positivity) hpos.le
      have h3 : ((ls.length * (m + 1) + Q : ℕ) : ℚ) ≤ (((ls.length + 1) * (m + 1) + Q : ℕ) : ℚ) := by
        exact_mod_cast (by ring_nf; omega)
      nlinarith
    have hinner : ∀ (d : Half) (o : Option Θ) (E' : Edges), Inj E' →
        E'.length + ls.length * (m + 1) + Q ≤ N →
        |Ex (saltsC (ls.map Prod.fst)) (fun θs =>
            Ex (((shownThen s₀ (fun ds => K ((d, o) :: ds)) ls θs).interp lazyPermutation).run E')
              (fun p => f p.1))
          - Ex (saltsC (ls.map Prod.fst)) (fun θs =>
            Ex (((hiddenThen s₀ (fun ds => K ((d, o) :: ds)) ls θs).interp lazyPermutation).run E')
              (fun p => f p.1))|
          ≤ ls.length * shownBound ε m (ls.length * (m + 1) + Q) N :=
      fun d o E' hi' hE'' => ex_shown s₀ hε hf ls _ E' hm' hsalt' (fun ds => hK _) hi' hE'' hN
    have hlen : ((ls.length + 1 : ℕ) : ℚ) = ls.length + 1 := by push_cast; ring
    simp only [List.map_cons, saltsC, ex_bind, ex_pure', List.length_cons]
    cases b with
    | true =>
      simp only [shownThen, hiddenThen, ↓reduceIte, run_bind_eq, ex_bind]
      refine abs_ex_sub_le_of _ fun θ => ?_
      rw [ex_comm (saltsC _), ex_comm (saltsC _)]
      refine abs_ex_sub_le_may _ fun p hp => ?_
      have hq := qc_absorb s₀ (l.c θ :: l.rest θ)
      rw [List.length_cons, hml θ] at hq
      have hl := runs_length _ hq hp
      have hi' := runs_inj _ hq hp hi (by omega)
      refine (hinner _ _ p.2 hi' (by omega)).trans ?_
      rw [hlen]
      nlinarith
    | false =>
      simp only [shownThen, hiddenThen, Bool.false_eq_true, ↓reduceIte]
      simp only [ex_run_liftC_bind]
      set K'' : List Θ → Half → Comp α := fun θs d =>
        shownThen s₀ (fun ds => K ((d, none) :: ds)) ls θs
      have hK'' : ∀ θs d, (K'' θs d).QueryCostAtMost permutationCallCost (ls.length * (m + 1) + Q) :=
        fun θs d => qc_shownThen s₀ ls θs _ hm' (fun ds => hK _)
      set mid := Ex (saltsC (ls.map Prod.fst)) fun θs => Ex anyState fun v =>
        Ex (((K'' θs (splitEquiv v).2).interp lazyPermutation).run E) (fun p => f p.1) with hmid
      have hstep : |Ex l.T (fun θ => Ex (saltsC (ls.map Prod.fst)) fun θs =>
          Ex (((absorb s₀ (l.c θ :: l.rest θ) >>= fun y => K'' θs (splitEquiv y).2).interp
            lazyPermutation).run E) (fun p => f p.1)) - mid|
          ≤ shownBound ε m (ls.length * (m + 1) + Q) N := by
        rw [ex_comm, hmid]
        refine abs_ex_sub_le_of _ fun θs => ?_
        have h := ex_salted l.T s₀ l.c l.rest hml (hsalt _ (List.mem_cons_self ..)) (K'' θs) hf
          (hK'' θs) E (by omega) hN
        refine h.trans ?_
        exact saltedBound_le hi hε m le_rfl (by omega) hNs
      have hrest : |mid - Ex l.T (fun _ => Ex (saltsC (ls.map Prod.fst)) fun θs =>
          Ex anyState fun v => Ex (((hiddenThen s₀ (fun ds => K (((splitEquiv v).2, none) :: ds))
            ls θs).interp lazyPermutation).run E) (fun p => f p.1))|
          ≤ ls.length * shownBound ε m (ls.length * (m + 1) + Q) N := by
        rw [ex_const, hmid, ex_comm, ex_comm (saltsC _) anyState]
        refine abs_ex_sub_le_of _ fun v => ?_
        exact hinner _ _ E hi (by omega)
      calc _ ≤ _ := abs_sub_le _ mid _
        _ ≤ _ := add_le_add hstep hrest
        _ ≤ _ := by rw [hlen]; nlinarith

end LeanVM.Hiding
