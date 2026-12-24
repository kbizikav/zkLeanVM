module

public import LeanVM.Hiding.Chain

@[expose] public section

/-!
# Programming the Fiat–Shamir sponge

The verifier's transcript is a duplex sponge: each prover message of eight elements overwrites
the rate and the state is permuted (`observe`); a challenge is the rate of the state just
permuted (`sampleRate`). A prover is a strategy, `msg`, that draws its next message from the
events so far; it flips coins and calls no permutation.

The run on the random permutation returns as one where the simulator draws every permuted state
uniformly and programs the permutation with it (`ex_programmed`), but for the probability that a
sponge input is already in the table (`badS`). The programmed run is the interactive protocol
with uniform challenges, followed by edges drawn from its events alone (`ex_progRun_split`).
So a simulator of the interactive protocol gives a simulator of the non-interactive proof that
programs the permutation (`fiat_shamir_zk`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs

variable {α β : Type}

/-- An event of the transcript: a message absorbed, or a challenge read. -/
inductive Event where
  | absorbed (c : Half)
  | read (r : Half)

/-- A computation of coins as a computation of the model. -/
def liftC : Coins α → Comp α
  | .pure a => .pure a
  | .query n k => .query (.coin n) fun i => liftC (k i)

theorem ex_run_liftC_bind (c : Coins β) (k : β → Comp α) (E : Edges) (g : α × Edges → ℚ) :
    Ex (((liftC c >>= k).interp lazyPermutation).run E) g
      = Ex c fun b => Ex (((k b).interp lazyPermutation).run E) g := by
  induction c with
  | pure b =>
    show Ex (((k b).interp lazyPermutation).run E) g = Ex (Free.pure b : Coins β) _
    exact (ex_pure' b (fun b => Ex (((k b).interp lazyPermutation).run E) g)).symm
  | query n k' ih =>
    show Ex (((Free.query (.coin n) fun i => liftC (k' i) >>= k : Comp α).interp
      lazyPermutation).run E) g = Ex (coin n >>= k') _
    rw [ex_run_query, ex_lazy_coin, ex_bind]
    exact congrArg (Ex (coin n)) (funext fun i => ih i)

/-- The events of one step: the message, then the challenge when the step reads one. -/
def newEv (b : Bool) (c r : Half) : List Event :=
  if b then [.absorbed c, .read r] else [.absorbed c]

/-- The rate of a state. -/
def rateS (y : PoseidonState) : Half := (splitEquiv y).2

section
variable (msg : List Event → Coins Half)

/-- The prover and the verifier's sponge on the permutation. The shape says, step by step,
whether a challenge is read after the message. -/
def realRun : PoseidonState → List Bool → List Event → Comp (List Event)
  | _, [], h => pure h
  | s, b :: sh, h => liftC (msg h) >>= fun c =>
      .query (.permutation (.forward (stepInput s c))) fun y =>
        realRun y sh (h ++ newEv b c (rateS y))

/-- The same, every permuted state drawn uniformly and programmed into the table. -/
noncomputable def progRun : PoseidonState → List Bool → List Event → Edges →
    Coins (List Event × Edges)
  | _, [], h, E => pure (h, E)
  | s, b :: sh, h, E => msg h >>= fun c => anyState >>= fun y =>
      progRun y sh (h ++ newEv b c (rateS y)) ((stepInput s c, y) :: E)

/-- What programming may run into: an input already in the table, or the states left to draw
from fewer than all. -/
noncomputable def badS : PoseidonState → List Bool → List Event → Edges → ℚ
  | _, [], _, _ => 0
  | s, b :: sh, h, E => Ex (msg h) fun c =>
      ind (stepInput s c ∈ E.map Prod.fst) + 2 * E.length / stateCount
        + Ex anyState fun y => badS y sh (h ++ newEv b c (rateS y)) ((stepInput s c, y) :: E)

theorem badS_nonneg : ∀ (sh : List Bool) (s : PoseidonState) (h : List Event) (E : Edges),
    0 ≤ badS msg s sh h E
  | [], _, _, _ => le_rfl
  | b :: sh, s, h, E => ex_nonneg _ fun c => by
      have := ind_nonneg (stepInput s c ∈ E.map Prod.fst)
      have := ex_nonneg anyState fun y => badS_nonneg sh y (h ++ newEv b c (rateS y))
        ((stepInput s c, y) :: E)
      have : (0 : ℚ) ≤ 2 * E.length / stateCount := by positivity
      linarith

/-- **The sponge may be programmed.** -/
theorem ex_programmed {G : List Event → Edges → ℚ} (hG : ∀ τ E', 0 ≤ G τ E' ∧ G τ E' ≤ 1) :
    ∀ (sh : List Bool) (s : PoseidonState) (h : List Event) (E : Edges),
    |Ex (((realRun msg s sh h).interp lazyPermutation).run E) (fun p => G p.1 p.2)
      - Ex (progRun msg s sh h E) (fun p => G p.1 p.2)| ≤ badS msg s sh h E
  | [], s, h, E => by
    show |Ex (pure (h, E) : Coins _) _ - Ex (pure (h, E) : Coins _) _| ≤ _
    rw [sub_self, abs_zero]
    exact badS_nonneg msg [] s h E
  | b :: sh, s, h, E => by
    show |Ex (((liftC (msg h) >>= _).interp lazyPermutation).run E) _
      - Ex (msg h >>= _) _| ≤ Ex (msg h) _
    rw [ex_run_liftC_bind, ex_bind]
    refine abs_ex_sub_le _ fun c => ?_
    set x := stepInput s c
    have hreal := ex_unit (((Free.query (.permutation (.forward x)) fun y =>
      realRun msg y sh (h ++ newEv b c (rateS y)) : Comp _).interp lazyPermutation).run E)
      fun p => hG p.1 p.2
    have hideal := ex_unit (anyState >>= fun y =>
      progRun msg y sh (h ++ newEv b c (rateS y)) ((x, y) :: E)) fun p => hG p.1 p.2
    rw [ex_bind] at hideal
    have hrest := ex_nonneg anyState fun y =>
      badS_nonneg msg sh y (h ++ newEv b c (rateS y)) ((x, y) :: E)
    by_cases htriv : x ∈ E.map Prod.fst ∨ stateCount ≤ E.length
    · have hone : 1 ≤ ind (x ∈ E.map Prod.fst) + 2 * E.length / stateCount := by
        rcases htriv with hx | hl
        · rw [ind_of hx]
          have : (0 : ℚ) ≤ 2 * E.length / stateCount := by positivity
          linarith
        · have : (1 : ℚ) ≤ 2 * E.length / stateCount := by
            rw [le_div_iff₀ stateCount_pos']
            have : (stateCount : ℚ) ≤ E.length := by exact_mod_cast hl
            linarith
          have h0 := ind_nonneg (x ∈ E.map Prod.fst)
          linarith
      rw [ex_bind, abs_le]
      constructor <;> linarith [hreal.1, hreal.2]
    rw [not_or, not_le] at htriv
    obtain ⟨hx, hlen⟩ := htriv
    have hl : List.lookup x E = none := lookup_eq_none.mpr hx
    rw [ex_run_query, lazy_forward_none hl, ex_map, ex_bind, ind_of_not hx, zero_add]
    have hstep := fresh_step (used₁ := E.map Prod.snd) (used₂ := []) (N := 0)
      (X := E.map Prod.snd)
      (g₁ := fun y => Ex (((realRun msg y sh (h ++ newEv b c (rateS y))).interp
        lazyPermutation).run ((x, y) :: E)) (fun p => G p.1 p.2))
      (g₂ := fun y => Ex (progRun msg y sh (h ++ newEv b c (rateS y)) ((x, y) :: E))
        (fun p => G p.1 p.2))
      (b := fun y => badS msg y sh (h ++ newEv b c (rateS y)) ((x, y) :: E))
      (by simp) (fun s hs => Or.inr hs) (by simp)
      (by rw [List.length_map]; omega)
      (fun y => ex_unit _ fun p => hG p.1 p.2) (fun y => ex_unit _ fun p => hG p.1 p.2)
      (fun y => badS_nonneg _ _ _ _ _)
      (fun y _ => ex_programmed hG sh y (h ++ newEv b c (rateS y)) ((x, y) :: E))
    rw [show (freshState [] : Coins PoseidonState) = anyState from rfl] at hstep
    simp only [List.length_map, Nat.cast_zero, sub_zero] at hstep
    refine hstep.trans ?_
    have : (E.length : ℚ) / stateCount ≤ 2 * E.length / stateCount :=
      div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg _ : (0 : ℚ) ≤ E.length)])
        stateCount_pos'.le
    linarith

/-! ## How much programming may run into -/

/-- An input after a uniform state: its capacity is uniform, whatever the message, which sees
only the rate. -/
theorem ex_after_mem (M : Half → Coins Half) (D : List PoseidonState) :
    Ex anyState (fun y => Ex (M (rateS y)) fun c => ind (stepInput y c ∈ D))
      ≤ D.length / (P : ℚ) ^ 8 := by
  rw [ex_anyState_split, ex_comm]
  refine ex_le_const _ fun v => ?_
  simp only [rateS, Equiv.apply_symm_apply]
  rw [ex_comm]
  refine ex_le_const _ fun c => ?_
  have h := ex_any_step_mem c D
  simp only [stepInput, Equiv.apply_symm_apply] at h ⊢
  exact h

theorem ex_badS_after : ∀ (sh : List Bool) (hf : Half → List Event) (E : Edges)
    (x : PoseidonState),
    Ex anyState (fun y => badS msg y sh (hf (rateS y)) ((x, y) :: E))
      ≤ sh.length * (E.length + sh.length) * κ
  | [], hf, E, x => by simp only [badS, ex_const, List.length_nil]; norm_num
  | b :: sh, hf, E, x => by
    simp only [badS]
    have h1 := ex_after_mem (fun r => msg (hf r)) (((x, (0 : PoseidonState)) :: E).map Prod.fst)
    simp only [List.map_cons, List.length_cons, List.length_map] at h1
    push_cast at h1
    have h2 : ∀ y, Ex (msg (hf (rateS y))) (fun c => Ex anyState fun y' =>
        badS msg y' sh (hf (rateS y) ++ newEv b c (rateS y')) ((stepInput y c, y') :: (x, y) :: E))
        ≤ sh.length * (E.length + 1 + sh.length) * κ := fun y => ex_le_const _ fun c => by
      have := ex_badS_after sh (fun r => hf (rateS y) ++ newEv b c r) ((x, y) :: E) (stepInput y c)
      simp only [List.length_cons] at this
      push_cast at this
      exact this
    have hsplit : ∀ y, Ex (msg (hf (rateS y))) (fun c =>
        ind (stepInput y c ∈ ((x, y) :: E).map Prod.fst)
        + 2 * ((x, y) :: E).length / stateCount
        + Ex anyState fun y' => badS msg y' sh (hf (rateS y) ++ newEv b c (rateS y'))
          ((stepInput y c, y') :: (x, y) :: E))
        = Ex (msg (hf (rateS y))) (fun c => ind (stepInput y c ∈ x :: E.map Prod.fst))
          + 2 * (E.length + 1) / stateCount
          + Ex (msg (hf (rateS y))) (fun c => Ex anyState fun y' =>
            badS msg y' sh (hf (rateS y) ++ newEv b c (rateS y'))
              ((stepInput y c, y') :: (x, y) :: E)) := fun y => by
      rw [ex_add, ex_add, ex_const]
      simp only [List.map_cons, List.length_cons]
      push_cast
      ring
    simp only [hsplit]
    rw [ex_add, ex_add, ex_const]
    have h2' := ex_le_const anyState h2
    simp only [List.length_cons]
    push_cast
    have hκ := κ_nonneg
    have hκ' : (E.length + 1) / (P : ℚ) ^ 8 + 2 * (E.length + 1) / stateCount
        = (E.length + 1) * κ := by unfold κ; ring
    have hr : (0 : ℚ) ≤ sh.length := Nat.cast_nonneg _
    have he : (0 : ℚ) ≤ E.length := Nat.cast_nonneg _
    nlinarith

/-- **What programming may run into**: the first input in the table, or a share of the states
per edge. -/
theorem badS_le (b : Bool) (sh : List Bool) (s : PoseidonState) (h : List Event) (E : Edges) :
    badS msg s (b :: sh) h E
      ≤ Ex (msg h) (fun c => ind (stepInput s c ∈ E.map Prod.fst)) + 2 * E.length / stateCount
        + sh.length * (E.length + sh.length) * κ := by
  simp only [badS]
  rw [ex_add, ex_add, ex_const]
  have := ex_le_const (msg h) fun c => ex_badS_after msg sh (fun r => h ++ newEv b c r) E
    (stepInput s c)
  linarith

/-! ## The programmed run, split -/

/-- The interactive protocol: each challenge is the rate of a uniform state. It returns the
events after `h`. -/
noncomputable def idealRun : List Bool → List Event → Coins (List Event)
  | [], _ => pure []
  | b :: sh, h => msg h >>= fun c => anyState >>= fun v =>
      (fun τ => newEv b c (rateS v) ++ τ) <$> idealRun sh (h ++ newEv b c (rateS v))

end

/-- The edges the simulator programs for the events `τ` from `s`: each permuted state uniform but
for its rate, when it is the challenge read. -/
noncomputable def edgesOf : PoseidonState → List Bool → List Event → Edges → Coins Edges
  | s, true :: sh, .absorbed c :: .read r :: τ, H => anyState >>= fun u =>
      edgesOf (stepInput u r) sh τ ((stepInput s c, stepInput u r) :: H)
  | s, false :: sh, .absorbed c :: τ, H => anyState >>= fun y =>
      edgesOf y sh τ ((stepInput s c, y) :: H)
  | _, _, _, H => pure H

theorem edgesOf_nil (s : PoseidonState) (τ : List Event) (H : Edges) :
    edgesOf s [] τ H = pure H := by
  rw [edgesOf.eq_3] <;> simp

theorem stepInput_rate (u : PoseidonState) (r : Half) :
    stepInput u r = splitEquiv.symm ((splitEquiv u).1, r) := rfl

theorem edgesOf_true (s : PoseidonState) (sh : List Bool) (c r : Half) (τ : List Event)
    (H : Edges) : edgesOf s (true :: sh) (.absorbed c :: .read r :: τ) H = anyState >>= fun u =>
      edgesOf (stepInput u r) sh τ ((stepInput s c, stepInput u r) :: H) := by
  rw [edgesOf.eq_1]

theorem edgesOf_false (s : PoseidonState) (sh : List Bool) (c : Half) (τ : List Event)
    (H : Edges) : edgesOf s (false :: sh) (.absorbed c :: τ) H = anyState >>= fun y =>
      edgesOf y sh τ ((stepInput s c, y) :: H) := by
  rw [edgesOf.eq_2]

/-- A uniform state is a uniform rate with a uniform capacity. -/
theorem ex_any_rate (F : PoseidonState → Half → ℚ) :
    Ex anyState (fun y => F y (rateS y))
      = Ex anyState fun v => Ex anyState fun u => F (stepInput u (rateS v)) (rateS v) := by
  rw [ex_anyState_split, ex_comm]
  refine congrArg (Ex anyState) (funext fun v => congrArg (Ex anyState) (funext fun u => ?_))
  simp only [rateS, stepInput, Equiv.apply_symm_apply]

/-- **The programmed run is the interactive protocol, then edges from its events.** -/
theorem ex_progRun_split (msg : List Event → Coins Half) (G : List Event → Edges → ℚ)
    (sh : List Bool) : ∀ (s : PoseidonState) (h : List Event) (H : Edges),
    Ex (progRun msg s sh h H) (fun p => G p.1 p.2)
      = Ex (idealRun msg sh h) fun τ => Ex (edgesOf s sh τ H) fun H' => G (h ++ τ) H' := by
  induction sh with
  | nil =>
    intro s h H
    rw [progRun.eq_1, idealRun.eq_1, ex_pure', ex_pure', edgesOf_nil, ex_pure', List.append_nil]
  | cons b sh ih =>
    intro s h H
    rw [progRun.eq_2, idealRun.eq_2, ex_bind, ex_bind]
    refine congrArg (Ex (msg h)) (funext fun c => ?_)
    rw [ex_bind, ex_bind]
    simp only [ih, ex_map]
    cases b with
    | true =>
      refine (ex_any_rate (fun y r => Ex (idealRun msg sh (h ++ newEv true c r)) fun τ =>
        Ex (edgesOf y sh τ ((stepInput s c, y) :: H)) fun H' =>
          G (h ++ newEv true c r ++ τ) H')).trans ?_
      refine congrArg (Ex anyState) (funext fun v => ?_)
      simp only [newEv, ↓reduceIte, Function.comp_def]
      rw [ex_comm]
      refine congrArg (Ex (idealRun msg sh (h ++ [Event.absorbed c, Event.read (rateS v)])))
        (funext fun τ => ?_)
      rw [List.cons_append, List.cons_append, List.nil_append, edgesOf_true, ex_bind]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    | false =>
      simp only [newEv, Bool.false_eq_true, ↓reduceIte, Function.comp_def]
      rw [ex_const, ex_comm]
      refine congrArg (Ex (idealRun msg sh (h ++ [Event.absorbed c]))) (funext fun τ => ?_)
      rw [List.cons_append, List.nil_append, edgesOf_false, ex_bind]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **Fiat–Shamir keeps zero knowledge.** A prover `msg` whose interactive protocol, with uniform
challenges, a simulator `sim` approaches within `δ`, gives a proof on the permutation that the
simulator approaches within `δ` and `badS`: it draws the events from `sim`, then programs the
permutation with `edgesOf`. `G` is anything computed from the events and the table, such as a
distinguisher's further calls of the permutation. -/
theorem fiat_shamir_zk (msg : List Event → Coins Half) (sim : Coins (List Event)) {δ : ℚ}
    (sh : List Bool) (s₀ : PoseidonState)
    (hsim : ∀ g : List Event → ℚ, (∀ τ, 0 ≤ g τ ∧ g τ ≤ 1) →
      |Ex (idealRun msg sh []) g - Ex sim g| ≤ δ)
    {G : List Event → Edges → ℚ} (hG : ∀ τ E', 0 ≤ G τ E' ∧ G τ E' ≤ 1) (E : Edges) :
    |Ex (((realRun msg s₀ sh []).interp lazyPermutation).run E) (fun p => G p.1 p.2)
      - Ex sim (fun τ => Ex (edgesOf s₀ sh τ E) fun H => G τ H)|
      ≤ badS msg s₀ sh [] E + δ := by
  have h1 := ex_programmed msg hG sh s₀ [] E
  rw [ex_progRun_split msg G sh s₀ [] E] at h1
  simp only [List.nil_append] at h1
  have h2 := hsim (fun τ => Ex (edgesOf s₀ sh τ E) fun H => G τ H)
    (fun τ => ex_unit _ fun H => hG τ H)
  calc _ ≤ _ := abs_sub_le _ (Ex (idealRun msg sh []) fun τ =>
        Ex (edgesOf s₀ sh τ E) fun H => G τ H) _
    _ ≤ _ := add_le_add h1 h2

end LeanVM.Hiding
