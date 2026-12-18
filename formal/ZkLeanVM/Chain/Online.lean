module

public import ZkLeanVM.Chain.Drift

@[expose] public section

/-!
# The reference value of the one-call comparison

On an adaptive run of forward queries, every score has zero mean
difference at every position of the complete log. An inverse query
chooses its output, so the forward resampling test does not apply to it.
-/

namespace ZkLeanVM.Chain.Trace

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

variable {α : Type}

/-- Coins and repeated forward calls are unrestricted. -/
def Forward (game : Comp α) : Prop :=
  game.QueryCostAtMost (fun q => match q with
    | .permutation (.inverse _) => 1
    | _ => 0) 0

private theorem unchanged (f : Edges → ℚ)
    (step : ∀ E x, List.lookup x E = none →
      Ex (freshState (E.map Prod.snd)) (fun y => f ((x, y) :: E)) = f E)
    (game : Comp α) (hon : Forward game) (E : Edges) :
    Ex ((game.interp lazyPermutation).run E) (fun p => f p.2) = f E := by
  induction game generalizing E with
  | pure a => exact ex_pure' (a, E) (fun p => f p.2)
  | query q k ih =>
    show Ex (lazyPermutation q E >>= fun p => ((k p.1).interp lazyPermutation).run p.2) _ = _
    rw [ex_bind]
    have next (p : q.Answer × Edges) :
        Ex (((k p.1).interp lazyPermutation).run p.2) (fun a => f a.2) = f p.2 :=
      ih p.1 (by simpa only [Forward, Nat.zero_sub] using hon.2 p.1) p.2
    simp only [next]
    cases q with
    | coin n =>
      show Ex (coin n >>= fun i => pure (i, E)) _ = _
      simp only [ex_bind, ex_pure', ex_const]
    | permutation q =>
      cases q with
      | inverse _ => exact absurd hon.1 (show ¬ (1 : ℕ) ≤ 0 by decide)
      | forward x =>
        simp only [lazyPermutation]
        split
        · rw [ex_pure']
        · next hx =>
          rw [ex_map]
          exact step E x hx

private theorem before (Φ : Edges → ℚ) (i : ℕ) (E : Edges) (h : E.length ≤ i) :
    Φ (first E (i + 1)) = resample Φ E i := by
  simp [resample, first, Nat.not_lt.mpr h, Nat.sub_eq_zero_of_le h,
    Nat.sub_eq_zero_of_le (h.trans (Nat.le_succ i))]

private theorem earlier (Φ : Edges → ℚ) (i : ℕ) (E : Edges) (e : Edge) (h : i < E.length) :
    Φ (first (e :: E) (i + 1)) = Φ (first E (i + 1)) ∧
      resample Φ (e :: E) i = resample Φ E i := by
  have atIndex (j : ℕ) (hj : j ≤ E.length) : first (e :: E) j = first E j := by
    rw [first, first, List.length_cons, show E.length + 1 - j = E.length - j + 1 by omega,
      List.drop_succ_cons]
  refine ⟨congrArg Φ (atIndex _ h), ?_⟩
  simp only [resample, atIndex i h.le, dite_eq_left h, dite_eq_left (show i < (e :: E).length by
    simpa using Nat.lt_succ_of_lt h)]
  simp only [List.length_cons, show E.length + 1 - (i + 1) = E.length - (i + 1) + 1 by omega,
    List.getElem_cons_succ]

theorem difference_zero (game : Comp α) (hon : Forward game) (Φ : Edges → ℚ) (i : ℕ) :
    difference ((game.interp lazyPermutation).run []) Prod.snd Φ i = 0 := by
  let f (E : Edges) := Φ (first E (i + 1)) - resample Φ E i
  have step (E : Edges) (x : PoseidonState) (hx : List.lookup x E = none) :
      Ex (freshState (E.map Prod.snd)) (fun y => f ((x, y) :: E)) = f E := by
    rcases lt_trichotomy i E.length with h | h | h
    · have eq (y : PoseidonState) : f ((x, y) :: E) = f E := by
        obtain ⟨a, b⟩ := earlier Φ i E (x, y) h
        exact congrArg₂ (· - ·) a b
      simp only [eq, ex_const]
    · have z : f E = 0 := sub_eq_zero.mpr (before Φ i E h.ge)
      rw [z]
      subst i
      have eq (y : PoseidonState) :
          resample Φ ((x, y) :: E) E.length =
            Ex (freshState (E.map Prod.snd)) (fun b => Φ ((x, b) :: E)) := by
        simp [resample, first, hx]
      simp only [f, eq, first, List.length_cons, Nat.sub_self, List.drop_zero]
      simp only [sub_eq_add_neg, ex_add_const, add_neg_cancel]
    · have zero (H : Edges) (hh : H.length ≤ i) : f H = 0 := sub_eq_zero.mpr (before Φ i H hh)
      simp only [zero E h.le, zero ((x, _) :: E) (by simpa using h), ex_const]
  have mean := unchanged f step game hon []
  have nil : f [] = 0 := sub_eq_zero.mpr (before Φ i [] (Nat.zero_le _))
  rw [nil] at mean
  unfold difference
  rw [sub_eq_zero]
  have sum := ex_add ((game.interp lazyPermutation).run [])
    (fun p => f p.2) (fun p => resample Φ p.2 i)
  rw [mean, zero_add] at sum
  simpa only [f, sub_add_cancel] using sum

theorem average_zero (game : Comp α) (hon : Forward game) (Φ : Edges → ℚ) (q : ℕ) :
    average ((game.interp lazyPermutation).run []) Prod.snd Φ q = 0 := by
  simp [average, difference_zero game hon]

/-- The terminal prover may depend on the entire random log, provided
that the comparison still uses the log as generated. -/
theorem joint_zero {β : Type} (game : Comp α) (hon : Forward game)
    (finish : α × Edges → Coins β) (Φ : Edges → ℚ) (q : ℕ) :
    average (Protocol.joint game finish) Prod.fst Φ q = 0 := by
  rw [← average_zero game hon Φ q]
  simp only [average, difference, Protocol.joint, ex_bind, ex_pure', ex_const]

end ZkLeanVM.Chain.Trace
