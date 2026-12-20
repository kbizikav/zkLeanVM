module

public import LeanVM.Fs.Coins

@[expose] public section

/-!
# The random-oracle model of the terminal proof

The terminal proof's transcript and trees are over a hash of bytes (Keccak-256). Its soundness is
stated with the hash a random oracle: a computation (`HComp`) asks coins and the hash of byte
strings, and is run (`hrun`) against the lazily sampled oracle (`lazyOracle`), a fresh string
being answered by 32 uniform bytes (`uniformBytes`). What is left is a tree of coins, on which
the statement's probabilities are computed (`LeanVMStatement.Rpm.Pr`).

The engine of the Fiat-Shamir argument, as for the permutation (`Fs/Coins.lean`): a function of
the log that starts at zero, rises by at most `δ` in the mean at each fresh hash while the log's
size is at most `N`, and is at least one wherever an event holds, bounds the event's probability
by `N δ` (`pr_le_of_hpotential`). A log's size (`logSize`) counts each string hashed with its
length: the chance that a fresh answer is found inside a string hashed before depends on the
lengths.
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs

variable {α β : Type}

/-! ## The model -/

/-- **A query of the random-oracle model**: a coin of `n`, or the hash of a byte string. -/
inductive HQuery where
  | coin (n : ℕ)
  | hash (x : List UInt8)

/-- The answers to a query: `Fin (n + 1)` to a coin of `n`, bytes to a hash. -/
@[reducible] def HQuery.Answer : HQuery → Type
  | .coin n => Fin (n + 1)
  | .hash _ => List UInt8

/-- **A computation in the random-oracle model.** -/
abbrev HComp := Free HQuery HQuery.Answer

/-- The hash of `x`. -/
def queryHash (x : List UInt8) : HComp (List UInt8) := Free.ask (HQuery.hash x)

/-- The strings hashed so far with their digests, newest first. -/
abbrev HLog := List (List UInt8 × List UInt8)

/-- `n` uniform bytes. -/
def uniformBytes : ℕ → Coins (List UInt8)
  | 0 => pure []
  | n + 1 => do
    let b ← coin 255
    let bs ← uniformBytes n
    pure (UInt8.ofNat b.val :: bs)

/-- **The lazily sampled random oracle**: a string hashed before has its digest, a fresh one 32
uniform bytes. -/
def lazyOracle : (q : HQuery) → StateT HLog Coins q.Answer
  | .coin n => StateT.lift (coin n)
  | .hash x => fun E =>
    match List.lookup x E with
    | some d => pure (d, E)
    | none => (fun d => (d, (x, d) :: E)) <$> uniformBytes 32

/-- **A game run against the lazily sampled oracle**, from an empty log: the coins it leaves. -/
def hrun (game : HComp α) : Coins α := (game.interp lazyOracle).run' []

/-- A log's size: each string hashed counts one more than its length. -/
def logSize (E : HLog) : ℕ := (E.map fun e => e.1.length + 1).sum

theorem logSize_cons (x d : List UInt8) (E : HLog) :
    logSize ((x, d) :: E) = x.length + 1 + logSize E := by
  simp [logSize]

/-! ## What a game may return, with the log it leaves -/

theorem may_uniformBytes : ∀ {n : ℕ} {d : List UInt8}, May (uniformBytes n) d → d.length = n
  | 0, d, h => by rw [(may_pure _ _).mp h]; rfl
  | n + 1, d, h => by
    obtain ⟨b, -, h⟩ := (may_bind _ _ _).mp h
    obtain ⟨bs, hbs, h⟩ := (may_bind _ _ _).mp h
    rw [(may_pure _ _).mp h, List.length_cons, may_uniformBytes hbs]

/-- **A game, from the log `E`, may return `a` and leave the log `E'`.** -/
def HRuns (game : HComp α) (E : HLog) (a : α) (E' : HLog) : Prop :=
  May ((game.interp lazyOracle).run E) (a, E')

/-- A query's answer and the log after it, from the log `E`. -/
def HStep (q : HQuery) (E : HLog) (r : q.Answer) (E' : HLog) : Prop :=
  May (lazyOracle q E) (r, E')

theorem hruns_pure (a b : α) (E E' : HLog) :
    HRuns (Free.pure a : HComp α) E b E' ↔ b = a ∧ E' = E := by
  show May (pure (a, E)) (b, E') ↔ _
  rw [may_pure, Prod.mk.injEq]

theorem hruns_query (q : HQuery) (k : q.Answer → HComp α) (E : HLog) (a : α) (E' : HLog) :
    HRuns (Free.query q k) E a E' ↔ ∃ r E₁, HStep q E r E₁ ∧ HRuns (k r) E₁ a E' := by
  show May (lazyOracle q E >>= fun p => ((k p.1).interp lazyOracle).run p.2) (a, E') ↔ _
  rw [may_bind]
  exact ⟨fun ⟨p, h₁, h₂⟩ => ⟨p.1, p.2, h₁, h₂⟩, fun ⟨r, E₁, h₁, h₂⟩ => ⟨(r, E₁), h₁, h₂⟩⟩

theorem hstep_coin {n : ℕ} {E E' : HLog} {i : Fin (n + 1)} (h : HStep (.coin n) E i E') :
    E' = E := by
  obtain ⟨j, -, h⟩ := (may_bind _ _ _).mp h
  exact (Prod.mk.inj ((may_pure _ _).mp h)).2

/-- A hash: the digest recorded, or 32 bytes, with the string and them added to the log. -/
theorem hstep_hash {x d : List UInt8} {E E' : HLog} (h : HStep (.hash x) E d E') :
    (List.lookup x E = some d ∧ E' = E)
      ∨ (List.lookup x E = none ∧ d.length = 32 ∧ E' = (x, d) :: E) := by
  simp only [HStep, lazyOracle] at h
  split at h
  · next d' hd =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((may_pure _ _).mp h)
    exact Or.inl ⟨hd, rfl⟩
  · next hd =>
    obtain ⟨d', hd', h⟩ := (may_map _ _ _).mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Or.inr ⟨hd, may_uniformBytes hd', rfl⟩

/-! ## The potential -/

/-- A potential, zero past the size `N`. -/
noncomputable def hcapped (Ψ : HLog → ℚ) (N : ℕ) (E : HLog) : ℚ :=
  if logSize E ≤ N then Ψ E else 0

/-- What is left of the potential's budget at the log `E`. -/
noncomputable def hbudget (N : ℕ) (δ : ℚ) (E : HLog) : ℚ := ((N - logSize E : ℕ) : ℚ) * δ

theorem hcapped_nonneg {Ψ : HLog → ℚ} (hΨ : ∀ E, 0 ≤ Ψ E) (N : ℕ) (E : HLog) :
    0 ≤ hcapped Ψ N E := by
  unfold hcapped
  split
  · exact hΨ E
  · exact le_rfl

/-- **The potential along a game**, to any function of the game's end that the capped potential
and what is left of the budget bound. If `Ψ`, never negative, rises by at most `δ` in the mean at
each fresh hash that keeps the log's size at most `N`, the function's mean is at most `Ψ` before
the game plus `δ` for each unit of size short of `N`. -/
theorem ex_hrun_le_of (Ψ : HLog → ℚ) (hΨ : ∀ E, 0 ≤ Ψ E) (N : ℕ) (δ : ℚ) (hδ : 0 ≤ δ)
    (hstep : ∀ E x, x.length + 1 + logSize E ≤ N → List.lookup x E = none →
      Ex (uniformBytes 32) (fun d => Ψ ((x, d) :: E)) ≤ Ψ E + δ)
    (game : HComp α) (E : HLog) (f : α × HLog → ℚ)
    (hf : ∀ a E', HRuns game E a E' → f (a, E') ≤ hcapped Ψ N E' + hbudget N δ E') :
    Ex ((game.interp lazyOracle).run E) f ≤ hcapped Ψ N E + hbudget N δ E := by
  induction game generalizing E with
  | pure a =>
    show Ex (pure (a, E)) _ ≤ _
    rw [ex_pure']
    exact hf a E ((hruns_pure _ _ _ _).mpr ⟨rfl, rfl⟩)
  | query q k ih =>
    show Ex (lazyOracle q E >>= fun p => ((k p.1).interp lazyOracle).run p.2) _ ≤ _
    rw [ex_bind]
    have step : ∀ p : q.Answer × HLog, May (lazyOracle q E) p →
        Ex (((k p.1).interp lazyOracle).run p.2) f
          ≤ hcapped Ψ N p.2 + hbudget N δ p.2 := fun p hp =>
      ih p.1 p.2 fun a E' hr => hf a E' ((hruns_query _ _ _ _ _).mpr ⟨p.1, p.2, hp, hr⟩)
    refine (ex_mono_may _ step).trans ?_
    cases q with
    | coin n =>
      show Ex (coin n >>= fun i => pure (i, E)) _ ≤ _
      rw [ex_bind]
      simp only [ex_pure', ex_const, le_refl]
    | hash x =>
      simp only [lazyOracle]
      split
      · rw [ex_pure']
      · next hx =>
        rw [ex_map]
        by_cases hE : x.length + 1 + logSize E ≤ N
        · have h1 : ∀ d : List UInt8, hcapped Ψ N ((x, d) :: E) + hbudget N δ ((x, d) :: E)
              = Ψ ((x, d) :: E) + ((N - (x.length + 1 + logSize E) : ℕ) : ℚ) * δ := fun d => by
            simp only [hcapped, hbudget, logSize_cons, ite_eq_left hE]
          show Ex _ (fun d => hcapped Ψ N ((x, d) :: E) + hbudget N δ ((x, d) :: E)) ≤ _
          rw [funext h1, ex_add_const, hcapped, hbudget, ite_eq_left (by omega)]
          have h3 : ((N - (x.length + 1 + logSize E) : ℕ) : ℚ) + 1 ≤ ((N - logSize E : ℕ) : ℚ) := by
            exact_mod_cast (show N - (x.length + 1 + logSize E) + 1 ≤ N - logSize E by omega)
          nlinarith [hstep E x hE hx, mul_le_mul_of_nonneg_right h3 hδ]
        · have h1 : ∀ d : List UInt8,
              hcapped Ψ N ((x, d) :: E) + hbudget N δ ((x, d) :: E) = 0 := fun d => by
            have h5 : N - (x.length + 1 + logSize E) = 0 := by omega
            simp only [hcapped, hbudget, logSize_cons, ite_eq_right hE, h5, Nat.cast_zero,
              zero_mul, add_zero]
          show Ex _ (fun d => hcapped Ψ N ((x, d) :: E) + hbudget N δ ((x, d) :: E)) ≤ _
          rw [funext h1, ex_const]
          exact add_nonneg (hcapped_nonneg hΨ N E) (mul_nonneg (Nat.cast_nonneg _) hδ)

/-- **A potential bounds an event's probability.** Let `Ψ`, a function of the log that is never
negative, be zero on the empty log and rise by at most `δ` in the mean at each fresh hash that
keeps the log's size at most `N`. If, wherever a game's event holds, the log's size is at most
`N` and `Ψ` is at least one, the event's probability is at most `N δ`. -/
theorem pr_le_of_hpotential (Ψ : HLog → ℚ) (hΨ : ∀ E, 0 ≤ Ψ E) (h0 : Ψ [] = 0) (N : ℕ) (δ : ℚ)
    (hδ : 0 ≤ δ)
    (hstep : ∀ E x, x.length + 1 + logSize E ≤ N → List.lookup x E = none →
      Ex (uniformBytes 32) (fun d => Ψ ((x, d) :: E)) ≤ Ψ E + δ)
    (game : HComp α) (bad : α → Prop)
    (hbad : ∀ a E, HRuns game [] a E → bad a → logSize E ≤ N ∧ 1 ≤ Ψ E) :
    Pr (hrun game) bad ≤ N * δ := by
  have h := ex_hrun_le_of Ψ hΨ N δ hδ hstep game []
    (fun r => (open Classical in if bad r.1 then (1 : ℚ) else 0)) fun a E hr => by
      by_cases hb : bad a
      · obtain ⟨hlen, hΨ1⟩ := hbad a E hr hb
        simp only [ite_eq_left hb, hcapped, ite_eq_left hlen]
        exact le_add_of_le_of_nonneg hΨ1 (mul_nonneg (Nat.cast_nonneg _) hδ)
      · simp only [ite_eq_right hb]
        exact add_nonneg (hcapped_nonneg hΨ N E) (mul_nonneg (Nat.cast_nonneg _) hδ)
  have hsz : logSize ([] : HLog) = 0 := rfl
  simp only [hcapped, hbudget, hsz, Nat.zero_le, ↓reduceIte, h0, zero_add, Nat.sub_zero] at h
  refine le_trans (le_of_eq ?_) h
  show Pr (Prod.fst <$> (game.interp lazyOracle).run []) bad = _
  rw [pr_eq_ex, ex_map]
  rfl

/-! ## Two phases -/

/-- A game in two phases runs the first, then the second from the log the first leaves. -/
theorem hrun_bind_eq (A : HComp β) (V : β → HComp α) (E : HLog) :
    ((A >>= V).interp lazyOracle).run E
      = (A.interp lazyOracle).run E >>= fun p => ((V p.1).interp lazyOracle).run p.2 := by
  show ((Free.bind A V).interp lazyOracle).run E = _
  induction A generalizing E with
  | pure b => rfl
  | query q k ih =>
    show (lazyOracle q E >>= fun p => ((Free.bind (k p.1) V).interp lazyOracle).run p.2)
      = (lazyOracle q E >>= fun p => ((k p.1).interp lazyOracle).run p.2) >>= _
    rw [bind_assoc]
    congr 1
    funext p
    exact ih p.1 p.2

/-- **A potential for each phase bounds an event's probability.** A game runs `A`, then `V` on
its value. `Ψ` is a potential of the whole game, rising by at most `δ₁`; `Φ`, of `A`'s value and
log, is a potential of the second phase, zero when it starts and rising by at most `δ₂`. If,
wherever the event holds, the log's size is at most `N` and the two add up to at least one, the
event's probability is at most `N (δ₁ + δ₂)`. -/
theorem pr_two_phase_h (Ψ : HLog → ℚ) (hΨ : ∀ E, 0 ≤ Ψ E) (h0 : Ψ [] = 0) (N : ℕ) (δ₁ δ₂ : ℚ)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hstep : ∀ E x, x.length + 1 + logSize E ≤ N → List.lookup x E = none →
      Ex (uniformBytes 32) (fun d => Ψ ((x, d) :: E)) ≤ Ψ E + δ₁)
    (Φ : β → HLog → HLog → ℚ) (hΦ : ∀ b E₁ E, 0 ≤ Φ b E₁ E) (hΦ0 : ∀ b E₁, Φ b E₁ E₁ = 0)
    (hΦstep : ∀ b E₁ E x, x.length + 1 + logSize E ≤ N → List.lookup x E = none →
      Ex (uniformBytes 32) (fun d => Φ b E₁ ((x, d) :: E)) ≤ Φ b E₁ E + δ₂)
    (A : HComp β) (V : β → HComp α) (bad : α → Prop)
    (hbad : ∀ b E₁ a E, HRuns A [] b E₁ → HRuns (V b) E₁ a E → bad a →
      logSize E ≤ N ∧ 1 ≤ Ψ E + Φ b E₁ E) :
    Pr (hrun (A >>= V)) bad ≤ N * (δ₁ + δ₂) := by
  have hδ : 0 ≤ δ₁ + δ₂ := add_nonneg hδ₁ hδ₂
  -- the second phase, from where the first ends
  have hsecond : ∀ b E₁, HRuns A [] b E₁ →
      Ex (((V b).interp lazyOracle).run E₁)
          (fun r => open Classical in if bad r.1 then (1 : ℚ) else 0)
        ≤ hcapped Ψ N E₁ + hbudget N (δ₁ + δ₂) E₁ := by
    intro b E₁ hrun₁
    have hΨΦ : ∀ E, 0 ≤ Ψ E + Φ b E₁ E := fun E => add_nonneg (hΨ E) (hΦ b E₁ E)
    have h2 := ex_hrun_le_of (fun E => Ψ E + Φ b E₁ E) hΨΦ N (δ₁ + δ₂) hδ
      (fun E x hE hx => by
        show Ex _ (fun d => Ψ ((x, d) :: E) + Φ b E₁ ((x, d) :: E)) ≤ Ψ E + Φ b E₁ E + (δ₁ + δ₂)
        rw [ex_add]
        linarith [hstep E x hE hx, hΦstep b E₁ E x hE hx])
      (V b) E₁ (fun r => open Classical in if bad r.1 then (1 : ℚ) else 0) (fun a E hr => by
        by_cases hb : bad a
        · obtain ⟨hlen, h1⟩ := hbad b E₁ a E hrun₁ hr hb
          simp only [ite_eq_left hb, hcapped, ite_eq_left hlen]
          exact le_add_of_le_of_nonneg h1 (mul_nonneg (Nat.cast_nonneg _) hδ)
        · simp only [ite_eq_right hb]
          exact add_nonneg (hcapped_nonneg hΨΦ N E) (mul_nonneg (Nat.cast_nonneg _) hδ))
    refine h2.trans ?_
    simp only [hcapped, hΦ0, add_zero, le_refl]
  have h := ex_hrun_le_of Ψ hΨ N (δ₁ + δ₂) hδ
    (fun E x hE hx => (hstep E x hE hx).trans (by linarith)) A []
    (fun p => Ex (((V p.1).interp lazyOracle).run p.2)
      (fun r => open Classical in if bad r.1 then (1 : ℚ) else 0))
    hsecond
  have hsz : logSize ([] : HLog) = 0 := rfl
  simp only [hcapped, hbudget, hsz, Nat.zero_le, ↓reduceIte, h0, zero_add, Nat.sub_zero] at h
  refine le_trans (le_of_eq ?_) h
  show Pr (Prod.fst <$> ((A >>= V).interp lazyOracle).run []) bad = _
  rw [pr_eq_ex, ex_map, hrun_bind_eq, ex_bind]
  rfl

end LeanVM.Terminal
