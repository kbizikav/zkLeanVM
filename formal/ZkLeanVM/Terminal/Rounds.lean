module

public import ZkLeanVM.Terminal.Draws
public import ZkLeanVM.Fs.Rounds

@[expose] public section

/-!
# The terminal verifier's sumcheck, round by round

As `Fs/Rounds.lean`, in means over uniform bytes (`Mean.lean`): a round's polynomial is a message,
after which the digest gives the proof of work's number, if there is one after its nonce, and the
round's challenge. The rounds escape with at most what their rest does on rounds that pass the
tests and keep an invariant `A`, which each challenge keeps but for `b` of its values, each
round's group escaping with `(κ + b / |EF|) / 2 ^ bits`.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier
open ZkLeanVM.Fs (Word avg avg_mono avg_const avg_le avg_nonneg avg_le_add_card avgList
  sumcheckClaim_append)

variable {α β γ : Type} {ε : ℚ} {h : List KEv}

/-! ## The transcript's operations -/

theorem mE_readBaseP_pos {n : ℕ} (hn : 0 < n) {K : List F → List KEv → ℚ}
    (hK : ∀ values : List F, values.length = n → K values (h ++ [KEv.read values]) ≤ ε) :
    mE ε (readBaseP n) K h = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact mE_readBaseP_succ hK

/-- Extension elements of the prover escape nothing if each message is followed by a group that
escapes with probability at most `ε`. -/
theorem mE_readEFsP {n : ℕ} (hn : 0 < n) {K : List EF → List KEv → ℚ}
    (hK : ∀ values : List F, values.length = 5 * n →
      K (embedEF values) (h ++ [KEv.read values]) ≤ ε) :
    mE ε (readEFsP n) K h = 0 := by
  unfold readEFsP
  rw [mE_seq]
  exact mE_readBaseP_pos (by omega) fun values hl => by simpa only [mE_pure] using hK values hl

/-- **An extension challenge is uniform**: at most the fraction of the bad challenges, plus what
the others give. -/
theorem mE_drawEFP_le_card {K : EF → List KEv → ℚ} {κ : ℚ} (S : Finset EF) (hκ : 0 ≤ κ)
    (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ c, K c h ≤ 1) (hK : ∀ c ∉ S, K c h ≤ κ) :
    mE ε drawEFP K h ≤ κ + (S.card : ℚ) / (Fintype.card EF : ℚ) := by
  classical
  refine (mE_drawEFP_le hK0).trans ((avg_le_add_card (· ∈ S) hκ hK1 hK).trans (le_of_eq ?_))
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem mE_forIn_nil (g : γ → β → KP (ForInStep β)) (b : β) {K : β → List KEv → ℚ} :
    mE ε (forIn ([] : List γ) b g) K h = K b h := by
  rw [List.forIn_nil, mE_pure]

/-- What a loop's step is followed by: the loop's rest, or what follows the loop. -/
noncomputable def mloopK (ε : ℚ) (g : γ → β → KP (ForInStep β)) (l : List γ)
    (K : β → List KEv → ℚ) : ForInStep β → List KEv → ℚ
  | .done b, h => K b h
  | .yield b, h => mE ε (forIn l b g) K h

theorem mloopK_le_one {g : γ → β → KP (ForInStep β)} {l : List γ} {K : β → List KEv → ℚ}
    (hK1 : ∀ a h, K a h ≤ 1) : ∀ r h, mloopK ε g l K r h ≤ 1
  | .done _, _ => hK1 _ _
  | .yield _, _ => mE_le_one _ hK1 _

theorem mloopK_nonneg {g : γ → β → KP (ForInStep β)} {l : List γ} {K : β → List KEv → ℚ}
    (hK0 : ∀ a h, 0 ≤ K a h) : ∀ r h, 0 ≤ mloopK ε g l K r h
  | .done _, _ => hK0 _ _
  | .yield _, _ => mE_nonneg _ hK0 _

/-- A loop's escape probability: the first step's, the loop's rest being its rest. -/
theorem mE_forIn_cons (g : γ → β → KP (ForInStep β)) (a : γ) (l : List γ) (b : β)
    {K : β → List KEv → ℚ} :
    mE ε (forIn (a :: l) b g) K h = mE ε (g a b) (mloopK ε g l K) h := by
  rw [List.forIn_cons, mE_seq]
  congr 1
  funext r h
  cases r <;> simp only [mE_pure, mloopK]

/-! ## Sumcheck -/

/-- A round of the verifier's sumcheck, on the running claim and point. -/
def sumcheckStepK (d bits : ℕ) (s : EF × List EF) : KP (ForInStep (EF × List EF)) := do
  let coeffs ← readEFsP (d + 1)
  needP (coeffs.headD 0 + sum coeffs == s.1)
  checkPowP bits
  let challenge ← drawEFP
  pure (ForInStep.yield (evalUnivariate coeffs challenge, s.2 ++ [challenge]))

/-- The verifier's sumcheck is its rounds. -/
theorem sumcheckP_eq (target : EF) (n d bits : ℕ) :
    sumcheckP target n d bits =
      (forIn (List.range' 0 n) (target, ([] : List EF)) fun _ s => sumcheckStepK d bits s) >>=
        fun s => pure (s.2, s.1) := by
  unfold sumcheckP
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- **Sumcheck, round by round**: the rounds left escape with at most what their rest does on
rounds that pass the tests and keep the invariant, each round's group escaping with the fraction
of the challenges that break it, times that of the numbers that pass the work. -/
theorem mE_sumcheckRounds (A : List (List EF × EF) → Prop) (b : ℕ) {d bits : ℕ} (hb32 : bits ≤ 32)
    (target₀ : EF) {κ : ℚ} (hκ : 0 ≤ κ)
    (hε : (κ + (b : ℚ) / (Fintype.card EF : ℚ)) / 2 ^ bits ≤ ε)
    (hstep : ∀ pre coeffs, A pre → coeffs.length = d + 1 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A (pre ++ [(coeffs, c)]))
    {K : EF × List EF → List KEv → ℚ} (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ a h, K a h ≤ 1)
    (l : List ℕ) :
    ∀ (pre : List (List EF × EF)) (claim : EF) (h : List KEv), A pre →
      sumcheckClaim target₀ pre = some claim → (∀ x ∈ pre, x.1.length = d + 1) →
      (∀ rounds value h', h <+: h' → A rounds → sumcheckClaim target₀ rounds = some value →
        rounds.length = pre.length + l.length → (∀ x ∈ rounds, x.1.length = d + 1) →
        K (value, rounds.map (·.2)) h' ≤ κ) →
      mE ε (forIn l (claim, pre.map (·.2)) fun _ s => sumcheckStepK d bits s) K h ≤ κ := by
  have hq : (0 : ℚ) ≤ κ + (b : ℚ) / (Fintype.card EF : ℚ) :=
    add_nonneg hκ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hε0 : 0 ≤ ε := le_trans (div_nonneg hq (by positivity)) hε
  induction l with
  | nil =>
    intro pre claim h hA hpre hlen hK
    rw [mE_forIn_nil]
    exact hK pre claim h (List.prefix_refl _) hA hpre (by simp) hlen
  | cons a l ih =>
    intro pre claim h hA hpre hlen hK
    rw [mE_forIn_cons, sumcheckStepK, mE_seq, mE_readEFsP (Nat.succ_pos d)]
    · exact hκ
    intro values hvl
    have hclen : (embedEF values).length = d + 1 := by rw [length_embedEF, hvl]; omega
    generalize embedEF values = coeffs at hclen ⊢
    obtain ⟨S, hS, hSA⟩ := hstep pre coeffs hA hclen
    rw [mE_seq, mE_needP]
    split
    swap
    · exact hε0
    next hcheck =>
    have hc : coeffs.headD 0 + Verifier.sum coeffs = claim := beq_iff_eq.mp hcheck
    have hdraw : ∀ h₁, (h ++ [KEv.read values]) <+: h₁ →
        mE ε (drawEFP >>= fun challenge => pure (ForInStep.yield
          (evalUnivariate coeffs challenge, pre.map (·.2) ++ [challenge])))
          (mloopK ε (fun _ s => sumcheckStepK d bits s) l K) h₁
          ≤ κ + (b : ℚ) / (Fintype.card EF : ℚ) := by
      intro h₁ hp₁
      rw [mE_seq]
      refine (mE_drawEFP_le_card S hκ (fun c h' => mE_nonneg _ (mloopK_nonneg hK0) h')
        (fun c => mE_le_one _ (mloopK_le_one hK1) _) fun c hc' => ?_).trans (add_le_add le_rfl
          (div_le_div_of_nonneg_right (by exact_mod_cast hS) (Nat.cast_nonneg _)))
      rw [mE_pure]
      have hmap : pre.map (·.2) ++ [c] = (pre ++ [(coeffs, c)]).map (·.2) := by simp
      show mE ε (forIn l (evalUnivariate coeffs c, pre.map (·.2) ++ [c]) _) K _ ≤ κ
      rw [hmap]
      exact ih (pre ++ [(coeffs, c)]) (evalUnivariate coeffs c) _ (hSA _ hc')
        (by
          rw [sumcheckClaim_append, hpre]
          show sumcheckClaim claim [(coeffs, c)] = _
          rw [sumcheckClaim, ite_eq_left hc]
          rfl)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hlen x hx
          · rw [List.mem_singleton.mp hx]; exact hclen)
        fun rounds value h' hp hA' hc'' hl' hr' =>
          hK rounds value h' (((List.prefix_append h _).trans hp₁).trans hp) hA' hc'' (by
            simp only [List.length_append, List.length_cons, List.length_nil] at hl' ⊢
            omega) hr'
    rw [mE_seq]
    by_cases hb : bits = 0
    · subst hb
      rw [show checkPowP 0 = pure () from rfl, mE_pure]
      refine (hdraw _ (List.prefix_refl _)).trans (le_trans (le_of_eq ?_) hε)
      rw [pow_zero, div_one]
    · exact le_trans (le_of_eq (mE_checkPowP hb hb32 hε fun h₁ hp₁ => hdraw h₁ hp₁)) hε0

/-- **The verifier's sumcheck, with a proof of work of any size before each challenge, round by
round.** -/
theorem mE_sumcheckP (A : List (List EF × EF) → Prop) (b : ℕ) {d bits : ℕ} (hb32 : bits ≤ 32)
    (target : EF) {κ : ℚ} (hκ : 0 ≤ κ)
    (hε : (κ + (b : ℚ) / (Fintype.card EF : ℚ)) / 2 ^ bits ≤ ε)
    (hstep : ∀ pre coeffs, A pre → coeffs.length = d + 1 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A (pre ++ [(coeffs, c)]))
    {K : List EF × EF → List KEv → ℚ} (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ a h, K a h ≤ 1)
    (n : ℕ) (h : List KEv) (hA : A [])
    (hK : ∀ rounds value h', h <+: h' → A rounds → sumcheckClaim target rounds = some value →
      rounds.length = n → (∀ x ∈ rounds, x.1.length = d + 1) →
      K (rounds.map (·.2), value) h' ≤ κ) :
    mE ε (sumcheckP target n d bits) K h ≤ κ := by
  rw [sumcheckP_eq, mE_seq]
  simp only [mE_pure]
  exact mE_sumcheckRounds A b hb32 target hκ hε hstep (fun _ _ => hK0 _ _) (fun _ _ => hK1 _ _)
    _ [] target h hA rfl (by simp) fun rounds value h' hp hA' hc hl hr =>
      hK rounds value h' hp hA' hc (by simpa using hl) hr

end ZkLeanVM.Terminal
