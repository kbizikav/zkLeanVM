module

public import ZkLeanVM.Fs.Uniform
public import ZkLeanVM.Logup.Verify

@[expose] public section

/-!
# Round by round

The escape probabilities of the verifier's parts. A challenge of the extension field is the first
five elements of a rate, so it is uniform: a mean over the rate is at most the fraction of the bad
challenges, plus what the others give (`avg_le_of_efOf`).

A part is bounded for an invariant `A` of what it has read and drawn so far, which each challenge
keeps but for `b` of its values: the part escapes with at most what its rest does on a transcript
that passes its checks and has kept the invariant, each group of challenges between two messages
escaping with `b / |EF|` for each of its challenges. The invariant is that no challenge yet is bad
for any of the polynomials a committed word is close to.
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup

variable {α β γ : Type} {ε : ℚ} {h : List Ev} {v : View}

/-! ## An extension challenge is uniform -/

/-- The extension element a rate's first five elements make. -/
def efOf (r : Rate) : EF := ⟨r 0, r 1, r 2, r 3, r 4⟩

/-- A rate is an extension element and three more elements. -/
def rateEquiv : Rate ≃ EF × (Fin 3 → F) where
  toFun r := (efOf r, fun i => r ⟨i.val + 5, by omega⟩)
  invFun x := ![x.1.c0, x.1.c1, x.1.c2, x.1.c3, x.1.c4, x.2 0, x.2 1, x.2 2]
  left_inv r := by funext i; fin_cases i <;> rfl
  right_inv x := by
    obtain ⟨⟨a, b, c, d, e⟩, t⟩ := x
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl

/-- The fraction of the rates whose challenge is in a set is the set's, in the extension. -/
theorem card_efOf_mem (S : Finset EF) :
    ((Finset.univ.filter fun r => efOf r ∈ S).card : ℚ) / (Fintype.card Rate : ℚ)
      = (S.card : ℚ) / (Fintype.card EF : ℚ) := by
  have h1 : (Finset.univ.filter fun r => efOf r ∈ S).card
      = S.card * Fintype.card (Fin 3 → F) := by
    rw [← Finset.card_univ (α := Fin 3 → F), ← Finset.card_product]
    exact Finset.card_equiv rateEquiv fun r => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
      rfl
  have h2 : Fintype.card Rate = Fintype.card EF * Fintype.card (Fin 3 → F) := by
    rw [Fintype.card_congr rateEquiv, Fintype.card_prod]
  have h3 : (0 : ℚ) < (Fintype.card (Fin 3 → F) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [h1, h2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ h3.ne']

/-- **A mean over a rate is at most the fraction of the bad challenges, plus what the others
give.** -/
theorem avg_le_of_efOf {f : Rate → ℚ} {κ : ℚ} (S : Finset EF) (hκ : 0 ≤ κ) (h1 : ∀ r, f r ≤ 1)
    (hf : ∀ r, efOf r ∉ S → f r ≤ κ) : avg f ≤ κ + (S.card : ℚ) / (Fintype.card EF : ℚ) := by
  rw [← card_efOf_mem]
  exact avg_le_add_card _ hκ h1 hf

/-! ## The transcript's operations -/

/-- Extension elements of the prover escape nothing if each message is followed by a group that
escapes with probability at most `ε`. -/
theorem E_nextEFsP {n : ℕ} (hn : 0 < n) {K : List EF → List Ev → View → ℚ}
    (hK : ∀ values : List F, values.length = 5 * n →
      avg (fun r : Rate => K (embedEF values) (h ++ [Ev.read values]) (View.permuted (List.ofFn r))) ≤ ε) :
    E ε (nextEFsP n) K h v = 0 := by
  unfold nextEFsP
  rw [E_seq]
  exact E_readPaddedP (by omega) fun values hl => by simpa only [E_pure] using hK values hl

/-- An extension challenge, from a rate not sampled yet: its first five elements. -/
theorem E_sampleEFP (r : Rate) (seen : Bool) {K : EF → List Ev → View → ℚ} :
    E ε sampleEFP K h ⟨List.ofFn r, seen, true⟩ =
      K (efOf r) (look h ⟨List.ofFn r, seen, true⟩) ⟨List.ofFn r, true, false⟩ := by
  have hemb : embedEF ((List.ofFn r).take 5) = [efOf r] := by
    simp [List.ofFn_succ, embedEF, efOf]
  unfold sampleEFP sampleEFsP
  rw [show (5 * 1 + rate - 1) / rate = 1 from rfl, sampleRatesP]
  simp only [E_seq, E_sampleRateP, E_pure, hemb, ite_true]

theorem E_forIn_nil (g : γ → β → VP (ForInStep β)) (b : β) {K : β → List Ev → View → ℚ} :
    E ε (forIn ([] : List γ) b g) K h v = K b h v := by
  rw [List.forIn_nil, E_pure]

/-- What a loop's step is followed by: the loop's rest, or what follows the loop. -/
noncomputable def loopK (ε : ℚ) (g : γ → β → VP (ForInStep β)) (l : List γ)
    (K : β → List Ev → View → ℚ) : ForInStep β → List Ev → View → ℚ
  | .done b, h, v => K b h v
  | .yield b, h, v => E ε (forIn l b g) K h v

theorem loopK_le_one {g : γ → β → VP (ForInStep β)} {l : List γ} {K : β → List Ev → View → ℚ}
    (hK1 : ∀ a h v, K a h v ≤ 1) : ∀ r h v, loopK ε g l K r h v ≤ 1
  | .done _, _, _ => hK1 _ _ _
  | .yield _, _, _ => E_le_one _ hK1 _ _

/-- A loop's escape probability: the first step's, the loop's rest being its rest. -/
theorem E_forIn_cons (g : γ → β → VP (ForInStep β)) (a : γ) (l : List γ) (b : β)
    {K : β → List Ev → View → ℚ} :
    E ε (forIn (a :: l) b g) K h v = E ε (g a b) (loopK ε g l K) h v := by
  rw [List.forIn_cons, E_seq]
  congr 1
  funext r h v
  cases r <;> simp only [E_pure, loopK]

/-! ## Sumcheck -/

/-- A round of the verifier's sumcheck, on the running claim and point. -/
def sumcheckStep (d : ℕ) (s : EF × List EF) : VP (ForInStep (EF × List EF)) := do
  let coeffs ← nextEFsP (d + 1)
  requireP (coeffs.headD 0 + sum coeffs == s.1)
  checkPowGrindingP 0
  let challenge ← sampleEFP
  pure (ForInStep.yield (evalUnivariate coeffs challenge, s.2 ++ [challenge]))

/-- The verifier's sumcheck is its rounds. -/
theorem verifySumcheckP_eq (target : EF) (n d : ℕ) :
    verifySumcheckP target n d 0 =
      (forIn (List.range' 0 n) (target, ([] : List EF)) fun _ s => sumcheckStep d s) >>=
        fun s => pure (s.2, s.1) := by
  unfold verifySumcheckP
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rfl

theorem sumcheckClaim_append : ∀ (pre post : List (List EF × EF)) (target : EF),
    sumcheckClaim target (pre ++ post) = (sumcheckClaim target pre).bind fun t => sumcheckClaim t post
  | [], _, _ => rfl
  | (coeffs, c) :: pre, post, target => by
    simp only [List.cons_append, sumcheckClaim]
    split
    · exact sumcheckClaim_append pre post _
    · rfl

/-- **Sumcheck, round by round**: the rounds left escape with at most what their rest does on
rounds that pass the tests and keep the invariant, each round's group escaping with the fraction
of the challenges that break it. -/
theorem E_sumcheckRounds (A : List (List EF × EF) → Prop) (b : ℕ) {d : ℕ} (target₀ : EF) {κ : ℚ}
    (hκ : 0 ≤ κ) (hε : κ + (b : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hstep : ∀ pre coeffs, A pre → coeffs.length = d + 1 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A (pre ++ [(coeffs, c)]))
    {K : EF × List EF → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1) (l : List ℕ) :
    ∀ (pre : List (List EF × EF)) (claim : EF) (h : List Ev) (v : View), A pre →
      sumcheckClaim target₀ pre = some claim → (∀ x ∈ pre, x.1.length = d + 1) →
      (∀ rounds value h' v', h <+: h' → A rounds → sumcheckClaim target₀ rounds = some value →
        rounds.length = pre.length + l.length → (∀ x ∈ rounds, x.1.length = d + 1) →
        K (value, rounds.map (·.2)) h' v' ≤ κ) →
      E ε (forIn l (claim, pre.map (·.2)) fun _ s => sumcheckStep d s) K h v ≤ κ := by
  induction l with
  | nil =>
    intro pre claim h v hA hpre hlen hK
    rw [E_forIn_nil]
    exact hK pre claim h v (List.prefix_refl _) hA hpre (by simp) hlen
  | cons a l ih =>
    intro pre claim h v hA hpre hlen hK
    rw [E_forIn_cons, sumcheckStep, E_seq, E_nextEFsP (Nat.succ_pos d)]
    · exact hκ
    intro values hvl
    have hclen : (embedEF values).length = d + 1 := by rw [length_embedEF, hvl]; omega
    generalize embedEF values = coeffs at hclen ⊢
    obtain ⟨S, hS, hSA⟩ := hstep pre coeffs hA hclen
    refine le_trans (avg_le_of_efOf S hκ (fun r => E_le_one _ (loopK_le_one hK1) _ _)
      fun r hr => ?_) ?_
    · simp only [E_seq, E_requireP]
      split
      · next hcheck =>
        rw [show checkPowGrindingP 0 = pure () from rfl, E_pure]
        rw [show View.permuted (List.ofFn r) = ⟨List.ofFn r, false, true⟩ from rfl, E_sampleEFP,
          E_pure]
        have hc : coeffs.headD 0 + Verifier.sum coeffs = claim := beq_iff_eq.mp hcheck
        have hmap : pre.map (·.2) ++ [efOf r] = (pre ++ [(coeffs, efOf r)]).map (·.2) := by
          simp
        show E ε (forIn l (evalUnivariate coeffs (efOf r), pre.map (·.2) ++ [efOf r]) _) K _ _ ≤ κ
        rw [hmap]
        exact ih (pre ++ [(coeffs, efOf r)]) (evalUnivariate coeffs (efOf r)) _
          ⟨List.ofFn r, true, false⟩ (hSA _ hr)
          (by
            rw [sumcheckClaim_append, hpre]
            show sumcheckClaim claim [(coeffs, efOf r)] = _
            rw [sumcheckClaim, ite_eq_left hc]
            rfl)
          (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact hlen x hx
            · rw [List.mem_singleton.mp hx]; exact hclen)
          fun rounds value h' v' hp hA' hc' hl' hr' =>
            hK rounds value h' v' (((List.prefix_append h _).trans (prefix_look _ _)).trans hp)
              hA' hc' (by
                simp only [List.length_append, List.length_cons, List.length_nil] at hl' ⊢
                omega) hr'
      · exact hκ
    · exact le_trans (add_le_add le_rfl
        (div_le_div_of_nonneg_right (by exact_mod_cast hS) (Nat.cast_nonneg _))) hε

/-- **The verifier's sumcheck, round by round.** -/
theorem E_verifySumcheckP (A : List (List EF × EF) → Prop) (b : ℕ) {d : ℕ} (target : EF) {κ : ℚ}
    (hκ : 0 ≤ κ) (hε : κ + (b : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hstep : ∀ pre coeffs, A pre → coeffs.length = d + 1 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A (pre ++ [(coeffs, c)]))
    {K : List EF × EF → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (n : ℕ) (h : List Ev) (v : View) (hA : A [])
    (hK : ∀ rounds value h' v', h <+: h' → A rounds → sumcheckClaim target rounds = some value →
      rounds.length = n → (∀ x ∈ rounds, x.1.length = d + 1) →
      K (rounds.map (·.2), value) h' v' ≤ κ) :
    E ε (verifySumcheckP target n d 0) K h v ≤ κ := by
  rw [verifySumcheckP_eq, E_seq]
  simp only [E_pure]
  exact E_sumcheckRounds A b target hκ hε hstep (fun _ _ _ => hK1 _ _ _) _ [] target h v hA rfl
    (by simp) fun rounds value h' v' hp hA' hc hl hr =>
      hK rounds value h' v' hp hA' hc (by simpa using hl) hr

/-! ## GKR -/

theorem gkrClaims_snoc : ∀ (pre : List GkrLayer) (point : List EF) (cn cd : EF)
    (s s' : List EF × EF × EF) (L : GkrLayer), gkrClaims point cn cd pre = some s →
    gkrLayerClaims s.1 s.2.1 s.2.2 L = some s' → gkrClaims point cn cd (pre ++ [L]) = some s'
  | [], point, cn, cd, s, s', L, h, hL => by
    simp only [gkrClaims, Option.some.injEq] at h
    subst h
    obtain ⟨p, n, d⟩ := s'
    simp only [List.nil_append, gkrClaims, hL]
  | L0 :: rest, point, cn, cd, s, s', L, h, hL => by
    simp only [List.cons_append, gkrClaims] at h ⊢
    split at h
    · simp at h
    · next p n d hL0 =>
      exact gkrClaims_snoc rest p n d s s' L h hL

/-- A layer of the GKR verifier, on the running point and claims. -/
def gkrStep (layerVars : ℕ) (s : List EF × EF × EF) : VP (ForInStep (List EF × EF × EF)) := do
  duplexP
  let alpha ← sampleEFP
  let (scPoint, scValue) ← verifySumcheckP (s.2.1 + alpha * s.2.2) layerVars 3 0
  let scPoint := scPoint.reverse
  match ← nextEFsP 4 with
  | [nl, nr, dl, dr] =>
    requireP (scValue == eqPoly s.1 scPoint * (alpha * dl * dr + nl * dr + nr * dl))
    let beta ← sampleEFP
    pure (ForInStep.yield
      (scPoint ++ [beta], (1 - beta) * nl + beta * nr, (1 - beta) * dl + beta * dr))
  | _ => do
    failure
    pure (ForInStep.yield s)

/-- The GKR verifier is its layers. -/
theorem verifyGkrQuotientP_eq (nVars : ℕ) : verifyGkrQuotientP nVars =
    (requireP (nVars > 5) >>= fun _ => nextEFsP 32 >>= fun nums => nextEFsP 32 >>= fun dens =>
      requireP (dens.all (· != 0)) >>= fun _ => sampleEFsP 5 >>= fun point =>
      forIn (List.range' 5 (nVars - 5)) (point, evalMultilinearByEvals nums point,
        evalMultilinearByEvals dens point) gkrStep >>= fun s =>
      pure (sum (List.zipWith (fun n d => n * d.inv) nums dens), s)) := by
  unfold verifyGkrQuotientP
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel,
    Nat.div_one]
  rfl

theorem avg_ite {ι : Type} [Fintype ι] [Nonempty ι] (c : Prop) [Decidable c] (f : ι → ℚ) :
    avg (fun i => if c then f i else 0) = if c then avg f else 0 := by
  split
  · rfl
  · exact avg_const 0

section Gkr

variable (A₂ : GkrTranscript → Prop) (A₃ : GkrTranscript → EF → List (List EF × EF) → Prop)

/-- **The GKR's layers, round by round**: `A₂` is the invariant between two layers, `A₃` the one
within a layer, after its first challenge. -/
theorem E_gkrLayers (b : ℕ) {κ : ℚ} (hκ : 0 ≤ κ)
    (hε : κ + (2 * b : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (h2 : ∀ τ, A₂ τ → ∃ S : Finset EF, S.card ≤ b ∧ ∀ alpha ∉ S, A₃ τ alpha [])
    (h3 : ∀ τ alpha pre coeffs, A₃ τ alpha pre → coeffs.length = 4 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A₃ τ alpha (pre ++ [(coeffs, c)]))
    (h4 : ∀ τ alpha rounds nl nr dl dr, A₃ τ alpha rounds →
      (∀ s, gkrClaims τ.point (evalMultilinearByEvals τ.nums τ.point)
        (evalMultilinearByEvals τ.dens τ.point) τ.layers = some s → rounds.length = s.1.length) →
      ∃ S : Finset EF, S.card ≤ b ∧
      ∀ beta ∉ S, A₂ { τ with layers := τ.layers ++ [⟨alpha, rounds, nl, nr, dl, dr, beta⟩] })
    {K : List EF × EF × EF → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (nums dens point : List EF) (m : ℕ) :
    ∀ (layers : List GkrLayer) (s : List EF × EF × EF) (h : List Ev) (v : View),
      A₂ ⟨nums, dens, point, layers⟩ →
      gkrClaims point (evalMultilinearByEvals nums point) (evalMultilinearByEvals dens point)
        layers = some s →
      (∀ L ∈ layers, ∀ x ∈ L.rounds, x.1.length = 4) →
      (∀ layers' s' h' v', h <+: h' → A₂ ⟨nums, dens, point, layers'⟩ →
        gkrClaims point (evalMultilinearByEvals nums point) (evalMultilinearByEvals dens point)
          layers' = some s' →
        layers'.length = layers.length + m → (∀ L ∈ layers', ∀ x ∈ L.rounds, x.1.length = 4) →
        K s' h' v' ≤ κ) →
      E ε (forIn (List.range' s.1.length m) s gkrStep) K h v
        ≤ κ + (b : ℚ) / (Fintype.card EF : ℚ) := by
  have hq : (0 : ℚ) ≤ (b : ℚ) / (Fintype.card EF : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2b : (2 * b : ℚ) / (Fintype.card EF : ℚ)
      = (b : ℚ) / (Fintype.card EF : ℚ) + (b : ℚ) / (Fintype.card EF : ℚ) := by ring
  induction m with
  | zero =>
    intro layers s h v hA hclaims hshape hK
    rw [List.range'_zero, E_forIn_nil]
    linarith [hK layers s h v (List.prefix_refl _) hA hclaims rfl hshape]
  | succ m ih =>
    intro layers s h v hA hclaims hshape hK
    rw [List.range'_succ, E_forIn_cons, gkrStep, E_seq, E_duplexP]
    obtain ⟨S, hS, hSA⟩ := h2 _ hA
    have hK'1 := loopK_le_one (ε := ε) (g := gkrStep) (l := List.range' (s.1.length + 1) m) hK1
    refine le_trans (avg_le_of_efOf S le_rfl (fun r => E_le_one _ hK'1 _ _) fun r hr => ?_)
      (by
        have : (S.card : ℚ) / (Fintype.card EF : ℚ) ≤ (b : ℚ) / (Fintype.card EF : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hS) (Nat.cast_nonneg _)
        linarith)
    rw [show View.permuted (List.ofFn r) = ⟨List.ofFn r, false, true⟩ from rfl, E_seq,
      E_sampleEFP, E_seq]
    refine E_verifySumcheckP (A₃ _ (efOf r)) b _ le_rfl (by linarith) (h3 _ (efOf r))
      (fun a h v => E_le_one _ hK'1 _ _) _ _ _ (hSA _ hr) ?_
    intro rounds value h' v' hp hA₃ hclaim hlen hsh
    dsimp only
    rw [E_seq, E_nextEFsP (n := 4) (by norm_num)]
    intro values hvl
    obtain ⟨nl, nr, dl, dr, hemb⟩ : ∃ a b c d, embedEF values = [a, b, c, d] := by
      have := length_embedEF values
      rw [hvl] at this
      match embedEF values, this with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    rw [hemb]
    obtain ⟨S', hS', hSA'⟩ := h4 _ (efOf r) rounds nl nr dl dr hA₃
      fun s' hs' => Option.some.inj (hclaims.symm.trans hs') ▸ hlen
    refine le_trans (avg_le_of_efOf S' (κ := κ + (b : ℚ) / (Fintype.card EF : ℚ)) (by linarith)
      (fun r' => E_le_one _ hK'1 _ _) fun r' hr' => ?_)
      (by
        have : (S'.card : ℚ) / (Fintype.card EF : ℚ) ≤ (b : ℚ) / (Fintype.card EF : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hS') (Nat.cast_nonneg _)
        linarith)
    simp only [E_seq, E_requireP]
    split
    · next hcheck =>
      rw [show View.permuted (List.ofFn r') = ⟨List.ofFn r', false, true⟩ from rfl, E_sampleEFP,
        E_pure]
      have hfinal : value = eqPoly s.1 (sumcheckPoint rounds)
          * (efOf r * dl * dr + nl * dr + nr * dl) := beq_iff_eq.mp hcheck
      have hlayer : gkrLayerClaims s.1 s.2.1 s.2.2 ⟨efOf r, rounds, nl, nr, dl, dr, efOf r'⟩
          = some (sumcheckPoint rounds ++ [efOf r'], (1 - efOf r') * nl + efOf r' * nr,
            (1 - efOf r') * dl + efOf r' * dr) := by
        simp [gkrLayerClaims, hlen, hclaim, hfinal]
      have hl2 : s.1.length + 1 = ((sumcheckPoint rounds ++ [efOf r'],
          (1 - efOf r') * nl + efOf r' * nr, (1 - efOf r') * dl + efOf r' * dr) :
            List EF × EF × EF).1.length := by
        simp [sumcheckPoint, hlen]
      show E ε (forIn (List.range' (s.1.length + 1) m) _ gkrStep) K _ _ ≤ _
      rw [hl2]
      exact ih (layers ++ [⟨efOf r, rounds, nl, nr, dl, dr, efOf r'⟩]) _ _
        ⟨List.ofFn r', true, false⟩ (hSA' _ hr') (gkrClaims_snoc _ _ _ _ _ _ _ hclaims hlayer)
        (fun L hL => by
          rcases List.mem_append.mp hL with hL | hL
          · exact hshape L hL
          · rw [List.mem_singleton.mp hL]; exact hsh)
        fun layers' s' h'' v'' hp' hA' hcl hl' hsh' =>
          hK layers' s' h'' v''
            (((((prefix_look _ _).trans hp).trans (List.prefix_append _ _)).trans
              (prefix_look _ _)).trans hp') hA' hcl (by
              simp only [List.length_append, List.length_cons, List.length_nil] at hl' ⊢
              omega) hsh'
    · linarith

/-- **The GKR verifier, round by round**: `A₁` is the invariant of the first point. It escapes
with at most what its rest does on a transcript that passes the checks and has kept the
invariants; the first point and the first layer's challenge are one group. -/
theorem E_verifyGkrQuotientP (A₁ : List EF → List EF → List EF → Prop) (b : ℕ) {κ : ℚ}
    (hκ : 0 ≤ κ) (hε : κ + (6 * b : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (h1 : ∀ nums dens pre, pre.length < 5 → A₁ nums dens pre →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A₁ nums dens (pre ++ [c]))
    (h12 : ∀ nums dens point, point.length = 5 → A₁ nums dens point → A₂ ⟨nums, dens, point, []⟩)
    (h2 : ∀ τ, A₂ τ → ∃ S : Finset EF, S.card ≤ b ∧ ∀ alpha ∉ S, A₃ τ alpha [])
    (h3 : ∀ τ alpha pre coeffs, A₃ τ alpha pre → coeffs.length = 4 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A₃ τ alpha (pre ++ [(coeffs, c)]))
    (h4 : ∀ τ alpha rounds nl nr dl dr, A₃ τ alpha rounds →
      (∀ s, gkrClaims τ.point (evalMultilinearByEvals τ.nums τ.point)
        (evalMultilinearByEvals τ.dens τ.point) τ.layers = some s → rounds.length = s.1.length) →
      ∃ S : Finset EF, S.card ≤ b ∧
      ∀ beta ∉ S, A₂ { τ with layers := τ.layers ++ [⟨alpha, rounds, nl, nr, dl, dr, beta⟩] })
    {K : EF × List EF × EF × EF → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (nVars : ℕ) (h : List Ev) (v : View)
    (h0 : ∀ nums dens, nums.length = 32 → dens.length = 32 → A₁ nums dens [])
    (hK : ∀ τ out h' v', h <+: h' → A₂ τ → gkrVerify τ = some out → τ.point.length = 5 →
      τ.point.length + τ.layers.length = nVars →
      (∀ L ∈ τ.layers, ∀ x ∈ L.rounds, x.1.length = 4) → K out h' v' ≤ κ) :
    E ε (verifyGkrQuotientP nVars) K h v ≤ 0 := by
  have hq : (0 : ℚ) ≤ (b : ℚ) / (Fintype.card EF : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h6b : (6 * b : ℚ) / (Fintype.card EF : ℚ)
      = (b : ℚ) / (Fintype.card EF : ℚ) + ((5 : ℕ) * b : ℚ) / (Fintype.card EF : ℚ) := by
    push_cast
    ring
  have h2b : (2 * b : ℚ) / (Fintype.card EF : ℚ) ≤ (6 * b : ℚ) / (Fintype.card EF : ℚ) :=
    div_le_div_of_nonneg_right (by nlinarith [(Nat.cast_nonneg b : (0 : ℚ) ≤ b)])
      (Nat.cast_nonneg _)
  have h5b : (0 : ℚ) ≤ ((5 : ℕ) * b : ℚ) / (Fintype.card EF : ℚ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [verifyGkrQuotientP_eq, E_seq, E_requireP]
  split
  swap
  · exact le_rfl
  next hn =>
  rw [E_seq, E_nextEFsP (n := 32) (by norm_num)]
  intro numsV hnl
  refine avg_le fun r => ?_
  rw [E_seq, E_nextEFsP (n := 32) (by norm_num)]
  · linarith
  intro densV hdl
  have hnums : (embedEF numsV).length = 32 := by rw [length_embedEF, hnl]
  have hdens : (embedEF densV).length = 32 := by rw [length_embedEF, hdl]
  generalize embedEF numsV = nums at hnums ⊢
  generalize embedEF densV = dens at hdens ⊢
  simp only [E_seq, E_requireP, E_pure]
  rw [avg_ite]
  split
  swap
  · linarith
  next hnz =>
  refine le_trans (Eavg_sampleEFsP_seq (n := 5) (by norm_num) (A₁ nums dens) b
    (κ := κ + (b : ℚ) / (Fintype.card EF : ℚ)) (by linarith) _ (h1 nums dens) (h0 nums dens hnums hdens)
    (fun a h v => E_le_one _ (fun _ _ _ => hK1 _ _ _) _ _) ?_) (by linarith)
  intro cs h' v' hp hcs hA
  have := E_gkrLayers (ε := ε) A₂ A₃ b hκ (by linarith) h2 h3 h4
    (K := fun s h v => K (sum (List.zipWith (fun n d => n * d.inv) nums dens), s) h v)
    (fun _ _ _ => hK1 _ _ _) nums dens cs (nVars - 5) []
    (cs, evalMultilinearByEvals nums cs, evalMultilinearByEvals dens cs) h' v' (h12 _ _ _ hcs hA)
    rfl (by simp) fun layers' s' h'' v'' hp' hA' hcl hl' hsh' => by
      refine hK ⟨nums, dens, cs, layers'⟩ _ h'' v''
        ((((List.prefix_append h _).trans (List.prefix_append _ _)).trans hp).trans hp') hA' ?_
        hcs ?_ hsh'
      · have hden : ∀ d ∈ dens, d ≠ 0 := by
          intro d hd
          have := List.all_eq_true.mp hnz d hd
          simpa using this
        have hcond : nums.length = 2 ^ cs.length ∧ dens.length = 2 ^ cs.length
            ∧ ∀ d ∈ dens, d ≠ 0 := ⟨by rw [hnums, hcs]; rfl, by rw [hdens, hcs]; rfl, hden⟩
        rw [gkrVerify, ite_eq_left hcond, hcl]
        rfl
      · have hn' := of_decide_eq_true hn
        simp only [hcs, hl', List.length_nil]
        omega
  simp only [hcs] at this
  exact this

end Gkr

/-! ## Parts that only read -/

theorem quiet_pure (a : α) : Quiet (Pure.pure a : VP α) := trivial

theorem quiet_failure : Quiet (failure : VP α) := trivial

theorem quiet_requireP (c : Bool) : Quiet (requireP c) := by
  unfold requireP
  split <;> exact trivial

theorem quiet_nextEFsP (n : ℕ) : Quiet (nextEFsP n) := fun _ => trivial

theorem quiet_ite (c : Prop) [Decidable c] {p q : VP α} (hp : Quiet p) (hq : Quiet q) :
    Quiet (if c then p else q) := by
  split <;> assumption

theorem quiet_forIn (l : List γ) {f : γ → β → VP (ForInStep β)} (hf : ∀ a b, Quiet (f a b)) :
    ∀ b : β, Quiet (forIn l b f) := by
  induction l with
  | nil =>
    intro b
    rw [List.forIn_nil]
    exact trivial
  | cons a l ih =>
    intro b
    rw [List.forIn_cons]
    exact Quiet.bind (hf a b) fun r => by
      cases r with
      | done b => exact trivial
      | yield b => exact ih b

theorem quiet_forInRange (r : Std.Legacy.Range) {f : ℕ → β → VP (ForInStep β)}
    (hf : ∀ a b, Quiet (f a b)) (b : β) : Quiet (forIn r b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact quiet_forIn _ hf b

/-- Shows that a program only reads, following its shape. -/
syntax "quiet" : tactic

macro_rules
  | `(tactic| quiet) => `(tactic| ((try dsimp only); first
    | with_reducible_and_instances exact quiet_pure _
    | with_reducible_and_instances exact quiet_failure
    | with_reducible_and_instances exact quiet_requireP _
    | with_reducible_and_instances exact quiet_nextEFsP _
    | ((with_reducible_and_instances refine Quiet.bind ?_ ?_)
       · quiet
       · intro _; quiet)
    | ((with_reducible_and_instances refine quiet_ite _ ?_ ?_) <;> quiet)
    | ((with_reducible_and_instances refine quiet_forInRange _ ?_ _); intro _ _; quiet)
    | ((with_reducible_and_instances refine quiet_forIn _ ?_ _); intro _ _; quiet)
    | (split <;> quiet)))

theorem Out.length_read {m : ℕ} {h : List Ev} {v : View} {a : List F} {h' : List Ev} {v' : View}
    (ho : Out (readPaddedP m) h v a h' v') : a.length = m := by
  have ho' : Out (VP.read m VP.ret) h v a h' v' := ho
  cases ho' with
  | readNone ho'' => cases ho''; rfl
  | read values hl r ho'' => cases ho''; exact hl

theorem Out.length_nextEFsP {n : ℕ} {h : List Ev} {v : View} {a : List EF} {h' : List Ev}
    {v' : View} (ho : Out (nextEFsP n) h v a h' v') : a.length = n := by
  obtain ⟨x, h1, v1, hr, hp⟩ :=
    (out_bind (readPaddedP (5 * n)) (fun x => Pure.pure (embedEF x)) h v a h' v').mp ho
  have hp' : Out (VP.ret (embedEF x)) h1 v1 a h' v' := hp
  cases hp'
  rw [length_embedEF, hr.length_read]
  omega

/-- A program that begins with a message leaves a longer history. -/
theorem Out.read_ne {m : ℕ} {k : List F → VP α} {h : List Ev} {v : View} {a : α} {h' : List Ev}
    {v' : View} (ho : Out (.read (m + 1) k) h v a h' v') : h' ≠ h := by
  cases ho with
  | read values hl r ho' =>
    intro heq
    have := ho'.prefix.length_le
    rw [heq] at this
    simp at this

/-! ## LogUp -/

set_option linter.overlappingInstances false in
/-- The program's runs: from a history and a sponge, a value, a history and a sponge. -/
instance : RetMonad VP (List Ev × View) where
  ret p s a s' := Out p s.1 s.2 a s'.1 s'.2
  ret_pure a b s s' := by
    obtain ⟨h, v⟩ := s
    obtain ⟨h', v'⟩ := s'
    show Out (VP.ret a) h v b h' v' ↔ _
    constructor
    · intro ho
      cases ho
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, heq⟩
      cases heq
      exact .ret _ _ _
  ret_bind x f s b s' := by
    show Out (x.bind f) s.1 s.2 b s'.1 s'.2 ↔ _
    rw [out_bind]
    constructor
    · rintro ⟨a, h', v', h1, h2⟩
      exact ⟨a, (h', v'), h1, h2⟩
    · rintro ⟨a, ⟨h', v'⟩, h1, h2⟩
      exact ⟨a, h', v', h1, h2⟩
  pure_eq _ := rfl

theorem quiet_logupClaims (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) (gkrPoint : List EF) :
    Quiet (Verifier.logupClaims (V := EF) nextEFsP gamma beta betaEq logMemory bytecode tables
      gkrPoint) := by
  unfold Verifier.logupClaims
  quiet

/-- `logupClaims` begins with a message. -/
theorem logupClaims_read (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) (gkrPoint : List EF) :
    ∃ k, Verifier.logupClaims (V := EF) nextEFsP gamma beta betaEq logMemory bytecode tables
      gkrPoint = VP.read 5 k :=
  ⟨_, rfl⟩

/-- **The LogUp verifier, round by round**: it escapes nothing if, on a transcript that passes
its checks and has kept the GKR's invariants, the group after its last message escapes with at
most `ε`. -/
theorem E_verifyLogupP (A₁ : List EF → List EF → List EF → Prop) (A₂ : GkrTranscript → Prop)
    (A₃ : GkrTranscript → EF → List (List EF × EF) → Prop) (b : ℕ)
    (hε : (6 * b : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (h1 : ∀ nums dens pre, pre.length < 5 → A₁ nums dens pre →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A₁ nums dens (pre ++ [c]))
    (h12 : ∀ nums dens point, point.length = 5 → A₁ nums dens point → A₂ ⟨nums, dens, point, []⟩)
    (h2 : ∀ τ, A₂ τ → ∃ S : Finset EF, S.card ≤ b ∧ ∀ alpha ∉ S, A₃ τ alpha [])
    (h3 : ∀ τ alpha pre coeffs, A₃ τ alpha pre → coeffs.length = 4 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A₃ τ alpha (pre ++ [(coeffs, c)]))
    (h4 : ∀ τ alpha rounds nl nr dl dr, A₃ τ alpha rounds →
      (∀ s, gkrClaims τ.point (evalMultilinearByEvals τ.nums τ.point)
        (evalMultilinearByEvals τ.dens τ.point) τ.layers = some s → rounds.length = s.1.length) →
      ∃ S : Finset EF, S.card ≤ b ∧
      ∀ beta ∉ S, A₂ { τ with layers := τ.layers ++ [⟨alpha, rounds, nl, nr, dl, dr, beta⟩] })
    {K : LogupClaims EF → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) (hshape : ∀ x ∈ tables, TableShape x.1) (h : List Ev) (v : View)
    (h0 : ∀ nums dens, nums.length = 32 → dens.length = 32 → A₁ nums dens [])
    (hK : ∀ τ claims h', h <+: h' → A₂ τ →
      LogupOk gamma beta betaEq logMemory bytecode tables claims τ →
      avg (fun r : Rate => K claims h' (View.permuted (List.ofFn r))) ≤ ε) :
    E ε (verifyLogupP gamma beta betaEq logMemory bytecode tables) K h v ≤ 0 := by
  have hε0 : 0 ≤ ε := le_trans (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) hε
  unfold verifyLogupP
  dsimp only
  rw [E_seq]
  refine E_verifyGkrQuotientP A₂ A₃ A₁ b le_rfl (by linarith) h1 h12 h2 h3 h4
    (fun a h v => E_le_one _ (fun _ _ _ => hK1 _ _ _) _ _) _ h v h0 ?_
  rintro τ ⟨quotient, gkrPoint, claimNum, claimDen⟩ h' v' hp hA hverify hpt hvars hsh
  simp only [E_seq, E_requireP]
  split
  swap
  · exact le_rfl
  next hq =>
  have hq0 : quotient = 0 := by simpa using hq
  subst hq0
  refine E_quiet le_rfl hε0 _ (quiet_logupClaims gamma beta betaEq logMemory bytecode tables
    gkrPoint) h' v' ?_
  rintro ⟨claims, num, den⟩ h'' hout
  obtain ⟨k, hk⟩ := logupClaims_read gamma beta betaEq logMemory bytecode tables gkrPoint
  refine ⟨fun heq => ?_, fun _ => ?_⟩
  · obtain ⟨v'', ho⟩ := hout v'
    rw [hk] at ho
    exact absurd heq ho.read_ne
  · simp only [E_pure]
    rw [avg_ite]
    split
    swap
    · exact hε0
    next hcheck =>
    obtain ⟨hnum, hden⟩ : num = claimNum ∧ den = claimDen := by simpa using hcheck
    subst hnum hden
    obtain ⟨v'', ho⟩ := hout v'
    exact hK τ claims h'' (hp.trans ho.prefix) hA
      (logupOk_of (n := VP) nextEFsP (fun k s l s' hl => Out.length_nextEFsP hl) hshape hverify
        hvars (s := (h', v')) (s' := (h'', v'')) ho)

end ZkLeanVM.Fs
