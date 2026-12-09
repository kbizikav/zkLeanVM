module

public import ZkLeanVM.Fs.Rounds
public import ZkLeanVM.Fs.CodeZk
public import ZkLeanVM.Local
public import ZkLeanVM.Fs.Uniform

@[expose] public section

/-!
# The masked proof's operations, round by round

What escapes the masked proof's operations, as `Rounds.lean` does for those of a proof that is
not masked: a check opened on a line (`E_lineP`), a masked sumcheck (`E_zkSumcheckP`) and the
checks made one (`E_finishP`), each from a ledger, with the ledger it leaves.
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier

variable {ε : ℚ} {α : Type}

/-- An extension element of the prover escapes nothing if it is followed by a group that escapes
with probability at most `ε`. -/
theorem E_nextEFP {K : EF → List Ev → View → ℚ} {h : List Ev} {v : View}
    (hK : ∀ x h', h <+: h' →
      avg (fun r : Rate => K x h' (View.permuted (List.ofFn r))) ≤ ε) :
    E ε nextEFP K h v = 0 := by
  unfold nextEFP
  rw [E_seq]
  refine E_nextEFsP (n := 1) (by norm_num) fun values hl => ?_
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp
    (show (embedEF values).length = 1 by rw [length_embedEF, hl])
  rw [hx]
  simp only [E_pure]
  exact hK x _ (List.prefix_append _ _)

/-- **A check opened on a line**: the coefficients and the values are messages, and between them
the challenge is bad for few values. It escapes nothing if the group after the values escapes
with at most `ε` on a challenge that is not bad. -/
theorem E_lineP {len degree : ℕ} (hlen : 0 < len) (hdeg : 0 < degree) (f : List EF → EF)
    (l : Ledger) (A : List EF → EF → Prop) (b : ℕ)
    (hε : (b : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hstep : ∀ sent, sent.length = degree → ∃ S : Finset EF, S.card ≤ b ∧ ∀ t ∉ S, A sent t)
    {K : (List Affine × Affine) × Ledger → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (h : List Ev) (v : View)
    (hK : ∀ sent t w h', h <+: h' → sent.length = degree → w.length = len → A sent t →
      avg (fun r : Rate => K (lineForms l.next (l.next + len) degree f sent t w,
        { l with next := l.next + len + degree }) h' (View.permuted (List.ofFn r))) ≤ ε) :
    E ε ((lineP len degree f).run l) K h v = 0 := by
  have hq : (0 : ℚ) < (Fintype.card EF : ℚ) := by exact_mod_cast Fintype.card_pos
  unfold lineP allocP
  simp only [StateT.run_bind, StateT.run_modifyGet, StateT.run_monadLift, StateT.run_pure,
    bind_assoc, pure_bind, monadLift_self]
  rw [E_seq]
  refine E_nextEFsP hdeg fun values hl => ?_
  obtain ⟨S, hS, hSA⟩ := hstep (embedEF values) (by rw [length_embedEF, hl]; omega)
  refine le_trans (avg_le_of_efOf S (κ := 0) le_rfl (fun r => E_le_one _ hK1 _ _)
    fun r hr => ?_) (by
      rw [zero_add]
      exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hS) hq.le) hε)
  rw [show View.permuted (List.ofFn r) = ⟨List.ofFn r, false, true⟩ from rfl, E_seq, E_sampleEFP,
    E_seq]
  refine le_of_eq (E_nextEFsP hlen fun values' hl' => ?_)
  simp only [E_pure]
  exact hK _ _ _ _ ((List.prefix_append _ _).trans ((prefix_look _ _).trans
    (List.prefix_append _ _))) (by rw [length_embedEF, hl]; omega)
    (by rw [length_embedEF, hl']; omega) (hSA _ hr)

/-- **A masked sumcheck, round by round**: `A eps value` is the invariant of its rounds. It
escapes nothing if its rest escapes with at most `κ` on rounds that pass the tests and keep the
invariant, each round's group escaping with the fraction of the challenges that break it. -/
theorem E_zkSumcheckP {n d : ℕ} (claim : Affine) (l : Ledger)
    (A : EF → EF → List (List EF × EF) → Prop) (b : ℕ) {κ : ℚ} (hκ : 0 ≤ κ)
    (hε : κ + (b : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hstep : ∀ eps value pre coeffs, A eps value pre → coeffs.length = d + 1 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A eps value (pre ++ [(coeffs, c)]))
    (hA : ∀ eps value, A eps value [])
    {K : (List EF × Affine) × Ledger → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (h : List Ev) (v : View)
    (hK : ∀ eps value rounds last h' v', h <+: h' → 0 < n → eps ≠ 0 → A eps value rounds →
      sumcheckClaim value rounds = some last → rounds.length = n →
      (∀ x ∈ rounds, x.1.length = d + 1) →
      K ((rounds.map (·.2), unmask l.next d eps (rounds.map (·.2)) last),
        { next := l.next + n * (d + 1)
          relations := l.relations ++ [Affine.combine
            [(eps, claim), (1, maskSum l.next n d), (0 - value, .const 1)]] }) h' v' ≤ κ) :
    E ε ((zkSumcheckP n d claim).run l) K h v ≤ 0 := by
  have hq : (0 : ℚ) ≤ (b : ℚ) / (Fintype.card EF : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold zkSumcheckP allocP assertZeroP
  simp only [StateT.run_bind, StateT.run_modifyGet, StateT.run_monadLift, StateT.run_pure,
    bind_assoc, pure_bind, monadLift_self, modify]
  rw [E_seq, E_requireP]
  split
  swap
  · exact le_rfl
  next hn =>
  rw [E_seq, E_duplexP]
  refine avg_le fun r => ?_
  have hε0 : 0 ≤ ε := le_trans (add_nonneg hκ hq) hε
  rw [show View.permuted (List.ofFn r) = ⟨List.ofFn r, false, true⟩ from rfl]
  rw [E_seq, E_sampleEFP]
  rw [E_seq]
  refine le_of_eq (E_nextEFP fun value h₂ hp₂ => avg_le fun r' => le_trans ?_
    (le_trans (le_add_of_nonneg_right hq) hε))
  rw [E_seq]
  refine E_verifySumcheckP (A (efOf r) value) b value hκ hε (hstep (efOf r) value)
    (fun a h v => E_le_one _ hK1 _ _) n _ _ (hA (efOf r) value) ?_
  intro rounds last h' v' hp hA' hc hl hsh
  simp only [E_seq, E_requireP, E_pure]
  split
  · next hne =>
    exact hK _ _ _ _ _ _ (((prefix_look _ _).trans hp₂).trans hp) (of_decide_eq_true hn)
      (by simpa using hne) hA' hc hl hsh
  · exact hκ
/-- **The checks made one**: the challenge that combines them is bad for few values. -/
theorem E_finishP (l : Ledger) (S : Finset EF) {κ : ℚ} (hκ : 0 ≤ κ)
    {K : (List EF × EF) × Ledger → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (h : List Ev) (v : View)
    (hK : ∀ eta h' v', h <+: h' → eta ∉ S →
      K (((finishOut l eta).1.toList, (finishOut l eta).2), l) h' v' ≤ κ) :
    E ε (finishP.run l) K h v ≤ κ + (S.card : ℚ) / (Fintype.card EF : ℚ) := by
  unfold finishP
  simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_pure, StateT.run_get, bind_assoc,
    pure_bind, monadLift_self]
  rw [E_seq, E_duplexP]
  refine avg_le_of_efOf S hκ (fun r => E_le_one _ hK1 _ _) fun r hr => ?_
  rw [show View.permuted (List.ofFn r) = ⟨List.ofFn r, false, true⟩ from rfl, E_seq, E_sampleEFP]
  simp only [E_pure]
  exact hK _ _ _ (prefix_look _ _) hr

/-! ## The masked GKR -/

/-- A layer of the masked GKR verifier, on the running point and the forms of the claims. -/
def zkGkrStep (layerVars : ℕ) (s : List EF × Affine × Affine) :
    ZkP (ForInStep (List EF × Affine × Affine)) := do
  let alpha ← (do duplexP; sampleEFP : VP EF)
  let (scPoint, summand) ← zkSumcheckP layerVars 3 (Affine.combine [(1, s.2.1), (alpha, s.2.2)])
  let scPoint := scPoint.reverse
  let (inner, constraint) ← lineP 4 2 fun v =>
    alpha * v.getD 2 0 * v.getD 3 0 + (v.getD 0 0 * v.getD 3 0 + v.getD 1 0 * v.getD 2 0)
  let beta ← (sampleEFP : VP EF)
  assertZeroP (Affine.combine [(1, summand), (0 - eqPoly s.1 scPoint, constraint)])
  let atBeta (l : Nat) := Affine.combine
    [(1 - beta, inner.getD l (.const 0)), (beta, inner.getD (l + 1) (.const 0))]
  pure (ForInStep.yield (scPoint ++ [beta], atBeta 0, atBeta 2))

/-- The masked GKR verifier is its layers. -/
theorem verifyGkrQuotientZkP_eq (nVars : ℕ) : verifyGkrQuotientZkP nVars =
    (lineP 64 32 topNumerator >>= fun forms =>
      (monadLift (sampleEFsP 5 : VP (List EF)) : ZkP (List EF)) >>= fun point =>
      forIn (List.range' 5 (nVars - 5)) (point,
        Affine.combine (List.zip (evalEq point) (forms.1.take 32)),
        Affine.combine (List.zip (evalEq point) (forms.1.drop 32))) zkGkrStep >>= fun s =>
      pure (forms.2, s)) := by
  unfold verifyGkrQuotientZkP
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel,
    Nat.div_one]
  rfl

/-- A loop with a ledger, one pass on. -/
theorem run_forIn_cons {β γ : Type} (f : γ → β → ZkP (ForInStep β)) (a : γ) (l : List γ) (b : β)
    (lk : Ledger) :
    (forIn (a :: l) b f).run lk = (f a b).run lk >>= fun r =>
      match r.1 with
      | .done b' => pure (b', r.2)
      | .yield b' => (forIn l b' f).run r.2 := by
  rw [List.forIn_cons, StateT.run_bind]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨r, l'⟩ := r
  cases r <;> rfl

section ZkGkr

variable (A₂ : ZkGkrTranscript → Prop)
  (A₃ : ZkGkrTranscript → EF → EF → EF → ℕ → ℕ → List (List EF × EF) → Prop)
  (A₄ : ZkGkrTranscript → EF → EF → EF → ℕ → ℕ → List (List EF × EF) → List EF → EF → Prop)

set_option maxHeartbeats 1600000 in
/-- **The masked GKR's layers, round by round**: `A₂` is the invariant between two layers, `A₃`
the one within a layer's masked sumcheck, of the layer's first challenge, the sumcheck's
challenge and value, and the pads the layer spends, `A₄` the one after the layer's line's
challenge. -/
theorem E_zkGkrLayers (b : ℕ) {κ : ℚ} (hκ : 0 ≤ κ)
    (hε : κ + (2 * b : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (h2 : ∀ τ, A₂ τ → ∃ S : Finset EF, S.card ≤ b ∧
      ∀ alpha ∉ S, ∀ eps value first direction, A₃ τ alpha eps value first direction [])
    (h3 : ∀ τ alpha eps value first direction pre coeffs,
      A₃ τ alpha eps value first direction pre → coeffs.length = 4 →
      ∃ S : Finset EF, S.card ≤ b ∧
        ∀ c ∉ S, A₃ τ alpha eps value first direction (pre ++ [(coeffs, c)]))
    (h4 : ∀ τ alpha eps value first direction rounds sent,
      A₃ τ alpha eps value first direction rounds →
      rounds.length = τ.point.length + τ.layers.length → sent.length = 2 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ t ∉ S, A₄ τ alpha eps value first direction rounds sent t)
    (h5 : ∀ τ alpha eps value first direction rounds sent t w,
      A₄ τ alpha eps value first direction rounds sent t → w.length = 4 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ beta ∉ S, A₂ { τ with layers := τ.layers ++
        [⟨alpha, eps, value, rounds, sent, t, w, beta, first, direction⟩] })
    {K : (List EF × Affine × Affine) × Ledger → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (l₀ : Ledger) (sent₀ : List EF) (t₀ : EF) (w₀ : List EF) (dir₀ : ℕ) (point : List EF)
    (hpoint : 0 < point.length) (m : ℕ) :
    ∀ (layers : List ZkGkrLayer) (s : List EF × Affine × Affine) (lk : Ledger) (h : List Ev)
      (v : View), A₂ ⟨sent₀, t₀, w₀, dir₀, point, layers⟩ →
      ZkGkrInv l₀ ⟨sent₀, t₀, w₀, dir₀, point, layers⟩ s lk →
      (∀ layers' s' lk' h' v', h <+: h' → A₂ ⟨sent₀, t₀, w₀, dir₀, point, layers'⟩ →
        ZkGkrInv l₀ ⟨sent₀, t₀, w₀, dir₀, point, layers'⟩ s' lk' →
        layers'.length = layers.length + m → K (s', lk') h' v' ≤ κ) →
      E ε ((forIn (List.range' s.1.length m) s zkGkrStep).run lk) K h v
        ≤ κ + (b : ℚ) / (Fintype.card EF : ℚ) := by
  have hq : (0 : ℚ) ≤ (b : ℚ) / (Fintype.card EF : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2b : (2 * b : ℚ) / (Fintype.card EF : ℚ)
      = (b : ℚ) / (Fintype.card EF : ℚ) + (b : ℚ) / (Fintype.card EF : ℚ) := by ring
  induction m with
  | zero =>
    intro layers s lk h v hA hinv hK
    rw [List.range'_zero, List.forIn_nil]
    simp only [StateT.run_pure, E_pure]
    linarith [hK layers s lk h v (List.prefix_refl _) hA hinv rfl]
  | succ m ih =>
    intro layers s lk h v hA hinv hK
    have hk : 0 < s.1.length := by
      have := hinv.len
      simp only at this
      omega
    rw [List.range'_succ, run_forIn_cons, E_seq]
    unfold zkGkrStep assertZeroP
    simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_pure, StateT.run_modifyGet,
      bind_assoc, pure_bind, monadLift_self, modify]
    rw [E_seq, E_duplexP]
    obtain ⟨S, hS, hSA⟩ := h2 _ hA
    refine le_trans (avg_le_of_efOf S le_rfl
      (fun r => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _) fun r hr => ?_) (by
        have : (S.card : ℚ) / (Fintype.card EF : ℚ) ≤ (b : ℚ) / (Fintype.card EF : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hS) (Nat.cast_nonneg _)
        linarith)
    rw [show View.permuted (List.ofFn r) = ⟨List.ofFn r, false, true⟩ from rfl, E_seq,
      E_sampleEFP, E_seq]
    refine E_zkSumcheckP _ lk
      (fun eps value pre => A₃ _ (efOf r) eps value lk.next (lk.next + s.1.length * (3 + 1)) pre)
      b le_rfl (by linarith) (fun eps value pre coeffs => h3 _ _ _ _ _ _ pre coeffs)
      (fun eps value => hSA _ hr eps value _ _)
      (fun a h v => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _) _ _ ?_
    intro eps value rounds last h' v' hp hn heps hA₃ hclaim hlen hsh
    dsimp only
    rw [E_seq]
    refine le_of_eq (E_lineP (by norm_num) (by norm_num) _ _
      (fun sent t => A₄ _ (efOf r) eps value lk.next (lk.next + s.1.length * (3 + 1)) rounds
        sent t) b (by linarith)
      (fun sent hs => h4 _ _ _ _ _ _ rounds sent hA₃ (by rw [hlen, hinv.len]) hs)
      (fun a h v => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _) _ _ ?_)
    intro sent t w h'' hp' hsl hwl hA₄
    obtain ⟨S', hS', hSA'⟩ := h5 _ _ _ _ _ _ _ _ _ w hA₄ hwl
    refine le_trans (avg_le_of_efOf S' (κ := κ + (b : ℚ) / (Fintype.card EF : ℚ)) (by linarith)
      (fun r' => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _) fun r' hr' => ?_) (by
        have : (S'.card : ℚ) / (Fintype.card EF : ℚ) ≤ (b : ℚ) / (Fintype.card EF : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hS') (Nat.cast_nonneg _)
        linarith)
    dsimp only
    rw [show View.permuted (List.ofFn r') = ⟨List.ofFn r', false, true⟩ from rfl, E_seq,
      E_sampleEFP, E_pure]
    have hinv' := zkGkrInv_snoc hinv (alpha := efOf r) t (efOf r') hk heps hlen hclaim hsl hwl
    have hl2 : s.1.length + 1 = ((rounds.map (·.2)).reverse ++ [efOf r']).length := by
      simp [hlen]
    rw [hl2]
    exact ih (layers ++ [⟨efOf r, eps, value, rounds, sent, t, w, efOf r', lk.next,
        lk.next + s.1.length * (3 + 1)⟩]) _ _ _ _ (hSA' _ hr') hinv'
      fun layers' s' lk' h''' v''' hp'' hA' hinv'' hl' =>
        hK layers' s' lk' h''' v'''
          ((((((prefix_look _ _).trans hp).trans hp').trans (prefix_look _ _)).trans hp''))
          hA' hinv'' (by
            simp only [List.length_append, List.length_cons, List.length_nil] at hl' ⊢
            omega)

end ZkGkr
section ZkGkrTop

variable (A₂ : ZkGkrTranscript → Prop)
  (A₃ : ZkGkrTranscript → EF → EF → EF → ℕ → ℕ → List (List EF × EF) → Prop)
  (A₄ : ZkGkrTranscript → EF → EF → EF → ℕ → ℕ → List (List EF × EF) → List EF → EF → Prop)

set_option maxHeartbeats 800000 in
/-- **The masked GKR verifier, round by round**: `A₀` is the invariant after the top line's
challenge, `A₁` that of the first point. It escapes nothing if its rest escapes with at most `κ`
on a transcript that has kept the invariants, with what its layers leave. -/
theorem E_verifyGkrQuotientZkP (A₀ : List EF → EF → Prop)
    (A₁ : List EF → EF → List EF → List EF → Prop) (b : ℕ) {κ : ℚ} (hκ : 0 ≤ κ)
    (hε : κ + (6 * b : ℚ) / (Fintype.card EF : ℚ) ≤ ε) (l : Ledger)
    (h0 : ∀ sent, sent.length = 32 → ∃ S : Finset EF, S.card ≤ b ∧ ∀ t ∉ S, A₀ sent t)
    (h01 : ∀ sent t w, A₀ sent t → w.length = 64 → A₁ sent t w [])
    (h1 : ∀ sent t w pre, pre.length < 5 → A₁ sent t w pre →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A₁ sent t w (pre ++ [c]))
    (h12 : ∀ sent t w point, point.length = 5 → A₁ sent t w point →
      A₂ ⟨sent, t, w, l.next, point, []⟩)
    (h2 : ∀ τ, A₂ τ → ∃ S : Finset EF, S.card ≤ b ∧
      ∀ alpha ∉ S, ∀ eps value first direction, A₃ τ alpha eps value first direction [])
    (h3 : ∀ τ alpha eps value first direction pre coeffs,
      A₃ τ alpha eps value first direction pre → coeffs.length = 4 →
      ∃ S : Finset EF, S.card ≤ b ∧
        ∀ c ∉ S, A₃ τ alpha eps value first direction (pre ++ [(coeffs, c)]))
    (h4 : ∀ τ alpha eps value first direction rounds sent,
      A₃ τ alpha eps value first direction rounds →
      rounds.length = τ.point.length + τ.layers.length → sent.length = 2 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ t ∉ S, A₄ τ alpha eps value first direction rounds sent t)
    (h5 : ∀ τ alpha eps value first direction rounds sent t w,
      A₄ τ alpha eps value first direction rounds sent t → w.length = 4 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ beta ∉ S, A₂ { τ with layers := τ.layers ++
        [⟨alpha, eps, value, rounds, sent, t, w, beta, first, direction⟩] })
    {K : (Affine × List EF × Affine × Affine) × Ledger → List Ev → View → ℚ}
    (hK1 : ∀ a h v, K a h v ≤ 1) (nVars : ℕ) (h : List Ev) (v : View)
    (hK : ∀ (τ : ZkGkrTranscript) s' l' h' v', h <+: h' → A₂ τ → τ.direction = l.next →
      τ.sent.length = 32 → τ.w.length = 64 → τ.point.length = 5 → τ.layers.length = nVars - 5 →
      ZkGkrInv { l with next := l.next + 64 + 32 } τ s' l' →
      K (((lineForms l.next (l.next + 64) 32 topNumerator τ.sent τ.t τ.w).2, s'), l') h' v'
        ≤ κ) :
    E ε ((verifyGkrQuotientZkP nVars).run l) K h v = 0 := by
  have hq : (0 : ℚ) ≤ (b : ℚ) / (Fintype.card EF : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h6b : (6 * b : ℚ) / (Fintype.card EF : ℚ)
      = (b : ℚ) / (Fintype.card EF : ℚ) + ((5 : ℕ) * b : ℚ) / (Fintype.card EF : ℚ) := by
    push_cast
    ring
  have h2b : (2 * b : ℚ) / (Fintype.card EF : ℚ) ≤ (6 * b : ℚ) / (Fintype.card EF : ℚ) :=
    div_le_div_of_nonneg_right (by nlinarith [(Nat.cast_nonneg b : (0 : ℚ) ≤ b)])
      (Nat.cast_nonneg _)
  have h5q : (0 : ℚ) ≤ ((5 : ℕ) * b : ℚ) / (Fintype.card EF : ℚ) :=
    div_nonneg (by positivity) (Nat.cast_nonneg _)
  have hb1 : (b : ℚ) / (Fintype.card EF : ℚ) ≤ ε := by rw [h6b] at hε; linarith
  have hb5 : κ + (b : ℚ) / (Fintype.card EF : ℚ)
      + ((5 : ℕ) * b : ℚ) / (Fintype.card EF : ℚ) ≤ ε := by rw [h6b] at hε; linarith
  rw [verifyGkrQuotientZkP_eq]
  simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_pure, bind_assoc, pure_bind,
    monadLift_self]
  rw [E_seq]
  refine E_lineP (by norm_num) (by norm_num) topNumerator l A₀ b hb1 h0
    (fun a h v => E_le_one _ hK1 _ _) h v ?_
  intro sent t w h₁ hp₁ hsl hwl hA₀
  dsimp only
  simp only [E_seq]
  change Eavg ε (sampleEFsP 5) _ h₁ ≤ ε
  refine le_trans (Eavg_sampleEFsP_seq (by norm_num) (A₁ sent t w) b
    (κ := κ + (b : ℚ) / (Fintype.card EF : ℚ)) (by linarith) _
    (fun pre hpre hA => h1 sent t w pre hpre hA) (h01 sent t w hA₀ hwl)
    (fun a h v => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _) ?_) hb5
  intro point h₂ v₂ hp₂ hpl hA₁
  have key := E_zkGkrLayers (ε := ε) A₂ A₃ A₄ b hκ (le_trans (add_le_add le_rfl h2b) hε) h2 h3 h4
    h5
    (K := fun s h v => K (((lineForms l.next (l.next + 64) 32 topNumerator sent t w).2, s.1), s.2)
      h v) (fun a h v => hK1 _ _ _) { l with next := l.next + 64 + 32 } sent t w l.next point
    (by omega) (nVars - 5) [] _ _ h₂ v₂ (h12 sent t w point hpl hA₁)
    (zkGkrInv_start l sent t hwl hpl)
    fun layers' s' lk' h' v' hp' hA' hinv hl' =>
      hK ⟨sent, t, w, l.next, point, layers'⟩ s' lk' h' v' ((hp₁.trans hp₂).trans hp') hA' rfl hsl
        hwl hpl (by simpa using hl') hinv
  dsimp only at key
  rw [hpl] at key
  simp only [E_pure]
  exact key

end ZkGkrTop
/-! ## Masked parts that only read -/

/-- A masked part that only reads, from any ledger. -/
def QuietZ (x : ZkP α) : Prop := ∀ l, Quiet (x.run l)

theorem QuietZ.bind {β : Type} {x : ZkP α} {f : α → ZkP β} (hx : QuietZ x)
    (hf : ∀ a, QuietZ (f a)) : QuietZ (x >>= f) := fun l => by
  rw [StateT.run_bind]
  exact Quiet.bind (hx l) fun p => hf p.1 p.2

theorem quietZ_pure (a : α) : QuietZ (Pure.pure a : ZkP α) := fun _ => trivial

theorem quietZ_failure : QuietZ (failure : ZkP α) := fun _ => by
  rw [StateT.run_failure]
  exact trivial

theorem quietZ_ite (c : Prop) [Decidable c] {p q : ZkP α} (hp : QuietZ p) (hq : QuietZ q) :
    QuietZ (if c then p else q) := by
  split <;> assumption

theorem quietZ_forIn {β γ : Type} (l : List γ) {f : γ → β → ZkP (ForInStep β)}
    (hf : ∀ a b, QuietZ (f a b)) : ∀ b : β, QuietZ (forIn l b f) := by
  induction l with
  | nil =>
    intro b
    rw [List.forIn_nil]
    exact quietZ_pure b
  | cons a l ih =>
    intro b
    rw [List.forIn_cons]
    exact QuietZ.bind (hf a b) fun r => by
      cases r with
      | done b => exact quietZ_pure b
      | yield b => exact ih b

theorem quietZ_forInRange {β : Type} (r : Std.Legacy.Range) {f : ℕ → β → ZkP (ForInStep β)}
    (hf : ∀ a b, QuietZ (f a b)) (b : β) : QuietZ (forIn r b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact quietZ_forIn _ hf b

theorem quietZ_mapM {β γ : Type} (f : γ → ZkP β) (hf : ∀ a, QuietZ (f a)) (xs : List γ) :
    QuietZ (xs.mapM f) := by
  have loop : ∀ (xs : List γ) (acc : List β), QuietZ (List.mapM.loop f xs acc) := by
    intro xs
    induction xs with
    | nil => intro acc; exact quietZ_pure _
    | cons x xs ih => intro acc; exact QuietZ.bind (hf x) fun b => ih (b :: acc)
  exact loop xs []

theorem quiet_nextEFP : Quiet nextEFP := by
  unfold nextEFP
  quiet

theorem quietZ_readSealedP : QuietZ readSealedP := fun _ => by
  unfold readSealedP allocP
  simp only [StateT.run_bind, StateT.run_modifyGet, StateT.run_monadLift, StateT.run_pure,
    bind_assoc, pure_bind, monadLift_self]
  exact Quiet.bind quiet_nextEFP fun _ => trivial

/-- Shows that a masked program only reads, following its shape. -/
syntax "quietZ" : tactic

macro_rules
  | `(tactic| quietZ) => `(tactic| ((try dsimp only); first
    | with_reducible_and_instances exact quietZ_pure _
    | with_reducible_and_instances exact quietZ_failure
    | exact quietZ_mapM _ (fun _ => quietZ_readSealedP) _
    | ((with_reducible_and_instances refine QuietZ.bind ?_ ?_)
       · quietZ
       · intro _; quietZ)
    | ((with_reducible_and_instances refine quietZ_ite _ ?_ ?_) <;> quietZ)
    | ((with_reducible_and_instances refine quietZ_forInRange _ ?_ _); intro _ _; quietZ)
    | ((with_reducible_and_instances refine quietZ_forIn _ ?_ _); intro _ _; quietZ)
    | (split <;> quietZ)))

theorem quietZ_logupClaims (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ)
    (bytecode : List F) (tables : List (Table × ℕ)) (gkrPoint : List EF) :
    QuietZ (Verifier.logupClaims (V := Affine) (fun n => (List.range n).mapM fun _ => readSealedP)
      gamma beta betaEq logMemory bytecode tables gkrPoint) := by
  unfold Verifier.logupClaims
  quietZ

/-- The masked `logupClaims` begins with a message. -/
theorem logupClaimsZk_read (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ)
    (bytecode : List F) (tables : List (Table × ℕ)) (gkrPoint : List EF) (l : Ledger) :
    ∃ k, (Verifier.logupClaims (V := Affine) (fun n => (List.range n).mapM fun _ => readSealedP)
      gamma beta betaEq logMemory bytecode tables gkrPoint).run l = VP.read 5 k :=
  ⟨_, rfl⟩

/-! ## The masked LogUp -/

set_option linter.overlappingInstances false in
/-- The masked program's runs: from a ledger, a history and a sponge, a value and the three. -/
instance : RetMonad ZkP (Ledger × List Ev × View) where
  ret p s a s' := Out (p.run s.1) s.2.1 s.2.2 (a, s'.1) s'.2.1 s'.2.2
  ret_pure a b s s' := by
    obtain ⟨l, h, v⟩ := s
    obtain ⟨l', h', v'⟩ := s'
    show Out (VP.ret (a, l)) h v (b, l') h' v' ↔ _
    constructor
    · intro ho
      cases ho
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, heq⟩
      cases heq
      exact .ret _ _ _
  ret_bind x f s b s' := by
    show Out ((x.run s.1).bind fun p => (f p.1).run p.2) s.2.1 s.2.2 (b, s'.1) s'.2.1 s'.2.2 ↔ _
    rw [out_bind]
    constructor
    · rintro ⟨⟨a, l'⟩, h', v', h1, h2⟩
      exact ⟨a, (l', h', v'), h1, h2⟩
    · rintro ⟨a, ⟨l', h', v'⟩, h1, h2⟩
      exact ⟨(a, l'), h', v', h1, h2⟩
  pure_eq _ := rfl

theorem not_ret_failureZ (s : Ledger × List Ev × View) (a : α) (s' : Ledger × List Ev × View) :
    ¬ RetMonad.ret (failure : ZkP α) s a s' := by
  intro ho
  have ho' : Out ((failure : ZkP α).run s.1) s.2.1 s.2.2 (a, s'.1) s'.2.1 s'.2.2 := ho
  rw [StateT.run_failure] at ho'
  change Out VP.fail _ _ _ _ _ at ho'
  cases ho'

/-- A value read sealed: its form, and the pad it spends. -/
theorem ret_readSealedP {s s' : Ledger × List Ev × View} {a : Affine}
    (ho : RetMonad.ret readSealedP s a s') :
    s'.1 = { s.1 with next := s.1.next + 1 } ∧ ∃ sent : EF, a = ⟨sent, [(s.1.next, 0 - 1)]⟩ := by
  obtain ⟨l, h, v⟩ := s
  obtain ⟨l', h', v'⟩ := s'
  have ho' : Out (readSealedP.run l) h v (a, l') h' v' := ho
  unfold readSealedP allocP at ho'
  simp only [StateT.run_bind, StateT.run_modifyGet, StateT.run_monadLift, StateT.run_pure,
    bind_assoc, pure_bind, monadLift_self] at ho'
  obtain ⟨sent, h1, v1, -, hp⟩ := (out_bind _ _ _ _ _ _ _).mp ho'
  simp only [VP.pure_eq] at hp
  cases hp
  exact ⟨rfl, sent, rfl⟩

/-- The ledger spends pads and keeps its checks. -/
def Grows (s s' : Ledger × List Ev × View) : Prop :=
  s.1.next ≤ s'.1.next ∧ s'.1.relations = s.1.relations

/-- A form read sealed: it reads one pad, spent. -/
def Sealed (s : Ledger × List Ev × View) (a : Affine) : Prop :=
  Local s.1.next a ∧ a.pads.length ≤ 1

theorem ret_readSealeds {k : ℕ} {s s' : Ledger × List Ev × View} {l : List Affine}
    (ho : RetMonad.ret ((List.range k).mapM fun _ => readSealedP) s l s') :
    Grows s s' ∧ ∀ a ∈ l, Sealed s' a :=
  all_mapM Grows Sealed (fun _ => ⟨le_rfl, rfl⟩)
    (fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩)
    (fun _ _ _ hr hq => ⟨hq.1.mono hr.1, hq.2⟩) _ (fun _ s a s' h => by
      obtain ⟨hl, sent, rfl⟩ := ret_readSealedP h
      refine ⟨⟨by rw [hl]; exact Nat.le_succ _, by rw [hl]⟩, local_of_below fun p hp => ?_,
        by simp⟩
      obtain rfl : p = (s.1.next, 0 - 1) := by simpa using hp
      rw [hl]
      exact Nat.lt_succ_self _) _ ho

section ZkLogup

open Logup

variable (A₂ : ZkGkrTranscript → Prop)
  (A₃ : ZkGkrTranscript → EF → EF → EF → ℕ → ℕ → List (List EF × EF) → Prop)
  (A₄ : ZkGkrTranscript → EF → EF → EF → ℕ → ℕ → List (List EF × EF) → List EF → EF → Prop)

set_option maxHeartbeats 1600000 in
/-- **The masked LogUp verifier, round by round**: it escapes nothing if, on a transcript that
has kept the masked GKR's invariants, with the checks it leaves (`LogupOkZk`), each reading pads
spent, the group after its last message escapes with at most `ε`. -/
theorem E_verifyLogupZkP (A₀ : List EF → EF → Prop)
    (A₁ : List EF → EF → List EF → List EF → Prop) (b : ℕ)
    (hε : (6 * b : ℚ) / (Fintype.card EF : ℚ) ≤ ε) (l : Ledger)
    (h0 : ∀ sent, sent.length = 32 → ∃ S : Finset EF, S.card ≤ b ∧ ∀ t ∉ S, A₀ sent t)
    (h01 : ∀ sent t w, A₀ sent t → w.length = 64 → A₁ sent t w [])
    (h1 : ∀ sent t w pre, pre.length < 5 → A₁ sent t w pre →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A₁ sent t w (pre ++ [c]))
    (h12 : ∀ sent t w point, point.length = 5 → A₁ sent t w point →
      A₂ ⟨sent, t, w, l.next, point, []⟩)
    (h2 : ∀ τ, A₂ τ → ∃ S : Finset EF, S.card ≤ b ∧
      ∀ alpha ∉ S, ∀ eps value first direction, A₃ τ alpha eps value first direction [])
    (h3 : ∀ τ alpha eps value first direction pre coeffs,
      A₃ τ alpha eps value first direction pre → coeffs.length = 4 →
      ∃ S : Finset EF, S.card ≤ b ∧
        ∀ c ∉ S, A₃ τ alpha eps value first direction (pre ++ [(coeffs, c)]))
    (h4 : ∀ τ alpha eps value first direction rounds sent,
      A₃ τ alpha eps value first direction rounds →
      rounds.length = τ.point.length + τ.layers.length → sent.length = 2 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ t ∉ S, A₄ τ alpha eps value first direction rounds sent t)
    (h5 : ∀ τ alpha eps value first direction rounds sent t w,
      A₄ τ alpha eps value first direction rounds sent t → w.length = 4 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ beta ∉ S, A₂ { τ with layers := τ.layers ++
        [⟨alpha, eps, value, rounds, sent, t, w, beta, first, direction⟩] })
    {K : LogupClaims Affine × Ledger → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) (hshape : ∀ x ∈ tables, TableShape x.1)
    (hvars : 5 ≤ logupNVars logMemory (Nat.log2 bytecode.length - 4) tables)
    (h : List Ev) (v : View)
    (hK : ∀ (τ : ZkGkrTranscript) claims rels l' h', h <+: h' → A₂ τ → τ.direction = l.next →
      l'.relations = l.relations ++ rels →
      rels.length = 2 * (logupNVars logMemory (Nat.log2 bytecode.length - 4) tables - 5) + 3 →
      (∀ r ∈ rels, Local l'.next r) → l.next ≤ l'.next →
      LogupOkZk gamma beta betaEq logMemory bytecode tables claims τ rels →
      AllClaims (fun a => Local l'.next a ∧ a.pads.length ≤ 1) claims →
      avg (fun r : Rate => K (claims, l') h' (View.permuted (List.ofFn r))) ≤ ε) :
    E ε ((verifyLogupZkP gamma beta betaEq logMemory bytecode tables).run l) K h v ≤ 0 := by
  have hε0 : 0 ≤ ε := le_trans (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) hε
  unfold verifyLogupZkP
  simp only [StateT.run_bind]
  rw [E_seq]
  refine le_of_eq (E_verifyGkrQuotientZkP A₂ A₃ A₄ A₀ A₁ b le_rfl (by rw [zero_add]; exact hε) l
    h0 h01 h1 h12 h2 h3 h4 h5 (fun a h v => E_le_one _ hK1 _ _) _ h v ?_)
  intro τ s' l' h' v' hp hA hdir hsl hwl hpl hll hinv
  obtain ⟨point, numF, denF⟩ := s'
  obtain ⟨⟨relsG, hrelsG, hlenG, hlocG, hokG⟩, hnextG, hnumG, hdenG, hlenP⟩ := hinv
  dsimp only at hrelsG hnextG hnumG hdenG hlenP hokG ⊢
  unfold assertZeroP
  simp only [StateT.run_modifyGet, StateT.run_pure, modify, pure_bind]
  rw [E_seq]
  refine E_quiet le_rfl hε0 _ (quietZ_logupClaims gamma beta betaEq logMemory bytecode tables
    point _) h' v' ?_
  rintro ⟨⟨claims, num, den⟩, l₂⟩ h'' hout
  obtain ⟨k, hk⟩ := logupClaimsZk_read gamma beta betaEq logMemory bytecode tables point
    { l' with relations := l'.relations ++
      [(lineForms l.next (l.next + 64) 32 topNumerator τ.sent τ.t τ.w).2] }
  refine ⟨fun heq => ?_, fun _ => ?_⟩
  · obtain ⟨v'', ho⟩ := hout v'
    rw [hk] at ho
    exact absurd heq ho.read_ne
  · simp only [E_pure]
    obtain ⟨v'', ho⟩ := hout v'
    have hret : RetMonad.ret (Verifier.logupClaims (V := Affine)
        (fun n => (List.range n).mapM fun _ => readSealedP) gamma beta betaEq logMemory bytecode
        tables point)
        (({ l' with relations := l'.relations ++
          [(lineForms l.next (l.next + 64) 32 topNumerator τ.sent τ.t τ.w).2] } : Ledger), h', v')
        (claims, num, den) (l₂, h'', v'') := ho
    obtain ⟨⟨hnx, hrl⟩, hall⟩ := all_logupClaims Grows Sealed (fun _ => ⟨le_rfl, rfl⟩)
      (fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩)
      (fun _ _ _ hr hq => ⟨hq.1.mono hr.1, hq.2⟩) not_ret_failureZ _
      (fun _ _ _ _ hr => ret_readSealeds hr) gamma beta betaEq logMemory bytecode tables point hret
    dsimp only at hnx hrl
    have hsem := fun pad : ℕ → EF => ret_logupClaims (n := ZkP) (LinearSem.pads pad) gamma betaEq
      point _ (fun k s l s' hl => by simpa using length_mapM _ _ hl) beta logMemory bytecode
      tables hshape hret
    obtain ⟨hpoint, hpn, hpd, -, hfound, -, -⟩ := hsem fun _ => 0
    subst hpoint
    have hlen : claims.gkrPoint.length
        = logupNVars logMemory (Nat.log2 bytecode.length - 4) tables := by
      rw [hlenP, hpl, hll]
      omega
    have hlay : layout logMemory (Nat.log2 bytecode.length - 4) tables
        = (sectionsEnd (sortTablesByHeight tables) (2 ^ logMemory + 2 ^ max
              (Nat.log2 bytecode.length - 4)
              (((sortTablesByHeight tables).head?.map (·.2)).getD 0)),
            offsets (sortTablesByHeight tables) (2 ^ logMemory + 2 ^ max
              (Nat.log2 bytecode.length - 4)
              (((sortTablesByHeight tables).head?.map (·.2)).getD 0))) := by
      rw [layout, foldl_layoutStep, List.nil_append]
    have hallL : AllClaims (fun a => Local l₂.next a) claims := hall.imp fun _ hq => hq.1
    have hnumL : Local l₂.next num := fun pad pad' hpp =>
      ((hsem pad).2.2.2.2.2.1.trans (claimsNum_congr (allClaims_local hallL hpp) _ _ _ _ _ _)).trans
        (hsem pad').2.2.2.2.2.1.symm
    have hdenL : Local l₂.next den := fun pad pad' hpp =>
      ((hsem pad).2.2.2.2.2.2.trans
        (claimsDen_congr (allClaims_local hallL hpp) _ _ _ _ _ _ _ _ _ _ _)).trans
        (hsem pad').2.2.2.2.2.2.symm
    refine hK τ claims (relsG ++ [(lineForms l.next (l.next + 64) 32 topNumerator τ.sent τ.t τ.w).2,
        Affine.combine [(1, num), (0 - 1, numF)], Affine.combine [(1, den), (0 - 1, denF)]])
      _ h'' (hp.trans ho.prefix) hA hdir ?_ ?_ ?_ ?_ ?_ ?_
    · simp [hrl, hrelsG]
    · simp only [List.length_append, hlenG, hll, List.length_cons, List.length_nil]
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact (hlocG r hr).mono hnx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact local_lineImage _ _ _ _ _ _ _ (le_trans hnextG hnx)
        · refine local_combine fun p hp => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hnumL
          · exact hnumG.mono hnx
        · refine local_combine fun p hp => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hdenL
          · exact hdenG.mono hnx
    · exact le_trans (le_trans (by omega) hnextG) hnx
    · refine ⟨hlen, hpn, hpd, hfound, by rw [hpl, hll]; omega, fun pad hzero => ?_⟩
      obtain ⟨-, -, -, -, -, hnumEq, hdenEq⟩ := hsem pad
      have hok := hokG pad fun r hr => hzero r (List.mem_append_left _ hr)
      have z1 := hzero (lineForms l.next (l.next + 64) 32 topNumerator τ.sent τ.t τ.w).2 (by simp)
      have z2 := hzero (Affine.combine [(1, num), (0 - 1, numF)]) (by simp)
      have z3 := hzero (Affine.combine [(1, den), (0 - 1, denF)]) (by simp)
      rw [padEval_combine] at z2 z3
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at z2 z3
      have hn : padEval pad numF = padEval pad num := by linear_combination -z2
      have hd : padEval pad denF = padEval pad den := by linear_combination -z3
      have hn' : padEval pad num = _ := hnumEq
      have hd' : padEval pad den = _ := hdenEq
      rw [hlay, ← hlen] at hn' hd'
      rw [hn, hd, hn', hd'] at hok
      have htop := padEval_lineImage pad l.next (l.next + 64) topNumerator τ.sent τ.t τ.w
      rw [hsl] at htop
      refine ⟨?_, hwl, hsl, hpl, hok⟩
      rw [ZkGkrTranscript.top, hdir, hsl, ← htop]
      exact z1
    · exact hall

end ZkLogup

end ZkLeanVM.Fs
