module

public import Batteries.Control.Lemmas
public import LeanVM.Gkr
public import LeanVMStatement.Verifier.Logup

@[expose] public section

/-!
# The verifier's code makes the checks

The soundness theorems (`Sumcheck.lean`, `Gkr.lean`) are about checks, as functions of what is
read and drawn. Here: the verifier's monadic code makes these checks. Whatever the permutation
and the proof, a run of the code that returns has read and drawn values on which the checks'
function returns the same.

The verifier runs in any monad `m`. `MonadSupport m` says what a computation of `m` may return
(for `Id`, its value); `Ret x s a s'` says that the verifier's computation `x`, from the state
`s`, may return `a` and leave the state `s'`.
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier

/-- What a computation may return. -/
class MonadSupport (m : Type → Type) [Monad m] where
  mayReturn : {α : Type} → m α → α → Prop
  mayReturn_pure : ∀ {α : Type} (a b : α), mayReturn (pure a : m α) b ↔ b = a
  mayReturn_bind : ∀ {α β : Type} (x : m α) (f : α → m β) (b : β),
    mayReturn (x >>= f) b ↔ ∃ a, mayReturn x a ∧ mayReturn (f a) b

instance : MonadSupport Id where
  mayReturn x a := x.run = a
  mayReturn_pure a b := by
    constructor <;> intro h <;> exact h.symm
  mayReturn_bind x f b := by simp

section

variable {m : Type → Type} [Monad m] [MonadSupport m] {α β : Type}

/-- `x`, from the state `s`, may return `a` and leave the state `s'`. The state is the plain
verifier's (`State`) or the terminal one's. -/
def Ret {σ : Type} (x : StateT σ (OptionT m) α) (s : σ) (a : α) (s' : σ) : Prop :=
  MonadSupport.mayReturn (x.run s).run (some (a, s'))

theorem ret_pure {σ : Type} (a b : α) (s s' : σ) :
    Ret (pure a : StateT σ (OptionT m) α) s b s' ↔ b = a ∧ s' = s := by
  simp [Ret, MonadSupport.mayReturn_pure]

theorem ret_bind {σ : Type} (x : StateT σ (OptionT m) α) (f : α → StateT σ (OptionT m) β) (s : σ)
    (b : β) (s' : σ) :
    Ret (x >>= f) s b s' ↔ ∃ a s₁, Ret x s a s₁ ∧ Ret (f a) s₁ b s' := by
  simp only [Ret, StateT.run_bind, OptionT.run_bind, Option.elimM, MonadSupport.mayReturn_bind]
  constructor
  · rintro ⟨o, ho, h⟩
    cases o with
    | none => simp [MonadSupport.mayReturn_pure] at h
    | some p => exact ⟨p.1, p.2, ho, h⟩
  · rintro ⟨a, s₁, hx, hf⟩
    exact ⟨some (a, s₁), hx, hf⟩

theorem not_ret_failure {σ : Type} (s : σ) (a : α) (s' : σ) :
    ¬ Ret (failure : StateT σ (OptionT m) α) s a s' := by
  simp [Ret, StateT.run_failure, MonadSupport.mayReturn_pure]

theorem ret_require (c : Bool) (s : State) (u : Unit) (s' : State) :
    Ret (require c : VerifierM m Unit) s u s' ↔ c = true ∧ s' = s := by
  unfold require
  split
  · next h => simp [ret_pure, h]
  · next h => simp [not_ret_failure, h]

theorem ret_get {σ : Type} (s a s' : σ) :
    Ret (get : StateT σ (OptionT m) σ) s a s' ↔ a = s ∧ s' = s := by
  simp [Ret, MonadSupport.mayReturn_pure]

theorem ret_set {σ : Type} (t s : σ) (u : PUnit) (s' : σ) :
    Ret (set t : StateT σ (OptionT m) PUnit) s u s' ↔ s' = t := by
  simp [Ret, MonadSupport.mayReturn_pure]

theorem ret_liftM {σ : Type} (x : m α) (s : σ) (a : α) (s' : σ) :
    Ret (liftM x : StateT σ (OptionT m) α) s a s' ↔ MonadSupport.mayReturn x a ∧ s' = s := by
  show MonadSupport.mayReturn (OptionT.run (OptionT.lift x >>= fun a => pure (a, s)))
    (some (a, s')) ↔ _
  simp only [OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM,
    MonadSupport.mayReturn_bind, MonadSupport.mayReturn_pure]
  constructor
  · rintro ⟨o, ⟨a', hx, rfl⟩, h⟩
    simp only [Option.elim_some, MonadSupport.mayReturn_pure, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨some a, ⟨a, hx, rfl⟩, by simp [MonadSupport.mayReturn_pure]⟩

/-- The steps of a relation along a list. -/
inductive IterOn {γ : Type} (Step : γ → β → β → Prop) : List γ → β → β → Prop
  | nil (b : β) : IterOn Step [] b b
  | cons {x : γ} {l : List γ} {a b c : β} : Step x a b → IterOn Step l b c →
      IterOn Step (x :: l) a c

/-- A loop whose body always continues, each pass a step of `Step` that keeps the states'
invariant `I`: the steps along the list, and the invariant. -/
theorem ret_forIn_list {σ γ : Type} (f : γ → β → StateT σ (OptionT m) (ForInStep β))
    (I : σ → Prop) (Step : γ → β → β → Prop)
    (hf : ∀ x r s r' s', I s → Ret (f x r) s r' s' →
      I s' ∧ ∃ r'', r' = ForInStep.yield r'' ∧ Step x r r'') :
    ∀ (l : List γ) (init : β) (s : σ) (b : β) (s' : σ), I s →
      Ret (forIn l init f) s b s' → I s' ∧ IterOn Step l init b
  | [], init, s, b, s', hs, h => by
    rw [List.forIn_nil, ret_pure] at h
    rw [h.1, h.2]
    exact ⟨hs, IterOn.nil init⟩
  | x :: l, init, s, b, s', hs, h => by
    rw [List.forIn_cons, ret_bind] at h
    obtain ⟨r', s₁, hbody, hrest⟩ := h
    obtain ⟨hs₁, r'', rfl, hstep⟩ := hf x init s r' s₁ hs hbody
    obtain ⟨hs', hiter⟩ := ret_forIn_list f I Step hf l r'' s₁ b s' hs₁ hrest
    exact ⟨hs', IterOn.cons hstep hiter⟩

/-! ## The sponge, and what is read and drawn -/

/-- The sponge holds 16 elements. -/
def WF (s : State) : Prop := s.sponge.length = 16

/-- The permutation returns 16 elements. -/
def PermWF (π : List F → m (List F)) : Prop :=
  ∀ x y, MonadSupport.mayReturn (π x) y → y.length = 16

theorem length_embedEF : ∀ l : List F, (embedEF l).length = l.length / 5
  | _ :: _ :: _ :: _ :: _ :: rest => by
    rw [embedEF, List.length_cons, length_embedEF rest]
    simp only [List.length_cons]
    omega
  | [] => by simp [embedEF]
  | [_] => by simp [embedEF]
  | [_, _] => by simp [embedEF]
  | [_, _, _] => by simp [embedEF]
  | [_, _, _, _] => by simp [embedEF]

variable (π : List F → m (List F)) (hπ : PermWF π)

include hπ in
theorem ret_observe {chunk : List F} {s s' : State} {u : Unit}
    (h : Ret (observe π chunk) s u s') : WF s' := by
  unfold observe at h
  simp only [ret_bind, ret_get, ret_liftM, ret_set] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, sponge, _, ⟨hsponge, rfl⟩, rfl⟩ := h
  exact hπ _ _ hsponge

include hπ in
theorem ret_observeMany : ∀ (n : ℕ) (scalars : List F), scalars.length = n →
    ∀ {s s' : State} {u : Unit}, Ret (observeMany π scalars) s u s' → WF s → WF s' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro scalars hn s s' u h hs
    rw [observeMany] at h
    split at h
    · split at h
      · rw [ret_pure] at h
        rw [h.2]; exact hs
      · exact ret_observe π hπ h
    · next hlong =>
      rw [ret_bind] at h
      obtain ⟨_, s₁, h₁, h₂⟩ := h
      refine ih (scalars.drop rate).length ?_ _ rfl h₂ (ret_observe π hπ h₁)
      simp only [rate, List.length_drop] at hlong ⊢
      omega

include hπ in
/-- Absorbing something leaves a sponge of 16 elements, whatever it was. -/
theorem ret_observeMany_pos {scalars : List F} (hpos : 0 < scalars.length) {s s' : State}
    {u : Unit} (h : Ret (observeMany π scalars) s u s') : WF s' := by
  rw [observeMany] at h
  split at h
  · split at h
    · next hempty => simp [List.isEmpty_iff.mp hempty] at hpos
    · exact ret_observe π hπ h
  · rw [ret_bind] at h
    obtain ⟨_, s₁, h₁, h₂⟩ := h
    exact ret_observeMany π hπ _ _ rfl h₂ (ret_observe π hπ h₁)

include hπ in
theorem ret_readPadded {n : ℕ} {s s' : State} {l : List F}
    (h : Ret (readPadded π n) s l s') : l.length = n ∧ (WF s → WF s') := by
  unfold readPadded at h
  simp only [ret_bind, ret_get, ret_require, ret_set, ret_pure] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hsize, rfl⟩, _, _, ⟨_, rfl⟩, _, _, rfl, _, _, hobs, rfl, rfl⟩ := h
  refine ⟨?_, fun hs => ret_observeMany π hπ _ _ rfl hobs hs⟩
  have hsize := of_decide_eq_true hsize
  simp only [rate] at hsize
  simp only [List.length_take, Array.length_toList, Array.size_extract, rate]
  omega

include hπ in
theorem ret_readPadded_pos {n : ℕ} (hn : 0 < n) {s s' : State} {l : List F}
    (h : Ret (readPadded π n) s l s') : WF s' := by
  unfold readPadded at h
  simp only [ret_bind, ret_get, ret_require, ret_set, ret_pure] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hsize, rfl⟩, _, _, ⟨_, rfl⟩, _, _, rfl, _, _, hobs, rfl, rfl⟩ := h
  refine ret_observeMany_pos π hπ ?_ hobs
  have hsize := of_decide_eq_true hsize
  simp only [rate] at hsize
  simp only [Array.length_toList, Array.size_extract, rate]
  omega

include hπ in
theorem ret_nextEFs_pos {n : ℕ} (hn : 0 < n) {s s' : State} {l : List EF}
    (h : Ret (nextEFs π n) s l s') : WF s' := by
  unfold nextEFs at h
  simp only [ret_bind, ret_pure] at h
  obtain ⟨flat, _, hflat, rfl, rfl⟩ := h
  exact ret_readPadded_pos π hπ (by omega) hflat

include hπ in
theorem ret_nextEFs {n : ℕ} {s s' : State} {l : List EF}
    (h : Ret (nextEFs π n) s l s') : l.length = n ∧ (WF s → WF s') := by
  unfold nextEFs at h
  simp only [ret_bind, ret_pure] at h
  obtain ⟨flat, _, hflat, rfl, rfl⟩ := h
  obtain ⟨hlen, hwf⟩ := ret_readPadded π hπ hflat
  refine ⟨?_, hwf⟩
  rw [length_embedEF, hlen]
  omega

theorem ret_sampleRate {s s' : State} {l : List F}
    (h : Ret (sampleRate : VerifierM m (List F)) s l s') :
    l = s.sponge.drop capacity ∧ s'.sponge = s.sponge := by
  unfold sampleRate at h
  simp only [ret_bind, ret_get, ret_require, ret_set, ret_pure] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨_, rfl⟩, _, _, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

include hπ in
theorem ret_sampleRates : ∀ (n : ℕ) {s s' : State} {l : List F},
    Ret (sampleRates π n) s l s' → WF s → l.length = rate * n ∧ WF s'
  | 0, s, s', l, h, hs => by
    rw [sampleRates, ret_pure] at h
    rw [h.1, h.2]
    exact ⟨rfl, hs⟩
  | 1, s, s', l, h, hs => by
    rw [sampleRates] at h
    obtain ⟨hl, hsponge⟩ := ret_sampleRate h
    refine ⟨?_, by rw [WF, hsponge]; exact hs⟩
    rw [hl, List.length_drop, hs]
    rfl
  | n + 2, s, s', l, h, hs => by
    rw [sampleRates.eq_3 _ _ (by omega)] at h
    simp only [ret_bind, ret_pure] at h
    obtain ⟨first, s₁, h₁, _, s₂, hd, last, s₃, hl, rfl, rfl⟩ := h
    obtain ⟨hfirst, _⟩ := ret_sampleRates (n + 1) h₁ hs
    have hs₂ : WF s₂ := ret_observe π hπ hd
    obtain ⟨hlast, hsponge⟩ := ret_sampleRate hl
    refine ⟨?_, by rw [WF, hsponge]; exact hs₂⟩
    rw [List.length_append, hfirst, hlast, List.length_drop, hs₂]
    simp only [rate, capacity]
    omega

include hπ in
theorem ret_sampleEFs {n : ℕ} {s s' : State} {l : List EF}
    (h : Ret (sampleEFs π n) s l s') (hs : WF s) : l.length = n ∧ WF s' := by
  unfold sampleEFs at h
  simp only [ret_bind, ret_pure] at h
  obtain ⟨flat, _, hflat, rfl, rfl⟩ := h
  obtain ⟨hlen, hwf⟩ := ret_sampleRates π hπ _ hflat hs
  refine ⟨?_, hwf⟩
  rw [length_embedEF, List.length_take, hlen]
  simp only [rate]
  omega

include hπ in
theorem ret_sampleEF {s s' : State} {c : EF} (h : Ret (sampleEF π) s c s') (hs : WF s) :
    WF s' := by
  unfold sampleEF at h
  rw [ret_bind] at h
  obtain ⟨l, s₁, hl, hmatch⟩ := h
  have hs₁ := (ret_sampleEFs π hπ hl hs).2
  split at hmatch
  · rw [ret_pure] at hmatch
    rw [hmatch.2]; exact hs₁
  · exact absurd hmatch (not_ret_failure _ _ _)

include hπ in
theorem ret_checkPowGrinding {bits : ℕ} {s s' : State} {u : Unit}
    (h : Ret (checkPowGrinding π bits) s u s') (hs : WF s) : WF s' := by
  unfold checkPowGrinding at h
  split at h
  · rw [ret_pure] at h
    rw [h.2]; exact hs
  · simp only [ret_bind, ret_get, ret_require] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := h
    exact ret_observe π hπ hd

/-! ## Sumcheck -/

include hπ in
/-- **The sumcheck verifier's code makes the sumcheck checks.** If `verifySumcheck` returns a
point and a claim, it read `nRounds` polynomials of `degree + 1` coefficients and drew as many
challenges, the point, on which `sumcheckClaim` returns the claim. -/
theorem ret_verifySumcheck {target : EF} {nRounds degree powBits : ℕ} {s s' : State}
    {point : List EF} {value : EF}
    (h : Ret (verifySumcheck π target nRounds degree powBits) s (point, value) s') :
    (WF s → WF s') ∧ ∃ rounds : List (List EF × EF), rounds.length = nRounds
      ∧ (∀ r ∈ rounds, r.1.length = degree + 1)
      ∧ sumcheckClaim target rounds = some value ∧ point = rounds.map (·.2) := by
  -- one pass of the loop, on the running claim and point
  let Step : ℕ → EF × List EF → EF × List EF → Prop := fun _ r r' =>
    ∃ (coeffs : List EF) (c : EF), coeffs.length = degree + 1
      ∧ coeffs.headD 0 + Verifier.sum coeffs = r.1
      ∧ r'.1 = evalUnivariate coeffs c ∧ r'.2 = r.2 ++ [c]
  have hsteps : ∀ (l : List ℕ) (r r' : EF × List EF), IterOn Step l r r' →
      ∃ rounds : List (List EF × EF), rounds.length = l.length
        ∧ (∀ x ∈ rounds, x.1.length = degree + 1)
        ∧ sumcheckClaim r.1 rounds = some r'.1 ∧ r'.2 = r.2 ++ rounds.map (·.2) := by
    intro l r r' hiter
    induction hiter with
    | nil b => exact ⟨[], rfl, by simp, rfl, by simp⟩
    | cons hstep _ ih =>
      obtain ⟨coeffs, c, hlen, hcheck, hval, hpt⟩ := hstep
      obtain ⟨rounds, hn, hlens, hclaim, hpoint⟩ := ih
      refine ⟨(coeffs, c) :: rounds, by simp [hn], ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hlen
        · exact hlens x hx
      · simp only [sumcheckClaim, hcheck, ite_true]
        rw [← hval]; exact hclaim
      · rw [hpoint, hpt]; simp
  unfold verifySumcheck at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', ret_bind, ret_pure] at h
  obtain ⟨r, _, hloop, hret, rfl⟩ := h
  obtain ⟨hs', hiter⟩ := ret_forIn_list _ (fun t => WF s → WF t) Step
    (fun x r t r' t' _ hbody => by
    simp only [ret_bind, ret_pure, ret_require] at hbody
    obtain ⟨coeffs, _, hcoeffs, _, _, ⟨hcheck, rfl⟩, _, _, hpow, c, _, hc, rfl, rfl⟩ := hbody
    exact ⟨fun _ => ret_sampleEF π hπ hc (ret_checkPowGrinding π hπ hpow
        (ret_nextEFs_pos π hπ (Nat.succ_pos degree) hcoeffs)),
      _, rfl, coeffs, c, (ret_nextEFs π hπ hcoeffs).1, by simpa using hcheck, rfl, rfl⟩)
    _ _ _ _ _ id hloop
  obtain ⟨rounds, hn, hlens, hclaim, hpoint⟩ := hsteps _ _ _ hiter
  simp only [Prod.mk.injEq] at hret
  obtain ⟨rfl, rfl⟩ := hret
  exact ⟨hs', rounds, by simpa using hn, hlens, hclaim, by simpa using hpoint⟩

/-! ## The GKR for a sum of fractions -/

include hπ in
/-- **The GKR verifier's code makes the GKR checks.** If `verifyGkrQuotient` returns, it read the
32 fractions of the top layer and drew a point of 5 coordinates, then read and drew
`nVars - 5` layers, each with a sumcheck of polynomials of 4 coefficients, on which `gkrVerify`
returns the same. -/
theorem ret_verifyGkrQuotient {nVars : ℕ} {s s' : State} {out : EF × List EF × EF × EF}
    (h : Ret (verifyGkrQuotient π nVars) s out s') (hs : WF s) :
    WF s' ∧ ∃ τ : GkrTranscript, gkrVerify τ = some out ∧ τ.point.length = 5
      ∧ τ.point.length + τ.layers.length = nVars
      ∧ ∀ L ∈ τ.layers, ∀ r ∈ L.rounds, r.1.length = 4 := by
  -- one layer, on the running point and claims
  let Step : ℕ → List EF × EF × EF → List EF × EF × EF → Prop := fun k r r' =>
    r.1.length = k → r'.1.length = k + 1 ∧ ∃ L : GkrLayer,
      gkrLayerClaims r.1 r.2.1 r.2.2 L = some r' ∧ ∀ x ∈ L.rounds, x.1.length = 4
  have hsteps : ∀ (n k : ℕ) (r r' : List EF × EF × EF), IterOn Step (List.range' k n) r r' →
      r.1.length = k → ∃ layers : List GkrLayer, layers.length = n
        ∧ gkrClaims r.1 r.2.1 r.2.2 layers = some r'
        ∧ ∀ L ∈ layers, ∀ x ∈ L.rounds, x.1.length = 4 := by
    intro n
    induction n with
    | zero =>
      intro k r r' hiter _
      cases hiter
      exact ⟨[], rfl, rfl, by simp⟩
    | succ n ih =>
      intro k r r' hiter hk
      rw [List.range'_succ] at hiter
      cases hiter with
      | cons hstep hrest =>
        obtain ⟨hk', L, hL, hshape⟩ := hstep hk
        obtain ⟨layers, hn, hclaims, hshapes⟩ := ih _ _ _ hrest hk'
        refine ⟨L :: layers, by simp [hn], ?_, ?_⟩
        · simp only [gkrClaims, hL]
          exact hclaims
        · intro L' hL'
          rcases List.mem_cons.mp hL' with rfl | hL'
          · exact hshape
          · exact hshapes L' hL'
  unfold verifyGkrQuotient at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', ret_bind, ret_pure, ret_require] at h
  obtain ⟨_, _, ⟨hn, rfl⟩, nums, s₁, hnums, dens, s₂, hdens, _, _, ⟨hnonzero, rfl⟩, point, s₃,
    hpoint, r, _, hloop, rfl, rfl⟩ := h
  obtain ⟨hnumsLen, hwf₁⟩ := ret_nextEFs π hπ hnums
  obtain ⟨hdensLen, hwf₂⟩ := ret_nextEFs π hπ hdens
  obtain ⟨hpointLen, hs₃⟩ := ret_sampleEFs π hπ hpoint (hwf₂ (hwf₁ hs))
  obtain ⟨hs', hiter⟩ := ret_forIn_list _ WF Step (fun k r s r' s' hs hbody => by
    simp only [ret_bind] at hbody
    obtain ⟨_, s₁, hdup, alpha, s₂, halpha, ⟨scPoint, scValue⟩, s₃, hsc, l, s₄, hl, hmatch⟩ :=
      hbody
    have hs₂ := ret_sampleEF π hπ halpha (ret_observe π hπ hdup)
    obtain ⟨hs₃, rounds, hrounds, hshape, hclaim, rfl⟩ := ret_verifySumcheck π hπ hsc
    replace hs₃ := hs₃ hs₂
    obtain ⟨hlen, hwf₄⟩ := ret_nextEFs π hπ hl
    obtain ⟨nl, nr, dl, dr, rfl⟩ : ∃ a b c d, l = [a, b, c, d] := by
      match l, hlen with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    simp only [ret_bind, ret_require, ret_pure] at hmatch
    obtain ⟨_, _, ⟨hfinal, rfl⟩, beta, s₅, hbeta, rfl, rfl⟩ := hmatch
    refine ⟨ret_sampleEF π hπ hbeta (hwf₄ hs₃), _, rfl, fun hk => ⟨?_, ?_⟩⟩
    · simp [hrounds]
    · refine ⟨⟨alpha, rounds, nl, nr, dl, dr, beta⟩, ?_, hshape⟩
      have hfinal' : scValue = eqPoly r.1 (sumcheckPoint rounds)
          * (alpha * dl * dr + nl * dr + nr * dl) := by simpa [sumcheckPoint] using hfinal
      simp [gkrLayerClaims, hrounds, hk, hclaim, hfinal', sumcheckPoint])
    _ _ _ _ _ hs₃ hloop
  obtain ⟨layers, hlayers, hclaims, hshapes⟩ := hsteps _ _ _ _ hiter hpointLen
  have hn := of_decide_eq_true hn
  refine ⟨hs', ⟨nums, dens, point, layers⟩, ?_, hpointLen, ?_, hshapes⟩
  · have hden : ∀ d ∈ dens, d ≠ 0 := by
      intro d hd
      have := List.all_eq_true.mp hnonzero d hd
      simpa using this
    have hcond : nums.length = 2 ^ point.length ∧ dens.length = 2 ^ point.length
        ∧ ∀ d ∈ dens, d ≠ 0 := ⟨by rw [hnumsLen, hpointLen]; rfl, by rw [hdensLen, hpointLen]; rfl, hden⟩
    rw [gkrVerify, ite_eq_left hcond, hclaims]
    rfl
  · simp only [hpointLen, hlayers]
    simp only [Std.Legacy.Range.size]
    omega

include hπ in
/-- **The GKR verifier's code is sound.** If `verifyGkrQuotient` returns, then it read a
transcript that no challenge of which is bad for the fractions `t`, or, the two claims it
returns being true of `t`, no denominator of `t` is zero and the fractions add up to the value
it returns. -/
theorem verifyGkrQuotient_sound {nVars : ℕ} {s s' : State} {quotient : EF} {point : List EF}
    {claimNum claimDen : EF}
    (h : Ret (verifyGkrQuotient π nVars) s (quotient, point, claimNum, claimDen) s') (hs : WF s)
    {t : List EF × List EF} (hN : t.1.length = 2 ^ nVars) (hD : t.2.length = 2 ^ nVars)
    (hnum : claimNum = evalMultilinearByEvals t.1 point)
    (hden : claimDen = evalMultilinearByEvals t.2 point) :
    ∃ τ : GkrTranscript, gkrVerify τ = some (quotient, point, claimNum, claimDen)
      ∧ (τ.Avoids t → (∀ d ∈ t.2, d ≠ 0) ∧ fracSum t.1 t.2 = quotient) := by
  obtain ⟨_, τ, hverify, _, hvars, _⟩ := ret_verifyGkrQuotient π hπ h hs
  exact ⟨τ, hverify, fun hav =>
    gkr_sound (by rw [hvars]; exact hN) (by rw [hvars]; exact hD) hverify hav hnum hden⟩

end

end LeanVM
