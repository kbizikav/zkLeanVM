module

public import LeanVM.Logup.Fractions

@[expose] public section

/-!
# The LogUp verifier's code

If `verifyLogup` returns, it read a GKR transcript whose checks pass on the closed forms of the
evaluations read (`ret_verifyLogup`). The evaluations handed on being the witness's and no
challenge of the GKR bad, no denominator of the witness's fractions is zero and the fractions add
up to zero (`fractions_sound`, `verifyLogup_sound`).
-/

namespace LeanVM.Logup

open LeanVMStatement LeanVMStatement.Verifier

/-- **What the LogUp verifier's checks establish**, `τ` the GKR transcript it read and drew: the
GKR's checks pass on it with quotient zero, and the two claims the GKR hands on are the closed
forms of the evaluations read. -/
def LogupOk (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) (claims : LogupClaims EF) (τ : GkrTranscript) : Prop :=
  let lb := Nat.log2 bytecode.length - 4
  let lbPad := max lb (((sortTablesByHeight tables).head?.map (·.2)).getD 0)
  let sorted := sortTablesByHeight tables
  claims.gkrPoint.length = logupNVars logMemory lb tables
    ∧ claims.precompileNums.length = tables.length
    ∧ claims.precompileDens.length = tables.length
    ∧ List.Forall₂ Found tables claims.columnEvals
    ∧ gkrVerify τ = some (0, claims.gkrPoint,
        claimsNum LinearSem.id claims.gkrPoint claims.gkrPoint.length logMemory lb
          (offsets sorted (2 ^ logMemory + 2 ^ lbPad)) tables claims,
        claimsDen LinearSem.id gamma betaEq claims.gkrPoint claims.gkrPoint.length logMemory lb
          lbPad (sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad),
            offsets sorted (2 ^ logMemory + 2 ^ lbPad)) beta bytecode tables claims)

set_option linter.overlappingInstances false in
/-- The GKR's checks and the sums `logupClaims` rebuilds, the two agreeing, are the LogUp
verifier's checks, whatever monad it runs in. -/
theorem logupOk_of {n : Type → Type} [Monad n] [Alternative n] {σ : Type} [RetMonad n σ]
    (next : ℕ → n (List EF)) (hnext : ∀ k s l s', RetMonad.ret (next k) s l s' → l.length = k)
    {gamma : EF} {beta betaEq : List EF} {logMemory : ℕ} {bytecode : List F}
    {tables : List (Table × ℕ)} (hshape : ∀ x ∈ tables, TableShape x.1) {τ : GkrTranscript}
    {gkrPoint : List EF} {claimNum claimDen : EF}
    (hverify : gkrVerify τ = some (0, gkrPoint, claimNum, claimDen))
    (hvars : τ.point.length + τ.layers.length
      = logupNVars logMemory (Nat.log2 bytecode.length - 4) tables)
    {s s' : σ} {claims : LogupClaims EF}
    (hclaims : RetMonad.ret (logupClaims next gamma beta betaEq logMemory bytecode tables gkrPoint)
      s (claims, claimNum, claimDen) s') :
    LogupOk gamma beta betaEq logMemory bytecode tables claims τ := by
  unfold LogupOk
  intro lb lbPad sorted
  obtain ⟨hpoint, hpn, hpd, _, hfound, hnumEq, hdenEq⟩ :=
    ret_logupClaims LinearSem.id gamma betaEq gkrPoint next hnext beta logMemory bytecode tables
      hshape hclaims
  subst hpoint
  have hlen : claims.gkrPoint.length = logupNVars logMemory lb tables := by
    rw [length_gkrVerify hverify, hvars]
  have hlay : layout logMemory lb tables
      = (sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad),
          offsets sorted (2 ^ logMemory + 2 ^ lbPad)) := by
    rw [layout, foldl_layoutStep, List.nil_append]
  rw [← hlen] at hnumEq hdenEq
  rw [show layout logMemory (Nat.log2 bytecode.length - 4) tables = _ from hlay]
    at hnumEq hdenEq
  refine ⟨hlen, hpn, hpd, hfound, ?_⟩
  have hn : claimNum = _ := hnumEq
  have hd : claimDen = _ := hdenEq
  rw [← hn, ← hd]
  exact hverify

variable {m : Type → Type} [Monad m] [MonadSupport m] (π : List F → m (List F))

/-- **What the LogUp verifier's code does.** If `verifyLogup` returns, it read a GKR transcript
whose checks pass with quotient zero, and the two claims the GKR hands on are the closed forms
of the evaluations read. -/
theorem ret_verifyLogup (hπ : PermWF π) {gamma : EF} {beta betaEq : List EF} {logMemory : ℕ}
    {bytecode : List F} {tables : List (Table × ℕ)} {s s' : State} {claims : LogupClaims EF}
    (h : Ret (verifyLogup π gamma beta betaEq logMemory bytecode tables) s claims s') (hs : WF s)
    (hshape : ∀ x ∈ tables, TableShape x.1) :
    let lb := Nat.log2 bytecode.length - 4
    let lbPad := max lb (((sortTablesByHeight tables).head?.map (·.2)).getD 0)
    let sorted := sortTablesByHeight tables
    claims.gkrPoint.length = logupNVars logMemory lb tables
      ∧ claims.precompileNums.length = tables.length
      ∧ claims.precompileDens.length = tables.length
      ∧ List.Forall₂ Found tables claims.columnEvals
      ∧ ∃ τ : GkrTranscript, gkrVerify τ = some (0, claims.gkrPoint,
          claimsNum LinearSem.id claims.gkrPoint claims.gkrPoint.length logMemory lb
            (offsets sorted (2 ^ logMemory + 2 ^ lbPad)) tables claims,
          claimsDen LinearSem.id gamma betaEq claims.gkrPoint claims.gkrPoint.length logMemory lb
            lbPad (sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad),
              offsets sorted (2 ^ logMemory + 2 ^ lbPad)) beta bytecode tables claims) := by
  intro lb lbPad sorted
  unfold verifyLogup at h
  simp only [ret_bind, ret_pure, ret_require] at h
  obtain ⟨⟨quotient, gkrPoint, claimNum, claimDen⟩, s₁, hgkr, _, _, ⟨hq, rfl⟩,
    ⟨claims', num, den⟩, s₂, hclaims, _, _, ⟨hcheck, rfl⟩, rfl, rfl⟩ := h
  have hq0 : quotient = 0 := by simpa using hq
  obtain ⟨hnum, hden⟩ : num = claimNum ∧ den = claimDen := by simpa using hcheck
  subst hnum hden hq0
  obtain ⟨hs₁, τ, hverify, _, hvars, _⟩ := ret_verifyGkrQuotient π hπ hgkr hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := logupOk_of (n := VerifierM m) (nextEFs π)
    (fun k s l s' hl => (ret_nextEFs π hπ hl).1) hshape hverify hvars hclaims
  exact ⟨h1, h2, h3, h4, τ, h5⟩

/-- **LogUp's fractions add up to the GKR's quotient**, the GKR's checks passing on the closed
forms of evaluations that are the witness's, and no challenge of it bad. -/
theorem fractions_sound {gamma : EF} {beta : List EF} {logMemory lb lbPad : ℕ} {bytecode : List F}
    {tables sorted : List (Table × ℕ)} {claims : LogupClaims EF} {W : Witness}
    {τ : GkrTranscript} {quotient : EF}
    (hverify : gkrVerify τ = some (quotient, claims.gkrPoint,
      claimsNum LinearSem.id claims.gkrPoint claims.gkrPoint.length logMemory lb
        (offsets sorted (2 ^ logMemory + 2 ^ lbPad)) tables claims,
      claimsDen LinearSem.id gamma (evalEq beta) claims.gkrPoint claims.gkrPoint.length logMemory
        lb lbPad (sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad),
          offsets sorted (2 ^ logMemory + 2 ^ lbPad)) beta bytecode tables claims))
    (hok : LayoutOk claims.gkrPoint W logMemory lb lbPad sorted) (hperm : sorted.Perm tables)
    (hbeta : beta.length = 4) (hbytecode : bytecode.length = 2 ^ (lb + 4))
    (htrue : ClaimsTrue LinearSem.id claims.gkrPoint W logMemory lb tables claims)
    (hfound : List.Forall₂ Found tables claims.columnEvals)
    (hav : τ.Avoids (allNums W logMemory lb lbPad claims.gkrPoint.length sorted,
      allDens gamma (evalEq beta) W logMemory lb lbPad claims.gkrPoint.length bytecode sorted)) :
    (∀ d ∈ allDens gamma (evalEq beta) W logMemory lb lbPad claims.gkrPoint.length bytecode
        sorted, d ≠ 0)
      ∧ fracSum (allNums W logMemory lb lbPad claims.gkrPoint.length sorted)
        (allDens gamma (evalEq beta) W logMemory lb lbPad claims.gkrPoint.length bytecode sorted)
        = quotient := by
  obtain ⟨enum, eden⟩ := claims_eq_fractions LinearSem.id gamma (evalEq beta) _ hok hperm beta
    hbeta rfl bytecode hbytecode htrue hfound
  exact gkr_sound (t := (_, _))
    (by rw [← length_gkrVerify hverify]; exact length_allNums _ hok)
    (by rw [← length_gkrVerify hverify]; exact length_allDens gamma _ _ hok bytecode)
    hverify hav enum eden

/-- **The LogUp verifier's code is sound.** `W` is the witness the evaluations handed on are true
of, its tables of the sizes the verifier takes them to have. -/
theorem verifyLogup_sound (hπ : PermWF π) {gamma : EF} {beta : List EF} {logMemory : ℕ}
    {bytecode : List F} {tables : List (Table × ℕ)} {s s' : State} {claims : LogupClaims EF}
    (h : Ret (verifyLogup π gamma beta (evalEq beta) logMemory bytecode tables) s claims s')
    (hs : WF s) (hshape : ∀ x ∈ tables, TableShape x.1) (W : Witness) (hbeta : beta.length = 4)
    (hbytecode : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    (hpad : max ((tables.map (·.2)).foldl max 0) (Nat.log2 bytecode.length - 4) ≤ logMemory)
    (hmem : W.memory.length = 2 ^ logMemory) (hacc : W.memoryAcc.length = 2 ^ logMemory)
    (hbacc : W.bytecodeAcc.length = 2 ^ (Nat.log2 bytecode.length - 4))
    (hnodup : (tables.map (·.1.name)).Nodup)
    (hgood : ∀ y ∈ tables, GoodTable claims.gkrPoint (W.table y.1.name) y)
    (htrue : ClaimsTrue LinearSem.id claims.gkrPoint W logMemory (Nat.log2 bytecode.length - 4)
      tables claims) :
    let lb := Nat.log2 bytecode.length - 4
    let lbPad := max lb (((sortTablesByHeight tables).head?.map (·.2)).getD 0)
    let nums := allNums W logMemory lb lbPad claims.gkrPoint.length (sortTablesByHeight tables)
    let dens := allDens gamma (evalEq beta) W logMemory lb lbPad claims.gkrPoint.length bytecode
      (sortTablesByHeight tables)
    claims.gkrPoint.length = logupNVars logMemory lb tables
      ∧ ∃ τ : GkrTranscript, (∃ num den, gkrVerify τ = some (0, claims.gkrPoint, num, den))
        ∧ (τ.Avoids (nums, dens) → (∀ d ∈ dens, d ≠ 0) ∧ fracSum nums dens = 0) := by
  intro lb lbPad nums dens
  obtain ⟨hlen, _, _, hfound, τ, hverify⟩ := ret_verifyLogup π hπ h hs hshape
  have hok := layoutOk_of _ hlen hpad hmem hacc hbacc hnodup hgood
  exact ⟨hlen, τ, ⟨_, _, hverify⟩, fun hav =>
    fractions_sound hverify hok (List.mergeSort_perm _ _) hbeta hbytecode htrue hfound hav⟩

end LeanVM.Logup
