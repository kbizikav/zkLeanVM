module

public import LeanVM.Fs.Verify
public import LeanVM.Fs.ReifyZk

@[expose] public section

/-!
# The verifier of a masked proof is a session's program

As `Verify.lean` for a proof that is not masked: the verification of a masked proof starts from
the session's seed (`ret_seed_zk`), and what follows is the program its code reads as
(`Reified.zkBody`), which opens roots it has committed.
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier

variable {m : Type → Type} [Monad m] [MonadSupport m] {π : List F → m (List F)} {E : Edges}

/-- The modes' observations and the public input, of a masked proof: the starting capacity is a
digest, and each observation is an edge of the log. -/
theorem ret_seedObs_zk_from_start (hπ : PermIn π E) {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = true) {publicInput : List F} (hpub : publicInput.length = 8)
    {iv c : List F} {steps : List Step} {e₁ : Edge} (hch : Chain E iv c steps e₁) {proof : Proof}
    {α : Type} {rest : VerifierM m α} {a : α} {s' : State}
    (h : Ret (if profile.any (·.zkWhir) = true then
        observeMany π zkWhirModeObservation >>= fun _ =>
          observeMany π zkPiopModeObservation >>= fun _ => observeMany π publicInput >>= fun _ => rest
      else observeMany π zkPiopModeObservation >>= fun _ => observeMany π publicInput >>= fun _ => rest)
      (State.start (dig e₁) proof) a s') :
    ∃ e σ, Chain E iv c ((seedObs profile publicInput).tail.reverse.map absStep ++
        (⟨.dig, true, (seedObs profile publicInput).headD []⟩ :: steps)) e ∧
      σ.sponge = e.2.toList ∧ σ.rateFresh = true ∧ ReadsAt proof.transcript σ ∧ σ.offset = 0 ∧
      Ret rest σ a s' := by
  by_cases hw : profile.any (·.zkWhir) = true
  · rw [ite_eq_left hw, ret_bind] at h
    obtain ⟨_, _, ho₁, h⟩ := h
    rw [ret_bind] at h
    obtain ⟨_, _, ho₂, h⟩ := h
    rw [ret_bind] at h
    obtain ⟨_, _, ho₃, h⟩ := h
    obtain ⟨ea, hea, hxa, rfl⟩ := ret_observe_start hπ (by decide) ho₁
    obtain ⟨eb, heb, hxb, rfl⟩ :=
      ret_observe_edge hπ (by decide) rfl (ret_observeMany_eight (by decide) ho₂)
    obtain ⟨ec, hec, hxc, rfl⟩ := ret_observe_edge hπ hpub rfl (ret_observeMany_eight hpub ho₃)
    refine ⟨ec, _, ?_, rfl, rfl, ⟨rfl, rfl⟩, rfl, h⟩
    have hobs : seedObs profile publicInput =
        [zkWhirModeObservation, zkPiopModeObservation, publicInput] := by
      simp [seedObs, hw, hzk]
    rw [hobs]
    exact .step (.step (.step hch hea hxa) heb hxb) hec hxc
  · rw [ite_eq_right hw, ret_bind] at h
    obtain ⟨_, _, ho₁, h⟩ := h
    rw [ret_bind] at h
    obtain ⟨_, _, ho₂, h⟩ := h
    obtain ⟨ea, hea, hxa, rfl⟩ := ret_observe_start hπ (by decide) ho₁
    obtain ⟨eb, heb, hxb, rfl⟩ := ret_observe_edge hπ hpub rfl (ret_observeMany_eight hpub ho₂)
    refine ⟨eb, _, ?_, rfl, rfl, ⟨rfl, rfl⟩, rfl, h⟩
    have hobs : seedObs profile publicInput = [zkPiopModeObservation, publicInput] := by
      simp [seedObs, hw, hzk]
    rw [hobs]
    exact .step (.step hch hea hxa) heb hxb

theorem ret_seedObs_zk (hπ : PermIn π E) {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = true) {publicInput : List F} (hpub : publicInput.length = 8)
    {iv c : List F} {steps : List Step} {e₁ : Edge} (hch : Chain E iv c steps e₁) {proof : Proof}
    {α : Type} {rest : VerifierM m α} {a : α} {s' : State}
    (h : Ret (if profile.any (·.zkWhir) = true then
        observeMany π zkWhirModeObservation >>= fun _ =>
          observeMany π zkPiopModeObservation >>= fun _ => observeMany π publicInput >>= fun _ => rest
      else observeMany π zkPiopModeObservation >>= fun _ => observeMany π publicInput >>= fun _ => rest)
      (State.start (dig e₁) proof) a s') :
    ∃ e σ, Chain E iv c ((seedObs profile publicInput).tail.reverse.map absStep ++
        (⟨.dig, true, (seedObs profile publicInput).headD []⟩ :: steps)) e ∧
      σ.sponge = e.2.toList ∧ σ.rateFresh = true ∧ ReadsAt proof.transcript σ ∧
      Ret rest σ a s' := by
  obtain ⟨e, σ, chain, sp, fresh, atProof, _, run⟩ := ret_seedObs_zk_from_start hπ hzk hpub hch h
  exact ⟨e, σ, chain, sp, fresh, atProof, run⟩

set_option maxHeartbeats 2000000 in
/-- **The verification of a masked proof starts from the session's seed**: a chain of the log,
and from its last edge the verification's body returns. -/
theorem ret_seed_zk_from_start (hπ : PermIn π E)
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = true) {bytecode publicInput : List F} {proof : Proof}
    {s s' : State} {u : Unit}
    (h : Ret (verifyExecutionM π whirConfig profile bytecode publicInput proof) s u s') :
    ∃ e σ, Chain E (seedIv (bytecode, publicInput)) (seedC (bytecode, publicInput))
        (seedSteps profile (bytecode, publicInput)) e ∧
      σ.sponge = e.2.toList ∧ σ.rateFresh = true ∧ ReadsAt proof.transcript σ ∧ σ.offset = 0 ∧
      Ret (zkBody π whirConfig profile bytecode publicInput) σ u s' := by
  unfold verifyExecutionM at h
  simp only [hzk, ↓reduceIte] at h
  rw [ret_bind] at h
  obtain ⟨_, _, -, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨_, _, hbc, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨_, _, hpub, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨bh, _, hhash, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨cap, _, hcomp, h⟩ := h
  rw [ret_require] at hbc hpub
  have hpub : publicInput.length = 8 := by simpa using hpub.1
  have hbc : bytecode.length = 2 ^ bytecode.length.log2 := by
    have := hbc.1
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  obtain ⟨-, c, rest, e₀, hck, hch₀, rfl⟩ := ret_spongeHash hπ (fun h8 =>
    chunks8_length_eq bytecode (by rwa [chunks8_total'] at h8)) hhash
  obtain ⟨-, e₁, he₁, hx₁, rfl⟩ := ret_compress hπ (rateOf_length _) (by decide) hcomp
  have hch₁ : Chain E (leafIv (chunks8 bytecode)) c
      (⟨.rateY, true, snarkDomainSep⟩ :: rest.reverse.map absStep) e₁ := .step hch₀ he₁ hx₁
  have hiv : seedIv (bytecode, publicInput) = leafIv (chunks8 bytecode) := by
    refine ite_eq_right fun h0 => ?_
    have h1 := congrArg (·.headD 0) h0
    simp only [leafIv, chunks8_total', List.headD_cons] at h1
    rw [hbc] at h1
    exact natToF_two_pow_ne _ h1
  have hc₀ : seedC (bytecode, publicInput) = c := by simp [seedC, hck]
  rw [hiv, hc₀]
  cases profile with
  | none => simp at hzk
  | some p =>
    simp only [] at h
    rw [ret_bind] at h
    obtain ⟨cap₂, _, hcomp₂, h⟩ := h
    obtain ⟨-, e₂, he₂, hx₂, rfl⟩ := ret_compress hπ (dig_length _) (by simp [Profile.encoding])
      hcomp₂
    rw [ret_bind] at h
    obtain ⟨_, _, hset, h⟩ := h
    rw [ret_set] at hset
    subst hset
    obtain ⟨e, σ, hch, hs, hf, hat, off, h⟩ := ret_seedObs_zk_from_start hπ hzk hpub
      (.step (st := ⟨.dig, true, p.encoding⟩) hch₁ he₂ hx₂) h
    refine ⟨e, σ, ?_, hs, hf, hat, off, by unfold zkBody zkArgument; simp only []; exact h⟩
    convert hch using 1
    simp [seedSteps, hck]

theorem ret_seed_zk (hπ : PermIn π E)
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = true) {bytecode publicInput : List F} {proof : Proof}
    {s s' : State} {u : Unit}
    (h : Ret (verifyExecutionM π whirConfig profile bytecode publicInput proof) s u s') :
    ∃ e σ, Chain E (seedIv (bytecode, publicInput)) (seedC (bytecode, publicInput))
        (seedSteps profile (bytecode, publicInput)) e ∧
      σ.sponge = e.2.toList ∧ σ.rateFresh = true ∧ ReadsAt proof.transcript σ ∧
      Ret (zkBody π whirConfig profile bytecode publicInput) σ u s' := by
  obtain ⟨e, σ, chain, sp, fresh, atProof, _, run⟩ := ret_seed_zk_from_start hπ hzk h
  exact ⟨e, σ, chain, sp, fresh, atProof, run⟩

/-- **The program of a session whose proof is masked**: the verification's body, as a tree. -/
def zkProg (whirConfigs : WhirConfigs) (profile : Option Profile) (s : Session) : VP Bool :=
  (zkBodyP whirConfigs profile s.1 s.2).bind fun _ => .ret true

/-- **The verifier accepting is the session's program accepting from the session's seed**, on a
permutation whose calls are edges of a log, for a masked proof. -/
theorem verifier_zk_from_start [LawfulMonad m] (hπ : PermIn π E) {whirConfigs : WhirConfigs}
    {profile : Option Profile} (hzk : profile.any (·.zkPiop) = true) {program : Program}
    {publicInput : List F} {proof : Proof}
    (h : MonadSupport.mayReturn (verifier π whirConfigs profile program publicInput proof) true) :
    ∃ e σ σ', Chain E (seedIv (program.bytecode, publicInput)) (seedC (program.bytecode, publicInput))
        (seedSteps profile (program.bytecode, publicInput)) e ∧
      σ.sponge = e.2.toList ∧ σ.rateFresh = true ∧ ReadsAt proof.transcript σ ∧ σ.offset = 0 ∧
      Ret ((zkProg whirConfigs profile (program.bytecode, publicInput)).run π) σ true σ' := by
  unfold verifier verifyExecution at h
  rw [MonadSupport.mayReturn_bind] at h
  obtain ⟨r, hr, hpure⟩ := h
  rw [MonadSupport.mayReturn_pure] at hpure
  obtain ⟨⟨u, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hpure.symm
  obtain ⟨e, σ, hch, hs, hf, hat, off, hb⟩ := ret_seed_zk_from_start hπ hzk hr
  refine ⟨e, σ, s', hch, hs, hf, hat, off, ?_⟩
  rw [zkProg, VP.run_bind, ← (Reified.zkBody whirConfigs profile _ _).run_eq, ret_bind]
  exact ⟨u, s', hb, by simp [VP.run, ret_pure]⟩

theorem verifier_zk [LawfulMonad m] (hπ : PermIn π E) {whirConfigs : WhirConfigs}
    {profile : Option Profile} (hzk : profile.any (·.zkPiop) = true) {program : Program}
    {publicInput : List F} {proof : Proof}
    (h : MonadSupport.mayReturn (verifier π whirConfigs profile program publicInput proof) true) :
    ∃ e σ σ', Chain E (seedIv (program.bytecode, publicInput)) (seedC (program.bytecode, publicInput))
        (seedSteps profile (program.bytecode, publicInput)) e ∧
      σ.sponge = e.2.toList ∧ σ.rateFresh = true ∧ ReadsAt proof.transcript σ ∧
      Ret ((zkProg whirConfigs profile (program.bytecode, publicInput)).run π) σ true σ' := by
  obtain ⟨e, σ, σ', chain, sp, fresh, atProof, _, run⟩ := verifier_zk_from_start hπ hzk h
  exact ⟨e, σ, σ', chain, sp, fresh, atProof, run⟩

/-- **The program of a session whose proof is masked opens roots it has committed.** -/
theorem zkProg_opens (whirConfigs : WhirConfigs) (profile : Option Profile) (s : Session)
    {h : List Ev} {root : List F} {lh i : ℕ} {pre : List F → Bool} {k : List F → VP Bool}
    {v : View} (hs : Start (zkProg whirConfigs profile s) ⟨h, .opening root lh i pre k, v⟩) :
    (wordOf h root).isSome := by
  refine opens_of_wp ?_ hs
  rw [zkProg, VP.wp_bind]
  exact VP.wp_mono (fun _ _ _ => trivial) _ _
    ((Reified.zkBody whirConfigs profile s.1 s.2).safe _ (by simp))

end LeanVM.Fs
