module

public import LeanVM.Fs.Reify
public import LeanVM.Fs.Experiment

@[expose] public section

/-!
# The verifier is a session's program

The verification starts its sponge from the bytecode's hash, the profile and the public input:
on a permutation whose calls are edges of a log, these are a chain of the log, the session's seed
(`ret_seed_plain`). What follows is the program the verification's code reads as
(`Reified.plainBody`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier

variable {m : Type → Type} [Monad m] [MonadSupport m] {π : List F → m (List F)} {E : Edges}

/-- The first observation: the starting capacity, a digest, then the chunk. -/
theorem ret_observe_start (hπ : PermIn π E) {l : List F} (hl : l.length = 8) {e₁ : Edge}
    {proof : Proof} {σ₁ : State} {u : Unit}
    (h : Ret (observeMany π l) (State.start (dig e₁) proof) u σ₁) :
    ∃ e ∈ E, e.1.toList = dig e₁ ++ l ∧
      σ₁ = { State.start (dig e₁) proof with sponge := e.2.toList, rateFresh := true } := by
  have h := ret_observeMany_eight hl h
  unfold observe at h
  simp only [ret_bind, ret_get, ret_liftM, ret_set] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, sponge, _, ⟨hsponge, rfl⟩, rfl⟩ := h
  have hcap : (State.start (dig e₁) proof).sponge.take capacity = dig e₁ :=
    List.take_left' (dig_length _)
  rw [hcap] at hsponge
  obtain ⟨e, he, hx, rfl⟩ := hπ _ _ hsponge (by simp [dig_length, hl])
  exact ⟨e, he, hx, rfl⟩

/-- The mode's observation, if any, and the public input: the starting capacity is a digest, and
each observation is an edge of the log. -/
theorem ret_seedObs (hπ : PermIn π E) {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = false) {publicInput : List F} (hpub : publicInput.length = 8)
    {iv c : List F} {steps : List Step} {e₁ : Edge} (hch : Chain E iv c steps e₁) {proof : Proof}
    {α : Type} {rest : VerifierM m α} {a : α} {s' : State}
    (h : Ret (if profile.any (·.zkWhir) = true then
        observeMany π zkWhirModeObservation >>= fun _ => observeMany π publicInput >>= fun _ => rest
      else observeMany π publicInput >>= fun _ => rest) (State.start (dig e₁) proof) a s') :
    ∃ e σ, Chain E iv c ((seedObs profile publicInput).tail.reverse.map absStep ++
        (⟨.dig, true, (seedObs profile publicInput).headD []⟩ :: steps)) e ∧
      σ.sponge = e.2.toList ∧ σ.rateFresh = true ∧ ReadsAt proof.transcript σ ∧ σ.offset = 0 ∧
      Ret rest σ a s' := by
  by_cases hw : profile.any (·.zkWhir) = true
  · rw [ite_eq_left hw, ret_bind] at h
    obtain ⟨_, _, ho₁, h⟩ := h
    rw [ret_bind] at h
    obtain ⟨_, _, ho₂, h⟩ := h
    obtain ⟨ea, hea, hxa, rfl⟩ := ret_observe_start hπ (by decide) ho₁
    obtain ⟨eb, heb, hxb, rfl⟩ := ret_observe_edge hπ hpub rfl (ret_observeMany_eight hpub ho₂)
    refine ⟨eb, _, ?_, rfl, rfl, ⟨rfl, rfl⟩, rfl, h⟩
    have hobs : seedObs profile publicInput = [zkWhirModeObservation, publicInput] := by
      simp [seedObs, hw, hzk]
    rw [hobs]
    exact .step (.step hch hea hxa) heb hxb
  · rw [ite_eq_right hw, ret_bind] at h
    obtain ⟨_, _, ho, h⟩ := h
    obtain ⟨ea, hea, hxa, rfl⟩ := ret_observe_start hπ hpub ho
    refine ⟨ea, _, ?_, rfl, rfl, ⟨rfl, rfl⟩, rfl, h⟩
    have hobs : seedObs profile publicInput = [publicInput] := by
      simp [seedObs, hw, hzk]
    rw [hobs]
    exact .step hch hea hxa

theorem chunks8_total' (xs : List F) : ((chunks8 xs).map List.length).foldl (· + ·) 0 = xs.length := by
  rw [← List.sum_eq_foldl, ← List.length_flatten, chunks8_flatten]

/-- A power of two is not zero in the field. -/
theorem natToF_two_pow_ne (k : ℕ) : natToF (2 ^ k) ≠ 0 := by
  intro h
  have h0 : 2 ^ k % P = 0 := congrArg Fin.val h
  have hP : Nat.Prime P := Fact.out
  have := Nat.le_of_dvd (by norm_num) (hP.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
  simp [P] at this

set_option maxHeartbeats 2000000 in
/-- **The verification of a proof that is not masked starts from the session's seed**: a chain of
the log, and from its last edge the verification's body returns. -/
theorem ret_seed_plain (hπ : PermIn π E)
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = false) {bytecode publicInput : List F} {proof : Proof}
    {s s' : State} {u : Unit}
    (h : Ret (verifyExecutionM π whirConfig profile bytecode publicInput proof) s u s') :
    ∃ e σ, Chain E (seedIv (bytecode, publicInput)) (seedC (bytecode, publicInput))
        (seedSteps profile (bytecode, publicInput)) e ∧
      σ.sponge = e.2.toList ∧ σ.rateFresh = true ∧ ReadsAt proof.transcript σ ∧ σ.offset = 0 ∧
      Ret (plainBody π whirConfig profile bytecode publicInput) σ u s' := by
  unfold verifyExecutionM at h
  simp only [hzk, Bool.false_eq_true, ↓reduceIte] at h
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
  | none =>
    simp only [] at h
    rw [ret_bind] at h
    obtain ⟨_, _, hset, h⟩ := h
    rw [ret_set] at hset
    subst hset
    obtain ⟨e, σ, hch, hs, hf, hat, off, h⟩ := ret_seedObs hπ hzk hpub hch₁ h
    refine ⟨e, σ, ?_, hs, hf, hat, off, by unfold plainBody; simp only []; exact h⟩
    convert hch using 1
    simp [seedSteps, hck]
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
    obtain ⟨e, σ, hch, hs, hf, hat, off, h⟩ := ret_seedObs hπ hzk hpub
      (.step (st := ⟨.dig, true, p.encoding⟩) hch₁ he₂ hx₂) h
    refine ⟨e, σ, ?_, hs, hf, hat, off, by unfold plainBody; simp only []; exact h⟩
    convert hch using 1
    simp [seedSteps, hck]

/-- **The program of a session whose proof is not masked**: the verification's body, as a tree. -/
def plainProg (whirConfigs : WhirConfigs) (profile : Option Profile) (s : Session) :
    VP Bool :=
  (plainBodyP whirConfigs profile s.1 s.2).bind fun _ => .ret true

/-- **The verifier accepting is the session's program accepting from the session's seed**, on a
permutation whose calls are edges of a log, for a proof that is not masked. -/
theorem verifier_plain [LawfulMonad m] (hπ : PermIn π E) {whirConfigs : WhirConfigs}
    {profile : Option Profile} (hzk : profile.any (·.zkPiop) = false) {program : Program}
    {publicInput : List F} {proof : Proof}
    (h : MonadSupport.mayReturn (verifier π whirConfigs profile program publicInput proof) true) :
    ∃ e σ σ', Chain E (seedIv (program.bytecode, publicInput)) (seedC (program.bytecode, publicInput))
        (seedSteps profile (program.bytecode, publicInput)) e ∧
      σ.sponge = e.2.toList ∧ σ.rateFresh = true ∧ ReadsAt proof.transcript σ ∧ σ.offset = 0 ∧
      Ret ((plainProg whirConfigs profile (program.bytecode, publicInput)).run π) σ true σ' := by
  unfold verifier verifyExecution at h
  rw [MonadSupport.mayReturn_bind] at h
  obtain ⟨r, hr, hpure⟩ := h
  rw [MonadSupport.mayReturn_pure] at hpure
  obtain ⟨⟨u, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hpure.symm
  obtain ⟨e, σ, hch, hs, hf, hat, off, hb⟩ := ret_seed_plain hπ hzk hr
  refine ⟨e, σ, s', hch, hs, hf, hat, off, ?_⟩
  rw [plainProg, VP.run_bind, ← (Reified.plainBody whirConfigs profile _ _).run_eq, ret_bind]
  exact ⟨u, s', hb, by simp [VP.run, ret_pure]⟩

/-! ## The program opens roots it has committed -/

/-- The roots a history commits. -/
def committed (h : List Ev) : Roots := fun r => (wordOf h r).isSome

theorem committed_nil : committed [] = fun _ => False := by
  funext r
  simp [committed, wordOf]

theorem committed_read (h : List Ev) (values : List F) :
    committed (h ++ [Ev.read values]) = committed h := by
  funext r
  simp [committed, wordOf, List.findSome?_append]

theorem committed_look (h : List Ev) (v : View) : committed (look h v) = committed h := by
  unfold look
  split
  · rfl
  · funext r
    simp [committed, wordOf, List.findSome?_append]

theorem committed_commit (h : List Ev) (root : List F) (word : Word) :
    committed (h ++ [Ev.commit root word]) = fun r => committed h r ∨ r = root := by
  funext r
  by_cases hr : root = r
  · subst hr
    simp [committed, wordOf, List.findSome?_append]
  · simp [committed, wordOf, List.findSome?_append, hr, Ne.symm hr]

/-- **A program that opens committed roots alone does so on every run**: at each configuration
of a run, the rest of the program opens roots committed by then. -/
theorem wp_reach {c₀ c : Config} (hr : Reach c₀ c)
    (h0 : c₀.prog.wp (fun _ _ => True) (committed c₀.history)) :
    c.prog.wp (fun _ _ => True) (committed c.history) := by
  induction hr with
  | start => exact h0
  | absorb _ r ih => exact ih
  | sample _ _ ih => rw [committed_look]; exact ih _
  | peek _ ih => rw [committed_look]; exact ih _
  | readNone _ ih => exact ih _
  | read _ values _ r ih => rw [committed_read]; exact ih _
  | commit _ root _ word r ih => rw [committed_commit]; exact ih _
  | opening _ _ _ ih => exact ih.2 _
  | consumed _ ih => exact ih

/-- A program that opens committed roots alone opens, on a run, a root its history commits. -/
theorem opens_of_wp {p : VP Bool} (hp : p.wp (fun _ _ => True) fun _ => False) {h : List Ev}
    {root : List F} {lh i : ℕ} {pre : List F → Bool} {k : List F → VP Bool} {v : View}
    (hs : Start p ⟨h, .opening root lh i pre k, v⟩) : (wordOf h root).isSome := by
  obtain ⟨r, hr⟩ := hs
  exact (wp_reach hr (by rw [committed_nil]; exact hp)).1

/-- **The program of a session whose proof is not masked opens roots it has committed.** -/
theorem plainProg_opens (whirConfigs : WhirConfigs) (profile : Option Profile) (s : Session)
    {h : List Ev} {root : List F} {lh i : ℕ} {pre : List F → Bool} {k : List F → VP Bool}
    {v : View} (hs : Start (plainProg whirConfigs profile s) ⟨h, .opening root lh i pre k, v⟩) :
    (wordOf h root).isSome := by
  refine opens_of_wp ?_ hs
  rw [plainProg, VP.wp_bind]
  exact VP.wp_mono (fun _ _ _ => trivial) _ _
    ((Reified.plainBody whirConfigs profile s.1 s.2).safe _ (by simp))

end LeanVM.Fs
