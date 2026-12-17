module

public import ZkLeanVM.Chain.Permutation
public import ZkLeanVM.Fs.Size

@[expose] public section

/-!
# Supporting a fixed verifier run in the lazy model

The two reified verifier bodies work in both monads. It suffices to
simulate the common transcript instructions, Merkle paths and prefix.
The simulated run is used only for its size and its recorded answers.
-/

namespace ZkLeanVM.Chain.Fixed

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM.Fs

variable {α β γ : Type}

private def Sim (x : VerifierM Comp α) (y : VerifierM Id α) : Prop :=
  ∀ s E, Fixed E → ∃ E', Fixed E' ∧ Runs (x.run s).run E (y.run s).run E'

private theorem bind {x : VerifierM Comp α} {y : VerifierM Id α}
    {f : α → VerifierM Comp β} {g : α → VerifierM Id β}
    (h : Sim x y) (k : ∀ a, Sim (f a) (g a)) : Sim (x >>= f) (y >>= g) := by
  intro s E he
  obtain ⟨E', he', hx⟩ := h s E he
  simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
  cases r : (y.run s).run with
  | none =>
    exact ⟨E', he', (runs_bind _ _ _ _ _).mpr
      ⟨none, E', r ▸ hx, (runs_pure _ _ _ _).mpr ⟨rfl, rfl⟩⟩⟩
  | some p =>
    obtain ⟨H, hh, hf⟩ := k p.1 p.2 E' he'
    exact ⟨H, hh, (runs_bind _ _ _ _ _).mpr ⟨some p, E', r ▸ hx, hf⟩⟩

private theorem quiet {x : VerifierM Comp α} {y : VerifierM Id α}
    (h : ∀ s, (x.run s).run = pure (y.run s).run) : Sim x y := by
  intro s E he
  refine ⟨E, he, ?_⟩
  rw [h]
  exact (runs_pure _ _ _ _).mpr ⟨rfl, rfl⟩

private theorem fail : Sim (failure : VerifierM Comp α) failure :=
  quiet (fun _ => by simp only [StateT.run_failure, OptionT.run_failure]; rfl)

private theorem check (b : Bool) : Sim (require b) (require b) := by
  unfold require
  split
  · exact quiet (fun _ => rfl)
  · exact fail

private theorem call (xs : List F) :
    Sim (liftM (oraclePermutation xs)) (liftM (m := Id) (Poseidon.permute xs)) := by
  intro s E he
  obtain ⟨H, hh, ho⟩ := he.oracle xs
  refine ⟨H, hh, ?_⟩
  change Runs (oraclePermutation xs >>= fun y => pure (some (y, s))) E
    (some (Poseidon.permute xs, s)) H
  exact (runs_bind _ _ _ _ _).mpr ⟨_, H, ho, (runs_pure _ _ _ _).mpr ⟨rfl, rfl⟩⟩

private theorem fold {f : α → γ → VerifierM Comp α} {g : α → γ → VerifierM Id α}
    (h : ∀ a c, Sim (f a c) (g a c)) (l : List γ) (a : α) :
    Sim (l.foldlM f a) (l.foldlM g a) := by
  induction l generalizing a with
  | nil => exact quiet (fun _ => rfl)
  | cons c l ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact bind (h _ _) ih

private theorem hash (chunks : List (List F)) :
    Sim (spongeHash oraclePermutation chunks) (spongeHash (m := Id) Poseidon.permute chunks) := by
  unfold spongeHash
  exact bind (check _) fun _ => bind (fold (fun _ _ => call _) _ _) fun _ => quiet (fun _ => rfl)

private theorem compress_pair (a b : List F) :
    Sim (compress oraclePermutation a b) (compress (m := Id) Poseidon.permute a b) := by
  unfold compress
  exact bind (call _) fun _ => quiet (fun _ => rfl)

private theorem path (root : List F) (n i : ℕ) (o : MerkleOpening) :
    Sim (merkleVerifyPath oraclePermutation root n i o)
      (merkleVerifyPath (m := Id) Poseidon.permute root n i o) := by
  unfold merkleVerifyPath
  refine bind (check _) fun _ => bind (check _) fun _ => bind (hash _) fun _ =>
    bind (fold ?_ _ _) fun _ => check _
  rintro ⟨v, k⟩ w
  dsimp only
  split <;> exact bind (compress_pair _ _) fun _ => quiet (fun _ => rfl)

private theorem absorb (xs : List F) :
    Sim (observe oraclePermutation xs) (observe (m := Id) Poseidon.permute xs) := by
  unfold observe
  exact bind (quiet (fun _ => rfl)) fun _ => bind (call _) fun _ => quiet (fun _ => rfl)

private theorem many (xs : List F) :
    Sim (observeMany oraclePermutation xs) (observeMany (m := Id) Poseidon.permute xs) := by
  conv => lhs; rw [observeMany]
  conv => rhs; rw [observeMany]
  split
  · split
    · exact quiet (fun _ => rfl)
    · exact absorb _
  · exact bind (absorb _) fun _ => many (xs.drop rate)
termination_by xs.length
decreasing_by simp [rate] at *; omega

private theorem padded (n : ℕ) :
    Sim (readPadded oraclePermutation n) (readPadded (m := Id) Poseidon.permute n) := by
  unfold readPadded
  exact bind (quiet (fun _ => rfl)) fun _ => bind (check _) fun _ => bind (check _) fun _ =>
    bind (quiet (fun _ => rfl)) fun _ => bind (many _) fun _ => quiet (fun _ => rfl)

private theorem next : Sim nextMerkleOpening nextMerkleOpening := by
  unfold nextMerkleOpening
  refine bind (quiet (fun _ => rfl)) fun s => ?_
  cases s.openings
  · exact fail
  · exact bind (quiet (fun _ => rfl)) fun _ => quiet (fun _ => rfl)

private theorem sample : Sim sampleRate sampleRate := by
  unfold sampleRate
  exact bind (quiet (fun _ => rfl)) fun _ => bind (check _) fun _ =>
    bind (quiet (fun _ => rfl)) fun _ => quiet (fun _ => rfl)

private theorem program (p : VP α) :
    Sim (p.run oraclePermutation) (p.run (m := Id) Poseidon.permute) := by
  induction p with
  | ret => exact quiet (fun _ => rfl)
  | fail => exact fail
  | absorb _ _ ih => exact bind (absorb _) fun _ => ih
  | sample _ ih => exact bind sample ih
  | peek _ ih => exact bind (quiet (fun _ => rfl)) fun _ => ih _
  | read _ _ ih => exact bind (padded _) ih
  | commit _ ih => exact bind (padded _) ih
  | opening _ _ _ _ _ ih =>
    exact bind next fun _ => bind (check _) fun _ => bind (path _ _ _ _) fun _ => ih _
  | consumed _ ih =>
    have hc : Sim fullyConsumed fullyConsumed := by
      unfold fullyConsumed
      exact bind (quiet (fun _ => rfl)) fun _ => check _
    exact bind hc fun _ => ih

set_option maxHeartbeats 2000000 in
private theorem execution (cfg : WhirConfigs) (p : Profile)
    (code x : List F) (proof : Proof) :
    Sim (verifyExecutionM oraclePermutation cfg (some p) code x proof)
      (verifyExecutionM (m := Id) Poseidon.permute cfg (some p) code x proof) := by
  have plain : Sim (plainBody oraclePermutation cfg (some p) code x)
      (plainBody (m := Id) Poseidon.permute cfg (some p) code x) := by
    have h := Reified.plainBody cfg (some p) code x
    rw [h.run_eq Comp oraclePermutation, h.run_eq Id Poseidon.permute]
    exact program _
  have masked : Sim (zkBody oraclePermutation cfg (some p) code x)
      (zkBody (m := Id) Poseidon.permute cfg (some p) code x) := by
    have h := Reified.zkBody cfg (some p) code x
    rw [h.run_eq Comp oraclePermutation, h.run_eq Id Poseidon.permute]
    exact program _
  cases hz : (some p).any (·.zkPiop) <;> cases hw : (some p).any (·.zkWhir)
  all_goals
    simp only [verifyExecutionM, hz, hw, Bool.false_eq_true, ↓reduceIte]
    refine bind (check _) fun _ => bind (check _) fun _ => bind (check _) fun _ =>
      bind (hash _) fun _ => bind (compress_pair _ _) fun _ =>
      bind (compress_pair _ _) fun _ => bind (quiet (fun _ => rfl)) fun _ => ?_
    repeat refine bind (many _) fun _ => ?_
  · unfold plainBody at plain
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at plain
    exact plain
  · unfold plainBody at plain
    simp only [hw, ↓reduceIte] at plain
    exact plain
  · unfold zkBody at masked
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at masked
    exact masked
  · unfold zkBody at masked
    simp only [hw, ↓reduceIte] at masked
    exact masked

/-- A proof accepted by the concrete verifier admits a supporting
permutation log. No lower bound on the log's probability is used. -/
theorem verifier_run {cfg : WhirConfigs} {p : Profile} {P : Program} {x : List F} {proof : Proof}
    (ha : verifier (m := Id) Poseidon.permute cfg (some p) P x proof = true) :
    ∃ E, Fixed E ∧ Runs (verifier oraclePermutation cfg (some p) P x proof) [] true E := by
  obtain ⟨E, he, h⟩ := execution cfg p P.bytecode x proof (State.start [] proof) [] (by simp [Fixed])
  unfold verifier verifyExecution
  exact ⟨E, he, (runs_bind _ _ _ _ _).mpr ⟨_, E, h, (runs_pure _ _ _ _).mpr ⟨ha.symm, rfl⟩⟩⟩

end ZkLeanVM.Chain.Fixed
