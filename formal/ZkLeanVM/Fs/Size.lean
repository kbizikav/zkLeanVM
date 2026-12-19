module

public import ZkLeanVM.Fs.CostZk
public import ZkLeanVM.Fs.Zk

@[expose] public section

/-!
# What an accepting verifier spends

The two sizes the random-permutation bound takes: an accepting verifier makes at most
`verifierCalls CW` calls of the permutation, and the proof it accepts is at most
`8 (proofChunks CW)` elements long (`verifier_size`). Both are read off the verifier's code
(`Cost.lean`): a bound `CW` of the calls of an opening over the table of configurations
(`openCalls`) is all that is asked. With them, `knowledge_soundness`.
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier

/-- Calls of an opening, hidden or not, with its commitment's samples. -/
def openCalls (cfg : WhirConfig) : ℕ :=
  1 + oodCalls cfg.commitmentOodSamples + max (whirCalls cfg) (zkWhirCalls cfg)

/-- Elements the buses of every table read, at most. -/
def busReadsAll : ℕ := 3 + (tables.map busReads).sum

theorem logupReads_zip : ∀ (ts : List Table) (l : List ℕ),
    ((ts.zip l).map fun x => busReads x.1).sum ≤ (ts.map busReads).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | t :: ts, _ :: l => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (logupReads_zip ts l) _

theorem gkrCalls_mono {a b : ℕ} (h : a ≤ b) : gkrCalls a ≤ gkrCalls b :=
  Nat.add_le_add_left (Nat.mul_le_mul h (by omega)) 43

attribute [local irreducible] VP.bind VP.costs requireP

/-- One step of a body: what is next spends what the cost rules say. -/
local macro "cstep" : tactic =>
  `(tactic| ((with_reducible apply (newGoals := .nonDependentOnly) closes_bind) <;> [spends; skip]))

/-- Calls of the body of a proof that is not masked, its opening apart. -/
def plainCalls : ℕ :=
  5 + gkrCalls 30 + busReadsAll + 26 * ((5 * (airDeg + 1) + 7) / 8 + 2)
    + (tables.map fun t => (5 * (t.nColumns + t.nShift) + 7) / 8).sum

set_option maxRecDepth 8000 in
theorem closes_plainBodyP (whirConfigs : WhirConfigs) (profile : Option Profile)
    (bytecode publicInput : List F) (CW : ℕ)
    (hW : ∀ a b cfg, whirConfigs a b = some cfg → openCalls cfg ≤ CW) :
    Closes (plainBodyP whirConfigs profile bytecode publicInput) (plainCalls + CW) := by
  unfold plainBodyP
  dsimp only
  apply (newGoals := .nonDependentOnly) Closes.le
  · apply (newGoals := .nonDependentOnly) closes_bind (spends_readPaddedP _)
    intro dims hd
    obtain ⟨d0, d1, a, b, c, rfl⟩ : ∃ d0 d1 a b c, dims = [d0, d1, a, b, c] := by
      match dims, hd with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    cstep; intro _ _
    cstep; intro _ hlm
    cstep; intro _ hbls
    cstep; intro _ hmax
    cstep; intro _ hheights
    cstep; intro _ _
    split
    · next cfg hcfg =>
      cstep; intro _ _
      cstep; intro _ _
      cstep; intro _ _
      -- the sizes
      have hopen := hW _ _ cfg hcfg
      unfold openCalls at hopen
      have e1 : executionTable.maxLogHeight = 26 := rfl
      have e2 : extensionTable.maxLogHeight = 22 := rfl
      have e3 : poseidonTable.maxLogHeight = 22 := rfl
      have hh : ((decide (8 ≤ a.val) && decide (a.val ≤ executionTable.maxLogHeight))
          && ((decide (8 ≤ b.val) && decide (b.val ≤ extensionTable.maxLogHeight))
            && ((decide (8 ≤ c.val) && decide (c.val ≤ poseidonTable.maxLogHeight)) && true)))
          = true := hheights
      simp only [e1, e2, e3, Bool.and_eq_true, decide_eq_true_eq, and_true] at hh
      have hlm' : 16 ≤ d1.val ∧ d1.val ≤ 26 := by
        have : (decide (16 ≤ d1.val) && decide (d1.val ≤ 26)) = true := hlm
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
      have hlb : Nat.log2 bytecode.length - 4 ≤ 22 := by
        have : (decide (8 ≤ Nat.log2 bytecode.length - 4)
            && decide (Nat.log2 bytecode.length - 4 ≤ 22)) = true := hbls
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.2
      have hcn := candN_le bytecode d1.val a.val b.val c.val hlm'.2 hh.1.2 hh.2.1.2 hh.2.2.2 hlb
      have htall : ((Vm.wh3 a.val b.val c.val).map (·.2)).foldl max 0 ≤ 26 := by
        have : max (((Vm.wh3 a.val b.val c.val).map (·.2)).foldl max 0)
            (Nat.log2 bytecode.length - 4) ≤ d1.val := of_decide_eq_true hmax
        omega
      -- The same row pays for parsing the commitment and opening it.
      let opening := max (whirCalls cfg) (zkWhirCalls cfg)
      apply (newGoals := .nonDependentOnly) Closes.le (B := plainCalls - 1 + CW)
      · -- the commitment
        apply (newGoals := .nonDependentOnly) closes_bind
          (B₁ := 1 + oodCalls cfg.commitmentOodSamples) ((spends_parseP _ _).le (by
            have h0 : oodCalls 0 = 0 := rfl
            split <;> omega))
        intro commitment _
        cstep; intro gamma _
        cstep; intro _ _
        cstep; intro beta _
        -- the buses
        apply (newGoals := .nonDependentOnly) closes_bind (B₁ := gkrCalls 30 + busReadsAll)
          ((spends_verifyLogupP _ _ _ _ _ _).le
            (Nat.add_le_add (gkrCalls_mono hcn) (show logupReads (Vm.wh3 a.val b.val c.val) ≤ busReadsAll
              from Nat.add_le_add_left (logupReads_zip tables [a.val, b.val, c.val]) 3)))
        intro claims _
        cstep; intro alpha _
        -- the constraints
        apply (newGoals := .nonDependentOnly) closes_bind
          (B₁ := 26 * ((5 * (airDeg + 1) + 7) / 8 + 2))
          ((spends_verifySumcheckP _ _ _ _).le (Nat.mul_le_mul_right _ htall))
        intro sc _
        refine closes_bind_le (B₂ := 1 + opening) (spends_forIn (n := VP) _
          (fun t : Table => (5 * (t.nColumns + t.nShift) + 7) / 8) (fun _ => True) _ _ trivial
          fun t _ r _ => by costed; exact (Nat.add_zero _).le) (fun colEvals _ => ?_) (Nat.le_refl _)
        refine closes_bind_le (B₁ := 0) (B₂ := 1 + opening) (spends_requireP _) (fun _ _ => ?_)
          (Nat.le_of_eq (Nat.zero_add _))
        refine closes_bind_le (B₂ := opening) (spends_sampleEFsP 3) (fun pm _ => ?_) (by omega)
        -- the opening
        split
        · exact closes_bind_le (B₂ := 0)
            ((spends_verifyZkWhirP _ _ _ _).le (show zkWhirCalls cfg ≤ opening from le_max_right _ _))
            (fun _ _ => closes_fullyConsumedP) (Nat.le_refl _)
        · exact closes_bind_le (B₂ := 0)
            ((spends_verifyWhirP _ _ _).le (show whirCalls cfg ≤ opening from le_max_left _ _))
            (fun _ _ => closes_fullyConsumedP) (Nat.le_refl _)
      · simp only [plainCalls, opening, ← Nat.add_assoc, Nat.zero_add]
        omega
    · exact closes_failure _
  · have : tables.length = 3 := rfl
    unfold plainCalls
    simp only [← Nat.add_assoc, Nat.zero_add]
    omega

theorem gkrZkCalls_mono {a b : ℕ} (h : a ≤ b) : gkrZkCalls a ≤ gkrZkCalls b :=
  Nat.add_le_add_left (Nat.mul_le_mul h (by omega)) 63

/-- Calls of the argument of a masked proof. -/
def zkArgCalls : ℕ :=
  gkrZkCalls 30 + busReadsAll + zkSumcheckCalls 26 airDeg + lineCalls airCols (airDeg - 1) + 2

theorem zkArgumentCalls_le {n t : ℕ} (hn : n ≤ 30) (ht : t ≤ 26) (l : List ℕ) :
    zkArgumentCalls n t (tables.zip l) ≤ zkArgCalls := by
  unfold zkArgumentCalls zkArgCalls
  have h1 := gkrZkCalls_mono hn
  have h2 : logupReads (tables.zip l) ≤ busReadsAll :=
    Nat.add_le_add_left (logupReads_zip tables l) 3
  have h3 : zkSumcheckCalls t airDeg ≤ zkSumcheckCalls 26 airDeg :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 2
  omega

/-- Calls of the body of a masked proof, its opening apart. -/
def zkCalls : ℕ := 6 + zkArgCalls

set_option maxRecDepth 8000 in
theorem closes_zkBodyP (whirConfigs : WhirConfigs) (profile : Option Profile)
    (bytecode publicInput : List F) (CW : ℕ)
    (hW : ∀ a b cfg, whirConfigs a b = some cfg → openCalls cfg ≤ CW) :
    Closes (zkBodyP whirConfigs profile bytecode publicInput) (zkCalls + CW) := by
  unfold zkBodyP
  dsimp only
  apply (newGoals := .nonDependentOnly) Closes.le
  · apply (newGoals := .nonDependentOnly) closes_bind (spends_readPaddedP _)
    intro dims hd
    obtain ⟨d0, d1, a, b, c, rfl⟩ : ∃ d0 d1 a b c, dims = [d0, d1, a, b, c] := by
      match dims, hd with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    cstep; intro _ _
    cstep; intro _ hlm
    cstep; intro _ hbls
    cstep; intro _ hmax
    cstep; intro _ hheights
    cstep; intro _ _
    split
    · next cfg hcfg =>
      cstep; intro _ _
      cstep; intro _ _
      cstep; intro _ _
      -- the sizes
      have hopen := hW _ _ cfg hcfg
      unfold openCalls at hopen
      have e1 : executionTable.maxLogHeight = 26 := rfl
      have e2 : extensionTable.maxLogHeight = 22 := rfl
      have e3 : poseidonTable.maxLogHeight = 22 := rfl
      have hh : ((decide (8 ≤ a.val) && decide (a.val ≤ executionTable.maxLogHeight))
          && ((decide (8 ≤ b.val) && decide (b.val ≤ extensionTable.maxLogHeight))
            && ((decide (8 ≤ c.val) && decide (c.val ≤ poseidonTable.maxLogHeight)) && true)))
          = true := hheights
      simp only [e1, e2, e3, Bool.and_eq_true, decide_eq_true_eq, and_true] at hh
      have hlm' : 16 ≤ d1.val ∧ d1.val ≤ 26 := by
        have : (decide (16 ≤ d1.val) && decide (d1.val ≤ 26)) = true := hlm
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
      have hlb : Nat.log2 bytecode.length - 4 ≤ 22 := by
        have : (decide (8 ≤ Nat.log2 bytecode.length - 4)
            && decide (Nat.log2 bytecode.length - 4 ≤ 22)) = true := hbls
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.2
      have hcn := candN_le bytecode d1.val a.val b.val c.val hlm'.2 hh.1.2 hh.2.1.2 hh.2.2.2 hlb
      have htall : ((Vm.wh3 a.val b.val c.val).map (·.2)).foldl max 0 ≤ 26 := by
        have : max (((Vm.wh3 a.val b.val c.val).map (·.2)).foldl max 0)
            (Nat.log2 bytecode.length - 4) ≤ d1.val := of_decide_eq_true hmax
        omega
      -- The same row pays for parsing the commitment and opening it.
      let opening := max (whirCalls cfg) (zkWhirCalls cfg)
      apply (newGoals := .nonDependentOnly) Closes.le (B := zkCalls - 1 + CW)
      · -- the commitment
        apply (newGoals := .nonDependentOnly) closes_bind
          (B₁ := 1 + oodCalls cfg.commitmentOodSamples) ((spends_parseP _ _).le (by
            have h0 : oodCalls 0 = 0 := rfl
            split <;> omega))
        intro commitment _
        cstep; intro padZeta _
        cstep; intro _ _
        cstep; intro gamma _
        cstep; intro _ _
        cstep; intro beta _
        -- the argument
        apply (newGoals := .nonDependentOnly) closes_bind (B₁ := zkArgCalls)
          ((spends_run (spends_zkArgumentP _ _ _ _ _ _ _ _) _).le
            (zkArgumentCalls_le hcn htall [a.val, b.val, c.val]))
        intro arg _
        -- the opening
        exact closes_bind_le (B₂ := 0)
          ((spends_verifyZkWhirP _ _ _ _).le (show zkWhirCalls cfg ≤ opening from le_max_right _ _))
          (fun _ _ => closes_fullyConsumedP) (Nat.le_refl _)
      · have : zkPadVars = 3 := rfl
        simp only [zkCalls, opening, ← Nat.add_assoc, Nat.zero_add, Nat.add_zero]
        omega
    · exact closes_failure _
  · have : tables.length = 3 := rfl
    unfold zkCalls
    simp only [← Nat.add_assoc, Nat.zero_add]
    omega
/-! ## The seed -/

/-- An observation of 8 elements is a call, and leaves the proof where it is. -/
theorem runsV_observe8 {α : Type} {l : List F} (hl : l.length = 8) {f : Unit → VerifierM Comp α}
    {σ₀ s' : State} {E₀ E₁ : Edges} {a : α}
    (h : RunsV (observeMany oraclePermutation l >>= f) σ₀ E₀ a s' E₁) :
    ∃ σ E', E'.length ≤ E₀.length + 1 ∧ σ.transcript = σ₀.transcript ∧ σ.offset = σ₀.offset ∧
      RunsV (f ()) σ E' a s' E₁ := by
  obtain ⟨u, σ, E', h1, h2⟩ := runsV_bind h
  have hlen := runsV_len (costV_observeMany 8 l hl.le) h1
  rw [hl] at hlen
  obtain ⟨ht, ho⟩ := letI := supportIn E'; ret_observeMany_src 8 hl.le (runsV_ret h1)
  exact ⟨σ, E', hlen, ht, ho, h2⟩

/-- The mode's observation, if any, and the public input, of a proof that is not masked. -/
theorem runsV_seedObs {profile : Option Profile} {publicInput : List F}
    (hpub : publicInput.length = 8) {α : Type} {rest : VerifierM Comp α} {σ₀ s' : State}
    {E₀ E₁ : Edges} {a : α}
    (h : RunsV (if profile.any (·.zkWhir) = true then
        observeMany oraclePermutation zkWhirModeObservation >>= fun _ =>
          observeMany oraclePermutation publicInput >>= fun _ => rest
      else observeMany oraclePermutation publicInput >>= fun _ => rest) σ₀ E₀ a s' E₁) :
    ∃ σ E', E'.length ≤ E₀.length + 2 ∧ σ.transcript = σ₀.transcript ∧ σ.offset = σ₀.offset ∧
      RunsV rest σ E' a s' E₁ := by
  by_cases hw : profile.any (·.zkWhir) = true
  · rw [ite_eq_left hw] at h
    obtain ⟨σ₁, Ea, la, hta, hoa, h⟩ := runsV_observe8 (by decide) h
    obtain ⟨σ, E', lb, htb, hob, h⟩ := runsV_observe8 hpub h
    exact ⟨σ, E', by omega, htb.trans hta, hob.trans hoa, h⟩
  · rw [ite_eq_right hw] at h
    obtain ⟨σ, E', lb, htb, hob, h⟩ := runsV_observe8 hpub h
    exact ⟨σ, E', by omega, htb, hob, h⟩

/-- The modes' observations and the public input, of a masked proof. -/
theorem runsV_seedObs_zk {profile : Option Profile} {publicInput : List F}
    (hpub : publicInput.length = 8) {α : Type} {rest : VerifierM Comp α} {σ₀ s' : State}
    {E₀ E₁ : Edges} {a : α}
    (h : RunsV (if profile.any (·.zkWhir) = true then
        observeMany oraclePermutation zkWhirModeObservation >>= fun _ =>
          observeMany oraclePermutation zkPiopModeObservation >>= fun _ =>
            observeMany oraclePermutation publicInput >>= fun _ => rest
      else observeMany oraclePermutation zkPiopModeObservation >>= fun _ =>
        observeMany oraclePermutation publicInput >>= fun _ => rest) σ₀ E₀ a s' E₁) :
    ∃ σ E', E'.length ≤ E₀.length + 3 ∧ σ.transcript = σ₀.transcript ∧ σ.offset = σ₀.offset ∧
      RunsV rest σ E' a s' E₁ := by
  by_cases hw : profile.any (·.zkWhir) = true
  · rw [ite_eq_left hw] at h
    obtain ⟨σ₁, Ea, la, hta, hoa, h⟩ := runsV_observe8 (by decide) h
    obtain ⟨σ₂, Eb, lb, htb, hob, h⟩ := runsV_observe8 (by decide) h
    obtain ⟨σ, E', lc, htc, hoc, h⟩ := runsV_observe8 hpub h
    exact ⟨σ, E', by omega, htc.trans (htb.trans hta), hoc.trans (hob.trans hoa), h⟩
  · rw [ite_eq_right hw] at h
    obtain ⟨σ₂, Eb, lb, htb, hob, h⟩ := runsV_observe8 (by decide) h
    obtain ⟨σ, E', lc, htc, hoc, h⟩ := runsV_observe8 hpub h
    exact ⟨σ, E', by omega, htc.trans htb, hoc.trans hob, h⟩

set_option maxHeartbeats 2000000 in
/-- **The seed of a proof that is not masked costs a call by chunk of the bytecode and five**:
the verification's body then runs from the proof's first element. -/
theorem runsV_seed_plain
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = false) {bytecode publicInput : List F} {proof : Proof}
    {s s' : State} {u : Unit} {E₀ E₁ : Edges}
    (h : RunsV (verifyExecutionM oraclePermutation whirConfig profile bytecode publicInput proof)
      s E₀ u s' E₁) :
    ∃ σ E', E'.length ≤ E₀.length + (bytecode.length / 8 + 5) ∧
      bytecode.length = 2 ^ Nat.log2 bytecode.length ∧
      σ.transcript = proof.transcript ∧ σ.offset = 0 ∧
      RunsV (plainBody oraclePermutation whirConfig profile bytecode publicInput) σ E' u s' E₁ := by
  unfold verifyExecutionM at h
  simp only [hzk, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, _, h1, h⟩ := runsV_bind h
  have l1 := runsV_len (costV_require _ 0) h1
  obtain ⟨_, _, Ec, h2, h⟩ := runsV_bind h
  have l2 := runsV_len (costV_require _ 0) h2
  have hbc : bytecode.length = 2 ^ Nat.log2 bytecode.length := by
    have := letI := supportIn Ec; ((ret_require _ _ _ _).mp (runsV_ret h2)).1
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  obtain ⟨_, _, Ea, h3, h⟩ := runsV_bind h
  have l3 := runsV_len (costV_require _ 0) h3
  have hpub : publicInput.length = 8 := by
    have := letI := supportIn Ea; ((ret_require _ _ _ _).mp (runsV_ret h3)).1
    simpa using this
  obtain ⟨bh, _, _, h4, h⟩ := runsV_bind h
  have l4 := runsV_len (costV_spongeHash _) h4
  have hch := chunks8_length_le _ bytecode le_rfl
  obtain ⟨cap, _, _, h5, h⟩ := runsV_bind h
  have l5 := runsV_len (costV_compress _ _) h5
  cases profile with
  | none =>
    simp only [] at h
    obtain ⟨_, σ₀, Eb, h6, h⟩ := runsV_bind h
    have l6 := runsV_len (costV_set _ 0) h6
    obtain rfl := letI := supportIn Eb; (ret_set _ _ _ _).mp (runsV_ret h6)
    obtain ⟨σ, E', l7, ht, ho, h⟩ := runsV_seedObs hpub h
    exact ⟨σ, E', by omega, hbc, ht, ho, by unfold plainBody; simp only []; exact h⟩
  | some p =>
    simp only [] at h
    obtain ⟨cap₂, _, _, h5', h⟩ := runsV_bind h
    have l5' := runsV_len (costV_compress _ _) h5'
    obtain ⟨_, σ₀, Eb, h6, h⟩ := runsV_bind h
    have l6 := runsV_len (costV_set _ 0) h6
    obtain rfl := letI := supportIn Eb; (ret_set _ _ _ _).mp (runsV_ret h6)
    obtain ⟨σ, E', l7, ht, ho, h⟩ := runsV_seedObs hpub h
    exact ⟨σ, E', by omega, hbc, ht, ho, by unfold plainBody; simp only []; exact h⟩
set_option maxHeartbeats 2000000 in
/-- **The seed of a masked proof costs a call by chunk of the bytecode and six**: the
verification's body then runs from the proof's first element. -/
theorem runsV_seed_zk
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = true) {bytecode publicInput : List F} {proof : Proof}
    {s s' : State} {u : Unit} {E₀ E₁ : Edges}
    (h : RunsV (verifyExecutionM oraclePermutation whirConfig profile bytecode publicInput proof)
      s E₀ u s' E₁) :
    ∃ σ E', E'.length ≤ E₀.length + (bytecode.length / 8 + 6) ∧
      bytecode.length = 2 ^ Nat.log2 bytecode.length ∧
      σ.transcript = proof.transcript ∧ σ.offset = 0 ∧
      RunsV (zkBody oraclePermutation whirConfig profile bytecode publicInput) σ E' u s' E₁ := by
  unfold verifyExecutionM at h
  simp only [hzk, ↓reduceIte] at h
  obtain ⟨_, _, _, h1, h⟩ := runsV_bind h
  have l1 := runsV_len (costV_require _ 0) h1
  obtain ⟨_, _, Ec, h2, h⟩ := runsV_bind h
  have l2 := runsV_len (costV_require _ 0) h2
  have hbc : bytecode.length = 2 ^ Nat.log2 bytecode.length := by
    have := letI := supportIn Ec; ((ret_require _ _ _ _).mp (runsV_ret h2)).1
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  obtain ⟨_, _, Ea, h3, h⟩ := runsV_bind h
  have l3 := runsV_len (costV_require _ 0) h3
  have hpub : publicInput.length = 8 := by
    have := letI := supportIn Ea; ((ret_require _ _ _ _).mp (runsV_ret h3)).1
    simpa using this
  obtain ⟨bh, _, _, h4, h⟩ := runsV_bind h
  have l4 := runsV_len (costV_spongeHash _) h4
  have hch := chunks8_length_le _ bytecode le_rfl
  obtain ⟨cap, _, _, h5, h⟩ := runsV_bind h
  have l5 := runsV_len (costV_compress _ _) h5
  cases profile with
  | none => simp at hzk
  | some p =>
    simp only [] at h
    obtain ⟨cap₂, _, _, h5', h⟩ := runsV_bind h
    have l5' := runsV_len (costV_compress _ _) h5'
    obtain ⟨_, σ₀, Eb, h6, h⟩ := runsV_bind h
    have l6 := runsV_len (costV_set _ 0) h6
    obtain rfl := letI := supportIn Eb; (ret_set _ _ _ _).mp (runsV_ret h6)
    obtain ⟨σ, E', l7, ht, ho, h⟩ := runsV_seedObs_zk hpub h
    exact ⟨σ, E', by omega, hbc, ht, ho, by unfold zkBody zkArgument; simp only []; exact h⟩

/-! ## The sizes -/

/-- A body that runs has checked the bytecode's size. -/
theorem log_of_plainBody
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    {bytecode publicInput : List F} {σ s' : State} {u : Unit} {E₀ E₁ : Edges}
    (h : RunsV (plainBody oraclePermutation whirConfig profile bytecode publicInput) σ E₀ u s' E₁) :
    Nat.log2 bytecode.length - 4 ≤ 22 := by
  unfold plainBody at h
  simp only [] at h
  obtain ⟨_, _, _, -, h⟩ := runsV_bind h
  obtain ⟨_, _, _, -, h⟩ := runsV_bind h
  obtain ⟨_, _, _, -, h⟩ := runsV_bind h
  obtain ⟨_, _, Ea, h4, -⟩ := runsV_bind h
  have := letI := supportIn Ea; ((ret_require _ _ _ _).mp (runsV_ret h4)).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

theorem log_of_zkBody
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    {bytecode publicInput : List F} {σ s' : State} {u : Unit} {E₀ E₁ : Edges}
    (h : RunsV (zkBody oraclePermutation whirConfig profile bytecode publicInput) σ E₀ u s' E₁) :
    Nat.log2 bytecode.length - 4 ≤ 22 := by
  unfold zkBody at h
  simp only [] at h
  obtain ⟨_, _, _, -, h⟩ := runsV_bind h
  obtain ⟨_, _, _, -, h⟩ := runsV_bind h
  obtain ⟨_, _, _, -, h⟩ := runsV_bind h
  obtain ⟨_, _, Ea, h4, -⟩ := runsV_bind h
  have := letI := supportIn Ea; ((ret_require _ _ _ _).mp (runsV_ret h4)).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-- **A body that makes at most `B` calls and checks that the proof is read**, run on the model
from the proof's first element: at most `B` new edges, and a proof of at most `8 (B + 1)`
elements. -/
theorem size_of_closes {body : VP Unit} {B : ℕ} (hB : Closes body B) {σ s' : State}
    {E' E : Edges} {u : Unit} (hb : RunsV (body.run oraclePermutation) σ E' u s' E)
    (hσ : σ.offset = 0) :
    E.length ≤ E'.length + B ∧ σ.transcript.size ≤ 8 * (B + 1) := by
  obtain ⟨c', ⟨hc, hz⟩, hE, -⟩ := run_costs (σ.transcript.size / 8) body
    (hB (σ.transcript.size / 8) (fun _ c' => c' ≤ 0 + B ∧ σ.transcript.size / 8 ≤ c') 0
      fun _ _ h1 h2 => ⟨h1, h2⟩)
    (by rw [hσ]; omega) hb
  omega

def verifierCallsFor (codeChunks CW : ℕ) : ℕ :=
  codeChunks + 6 + (max plainCalls zkCalls + CW)

/-- Calls of the permutation an accepting verifier makes, at most: `CW` bounds an opening's. -/
def verifierCalls (CW : ℕ) : ℕ := verifierCallsFor (2 ^ 23) CW

/-- Chunks of 8 elements of a proof a verifier accepts, at most. -/
def proofChunks (CW : ℕ) : ℕ := max plainCalls zkCalls + CW + 1

/-- Count the bytecode chunks and all permutation calls, including repeats. -/
theorem verifier_path_size (whirConfigs : WhirConfigs) (profile : Option Profile) (CW : ℕ)
    (hW : ∀ a b cfg, whirConfigs a b = some cfg → openCalls cfg ≤ CW)
    {program : Program} {publicInput : List F} {proof : Proof} {E₁ E : Edges}
    (h : CallPath (verifier oraclePermutation whirConfigs profile program publicInput proof) E₁ true
      E) :
    E.length ≤ E₁.length + verifierCallsFor (min (program.bytecode.length / 8) (2 ^ 23)) CW ∧
      proof.transcript.size ≤ 8 * proofChunks CW := by
  unfold verifier verifyExecution at h
  obtain ⟨r, E', hr, hpure⟩ := CallPath.bind h
  obtain ⟨hsome, rfl⟩ := hpure
  obtain ⟨⟨u, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hsome.symm
  have h26 : ∀ {n : ℕ}, n = 2 ^ Nat.log2 n → Nat.log2 n - 4 ≤ 22 → n / 8 ≤ 2 ^ 23 := by
    intro n hn hl
    have : 2 ^ Nat.log2 n ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold verifierCallsFor proofChunks
  cases hzk : profile.any (·.zkPiop) with
  | false =>
    obtain ⟨σ, E₂, hlen, hbc, ht, ho, hb⟩ := runsV_seed_plain hzk hr
    have hlog := h26 hbc (log_of_plainBody hb)
    rw [(Reified.plainBody whirConfigs profile _ _).run_eq Comp oraclePermutation] at hb
    obtain ⟨hE, hT⟩ := size_of_closes (closes_plainBodyP whirConfigs profile _ _ CW hW) hb ho
    rw [ht] at hT
    omega
  | true =>
    obtain ⟨σ, E₂, hlen, hbc, ht, ho, hb⟩ := runsV_seed_zk hzk hr
    have hlog := h26 hbc (log_of_zkBody hb)
    rw [(Reified.zkBody whirConfigs profile _ _).run_eq Comp oraclePermutation] at hb
    obtain ⟨hE, hT⟩ := size_of_closes (closes_zkBodyP whirConfigs profile _ _ CW hW) hb ho
    rw [ht] at hT
    omega

/-- Charge the actual number of eight-cell chunks in the bytecode when known. -/
theorem verifier_size_for (whirConfigs : WhirConfigs) (profile : Option Profile) (CW : ℕ)
    (hW : ∀ a b cfg, whirConfigs a b = some cfg → openCalls cfg ≤ CW)
    {program : Program} {publicInput : List F} {proof : Proof} {E₁ E : Edges}
    (h : Runs (verifier oraclePermutation whirConfigs profile program publicInput proof) E₁ true
      E) :
    E.length ≤ E₁.length + verifierCallsFor (min (program.bytecode.length / 8) (2 ^ 23)) CW ∧
      proof.transcript.size ≤ 8 * proofChunks CW := by
  exact verifier_path_size whirConfigs profile CW hW (CallPath.of_runs h)

/-- **What an accepting verifier spends**: at most `verifierCalls CW` new calls of the
permutation, on a proof of at most `8 (proofChunks CW)` elements, if every opening of the
parameters' table makes at most `CW` calls. -/
theorem verifier_size (whirConfigs : WhirConfigs) (profile : Option Profile) (CW : ℕ)
    (hW : ∀ a b cfg, whirConfigs a b = some cfg → openCalls cfg ≤ CW)
    {program : Program} {publicInput : List F} {proof : Proof} {E₁ E : Edges}
    (h : Runs (verifier oraclePermutation whirConfigs profile program publicInput proof) E₁ true
      E) :
    E.length ≤ E₁.length + verifierCalls CW ∧ proof.transcript.size ≤ 8 * proofChunks CW := by
  obtain ⟨bound, proofSize⟩ := verifier_size_for whirConfigs profile CW hW h
  refine ⟨?_, proofSize⟩
  unfold verifierCalls verifierCallsFor at *
  omega

/-- **Knowledge soundness of a proof, under any profile**, in the random-permutation model, for
the extractor that reads the adversary's log: a valid execution read off a word one of the
adversary's Merkle roots holds. From the openings' soundness round by round (`A`), each group's
bad challenges being few against `ε`, and a bound `CW` of the calls an opening of the parameters'
table makes. -/
theorem knowledge_soundness {ε : ℚ} (hε0 : 0 ≤ ε) {κ : ℚ} (hκ : 0 ≤ κ) {L : ℕ}
    (whirConfigs : WhirConfigs) (A : Assumptions whirConfigs ε κ L) (profile : Option Profile)
    (hε₁ : (5 * (L * 2 ^ 30 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : (6 * (L * (32 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L * (tables.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₅ : κ + ((L * (3 + 54) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (CW : ℕ) (hW : ∀ a b cfg, whirConfigs a b = some cfg → openCalls cfg ≤ CW) :
    KnowledgeSoundness whirConfigs profile (fsBound ε (verifierCalls CW) (proofChunks CW))
      (logExtractor (plainCand (A.near profile))) :=
  knowledge_soundness_of_size hε0 hκ whirConfigs A profile hε₁ hε₂ hε₃ hε₄ hε₅ _ _
    fun _ _ _ _ _ _ h => verifier_size whirConfigs profile CW hW h

end ZkLeanVM.Fs
