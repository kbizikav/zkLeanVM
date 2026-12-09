module

public import ZkLeanVM.Vm.Link
public import ZkLeanVM.PiopZk
public import ZkStatement.Soundness

@[expose] public section

/-!
# An accepted proof, a polynomial the opening binds, and no bad challenge: a valid execution

The argument on the stacked polynomial (`piop_sound_stacked`), what the statements say of it
(`statements_sound`) and what the tables' constraints say of the VM (`stacked_valid`), as one
statement (`run_valid`): if `verifyLogup` returns, the AIR sumcheck's checks pass, and every
statement handed on to the opening holds of a polynomial over the base field, then, no challenge
being bad for the witness the polynomial holds (`Good`), the program has a valid execution on the
public input.
-/

namespace ZkLeanVM

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air ZkLeanVM.Vm

/-- **No challenge of a run is bad** for the witness the polynomial `Pol` holds: the AIR
sumcheck's, `alpha`, the GKR's (its transcript `τ`), a coordinate of LogUp's point for a
constraint, `gamma` and `beta` for the bus if it is not balanced, and a coordinate of the public
input's point if the polynomial does not hold the public input. Each is in a set fixed by what
precedes it, of few elements. -/
def Good (τ : GkrTranscript) (gamma alpha : EF) (beta : List EF) (logMemory : ℕ)
    (bytecode : List F) (wh : List (Table × ℕ)) (claims : LogupClaims EF)
    (rounds : List (List EF × EF)) (pm : List EF) (publicInput : List F) (Pol : List EF) : Prop :=
  let lb := Nat.log2 bytecode.length - 4
  let W := stackedWitness Pol gamma (evalEq beta) logMemory lb wh
  let lbPad := max lb (((sortTablesByHeight wh).head?.map (·.2)).getD 0)
  let sorted := sortTablesByHeight wh
  let z := claims.gkrPoint
  let real : List (EF × List EF) :=
    (allCells W (ptup W) logMemory lb lbPad z.length bytecode sorted).filterMap id
  SumcheckAvoids 11 (fun pt => summand W.table z (evalEq beta)
      (powers alpha (tables.map (·.nConstraints)).sum) wh 0 pt.reverse) [] rounds
    ∧ alpha ∉ coeffsBad
      (claimed LinearSem.id gamma claims.precompileNums claims.precompileDens tables 0)
      (actual W.table z (evalEq beta) wh)
    ∧ τ.Avoids (allNums W logMemory lb lbPad z.length sorted,
      allDens gamma (evalEq beta) W logMemory lb lbPad z.length bytecode sorted)
    ∧ (∀ x ∈ wh, ∀ k, 2 ≤ k → k < x.1.nConstraints →
      DrawAvoids (fun z' => evalMultilinearByEvals
        (constraintTable (evalEq beta) (W.table x.1.name) x k) (lastN z' x.2)) z []
        (drawOrder z.length))
    ∧ (¬ Balanced real →
      gamma ∉ busGammaBad (fun i : Fin real.length => real[i].1) (fun i => real[i].2) beta.length
        ∧ BusAvoids (fun i : Fin real.length => real[i].1) (fun i => real[i].2) gamma [] beta)
    ∧ (blockAt Pol pm.length 0 ≠ publicInput.map EF.ofBase →
      MleAvoids (blockAt Pol pm.length 0) (publicInput.map EF.ofBase) pm)

theorem length_bytecode (program : Program) :
    program.bytecode.length = 16 * program.code.size := by
  have : ∀ l : List Instruction,
      (l.flatMap fun i => i.columns.toList ++ [0, 0, 0, 0]).length = 16 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have : (a.columns.toList ++ [0, 0, 0, 0]).length = 16 := by
        simp [InstructionColumns.toList]
      omega
  rw [Program.bytecode, this, Array.length_toList]

theorem wh3_le_max (he hx hp : ℕ) :
    ∀ y ∈ wh3 he hx hp, y.2 ≤ ((wh3 he hx hp).map (·.2)).foldl max 0 := by
  intro y hy
  simp only [wh3, List.mem_cons, List.not_mem_nil, or_false] at hy
  simp only [wh3, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rcases hy with rfl | rfl | rfl <;> simp

/-- **A run's facts give a valid execution**, the one the polynomial holds: what the LogUp
verifier's checks establish on the GKR transcript `τ`, the AIR sumcheck's checks, the statements
of the opening true of `Pol`, and no challenge bad for `Pol`. -/
theorem run_valid_for {program : Program} (hwf : program.WellFormed)
    {publicInput : List F} {gamma alpha : EF} {beta : List EF} {logMemory he hx hp : ℕ}
    {claims : LogupClaims EF} {τ : GkrTranscript}
    (hlogup : LogupOk gamma beta (evalEq beta) logMemory program.bytecode (wh3 he hx hp) claims τ)
    (hbeta : beta.length = 4)
    -- the sizes
    (hlog : 16 ≤ logMemory) (hlog' : logMemory ≤ 26)
    (hhe : he ≤ 26) (hhx : hx ≤ 22) (hhp : hp ≤ 22)
    (hbytecode : program.bytecode.length = 2 ^ (Nat.log2 program.bytecode.length - 4 + 4))
    (hpad : max (((wh3 he hx hp).map (·.2)).foldl max 0) (Nat.log2 program.bytecode.length - 4)
      ≤ logMemory)
    -- the AIR's sumcheck
    {n : ℕ} {rounds : List (List EF × EF)} {value : EF} {colEvals : List EF}
    (hn : ∀ x ∈ wh3 he hx hp, x.2 ≤ n)
    (hclaim : sumcheckClaim (airInitialSum claims gamma
      (powers alpha (tables.map (·.nConstraints)).sum)) rounds = some value)
    (hrounds : rounds.length = n)
    (hfinal : airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
      (powers alpha (tables.map (·.nConstraints)).sum) colEvals = value)
    (hlen : colEvals.length = ((wh3 he hx hp).map width).sum)
    -- the public input
    {pm : List EF} (hpm : pm.length = 3) (hpub : publicInput.length = publicInputLen)
    -- the polynomial
    {nv : ℕ} {Pol : List EF} (hbase : ∀ i, IsBase (Pol.getD i 0))
    (hall : ∀ st ∈ globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4)
      (wh3 he hx hp) claims (rounds.map (·.2)) colEvals pm
      (evalMultilinearByEvals (publicInput.map EF.ofBase) pm), st.Holds Pol) :
    Good τ gamma alpha beta logMemory program.bytecode (wh3 he hx hp) claims rounds pm
      publicInput Pol →
      (traceOf (stackedWitness Pol gamma (evalEq beta) logMemory
        (Nat.log2 program.bytecode.length - 4) (wh3 he hx hp)) logMemory
        (Nat.log2 program.bytecode.length - 4) he hx hp).execution.Valid Poseidon.permute program
        publicInput := by
  have hts : (wh3 he hx hp).map (·.1) = tables := rfl
  have hgood := piop_sound_stacked_for hlogup hts hbeta hbytecode hpad rfl hn hclaim hrounds hfinal
    hlen hall (drawOrder claims.gkrPoint.length) (fun i hi => mem_drawOrder hi)
  rintro ⟨g1, g2, g3, g4, g5, g6⟩
  obtain ⟨hrows, hbal⟩ := hgood g1 g2 g3
  have hnodup : ((wh3 he hx hp).map (·.1.name)).Nodup := wh3_nodup he hx hp
  obtain ⟨hmem, hlb, hh⟩ := le_logupNVars logMemory (Nat.log2 program.bytecode.length - 4)
    (wh3 he hx hp)
  obtain ⟨hz, _, _, hfound, _⟩ := id hlogup
  rw [← hz] at hmem hlb hh
  obtain ⟨-, -, -, -, -, hpmEval, hpc⟩ := statements_sound gamma (evalEq beta) hall hnodup hlen
    hfound.length_eq.symm hmem hlb fun x hx' => ⟨hh x hx', by
      rw [List.length_map, hrounds]
      exact hn x hx'⟩
  obtain ⟨hfirst, hlast⟩ := hpc (executionTable, he) (by simp [wh3]) rfl
  -- the sizes
  have hsize : program.code.size = 2 ^ (Nat.log2 program.bytecode.length - 4) := by
    have := length_bytecode program
    rw [hbytecode, pow_add] at this
    omega
  -- the public input
  have hblock : blockAt Pol pm.length 0 = publicInput.map EF.ofBase := by
    by_contra hne
    exact evalML_ne (length_blockAt Pol pm.length 0)
      (by rw [List.length_map, hpub, hpm]; rfl) hne (g6 hne) hpmEval.symm
  refine stacked_valid hwf hbase hlog hlog' (le_trans (le_max_right _ _) hpad) hhe hhx hhp
    (fun y hy => le_trans (le_trans (wh3_le_max he hx hp y hy) (le_max_left _ _)) hpad) hsize
    (fun x hx' k hk hkn r hr => hrows x hx' k hk hkn (g4 x hx' k hk hkn) r hr)
    (by_contra fun hnb => hnb (hbal (g5 hnb).1 (g5 hnb).2)) hfirst hlast hpub fun i hi => ?_
  have hi8 : i < 2 ^ pm.length := by
    rw [hpm]
    rw [hpub] at hi
    exact hi
  have := blockAt_getD Pol pm.length 0 i
  rw [hblock, ite_eq_left hi8, Nat.zero_mul, Nat.zero_add] at this
  rw [← this]
  simp [List.getD, hi]

variable {m : Type → Type} [Monad m] [MonadSupport m] (π : List F → m (List F))

/-- **A run's facts give a valid execution**, of a run of `verifyLogup`. -/
theorem run_valid (hπ : PermWF π) {program : Program} (hwf : program.WellFormed)
    {publicInput : List F} {gamma alpha : EF} {beta : List EF} {logMemory he hx hp : ℕ}
    {s s' : State} {claims : LogupClaims EF}
    (h : Ret (verifyLogup π gamma beta (evalEq beta) logMemory program.bytecode (wh3 he hx hp))
      s claims s')
    (hs : WF s) (hbeta : beta.length = 4)
    -- the sizes
    (hlog : 16 ≤ logMemory) (hlog' : logMemory ≤ 26)
    (hhe : he ≤ 26) (hhx : hx ≤ 22) (hhp : hp ≤ 22)
    (hbytecode : program.bytecode.length = 2 ^ (Nat.log2 program.bytecode.length - 4 + 4))
    (hpad : max (((wh3 he hx hp).map (·.2)).foldl max 0) (Nat.log2 program.bytecode.length - 4)
      ≤ logMemory)
    -- the AIR's sumcheck
    {n : ℕ} {rounds : List (List EF × EF)} {value : EF} {colEvals : List EF}
    (hn : ∀ x ∈ wh3 he hx hp, x.2 ≤ n)
    (hclaim : sumcheckClaim (airInitialSum claims gamma
      (powers alpha (tables.map (·.nConstraints)).sum)) rounds = some value)
    (hrounds : rounds.length = n)
    (hfinal : airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
      (powers alpha (tables.map (·.nConstraints)).sum) colEvals = value)
    (hlen : colEvals.length = ((wh3 he hx hp).map width).sum)
    -- the public input
    {pm : List EF} (hpm : pm.length = 3) (hpub : publicInput.length = publicInputLen)
    -- the polynomial
    {nv : ℕ} {Pol : List EF} (hbase : ∀ i, IsBase (Pol.getD i 0))
    (hall : ∀ st ∈ globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4)
      (wh3 he hx hp) claims (rounds.map (·.2)) colEvals pm
      (evalMultilinearByEvals (publicInput.map EF.ofBase) pm), st.Holds Pol) :
    ∃ τ : GkrTranscript, (∃ num den, gkrVerify τ = some (0, claims.gkrPoint, num, den)) ∧
      (Good τ gamma alpha beta logMemory program.bytecode (wh3 he hx hp) claims rounds pm
        publicInput Pol → ValidExecution Poseidon.permute program publicInput) := by
  have hts : (wh3 he hx hp).map (·.1) = tables := rfl
  have hshape : ∀ x ∈ wh3 he hx hp, TableShape x.1 := fun x hx' =>
    (tables_shape _ (hts ▸ List.mem_map_of_mem hx')).1
  obtain ⟨hlen', hpnl, hpdl, hfound, τ, hverify⟩ := ret_verifyLogup π hπ h hs hshape
  exact ⟨τ, ⟨_, _, hverify⟩, fun hgood => ⟨_, run_valid_for hwf
    ⟨hlen', hpnl, hpdl, hfound, hverify⟩ hbeta hlog hlog' hhe hhx hhp hbytecode hpad hn hclaim
    hrounds hfinal hlen hpm hpub hbase hall hgood⟩⟩

/-! ## The verifier's code, of a proof that is not masked -/

/-- The verification of a proof that is not masked, from the proof's first element on:
`verifyExecutionM` after the public input is absorbed, without the masked proof's branch. -/
def plainBody (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
    (profile : Option Profile) (bytecode publicInput : List F) : VerifierM m Unit := do
  let zkWhir := profile.any (·.zkWhir)
  let bytecodeLogSize := Nat.log2 bytecode.length - 4
  let dims ← nextBaseScalars π (2 + tables.length)
  let logInvRate := (dims.getD 0 0).val
  let logMemory := (dims.getD 1 0).val
  let heights := (dims.drop 2).map (·.val)
  let withHeights := List.zip tables heights
  let tallest := heights.foldl max 0
  require (profile.all (·.logInvRate == logInvRate))
  require (16 ≤ logMemory && logMemory ≤ 26)
  require (8 ≤ bytecodeLogSize && bytecodeLogSize ≤ 22)
  require (max tallest bytecodeLogSize ≤ logMemory)
  require (withHeights.all fun (t, h) => 8 ≤ h && h ≤ t.maxLogHeight)
  let entries := 2 * 2 ^ logMemory + 2 ^ max bytecodeLogSize tallest
    + (withHeights.map fun (t, h) => t.nColumns * 2 ^ h).foldl (· + ·) 0
  let padCells := 0
  let stackedNVars := log2Ceil (entries + padCells)
  require (profile.all (·.fits stackedNVars))
  let some cfg := whirConfig logInvRate stackedNVars | failure
  require (cfg.logInvRate == logInvRate && cfg.numVariables == stackedNVars)
  require (profile.all fun p =>
    cfg.firstFoldingFactor == p.firstFoldingFactor
      && cfg.subsequentFoldingFactor == p.subsequentFoldingFactor
      && cfg.rsDomainInitialReductionFactor == p.rsDomainInitialReductionFactor
      && cfg.maxNumVariablesToSendCoeffs == p.maxNumVariablesToSendCoeffs)
  require (log2Ceil entries + logInvRate ≤ 24 + cfg.firstFoldingFactor)
  let commitment ← WhirCommitment.parse π stackedNVars (if zkWhir then 0 else cfg.commitmentOodSamples)
  let gamma ← sampleEF π
  duplex π
  let beta ← sampleEFs π 4
  let betaEq := evalEq beta
  let nConstraints := (tables.map (·.nConstraints)).foldl (· + ·) 0
  let degree := (tables.map (·.airDegree + 1)).foldl max 0
  let claims ← verifyLogup π gamma beta betaEq logMemory bytecode withHeights
  let alpha ← sampleEF π
  let alphaPowers := powers alpha nConstraints
  let (scPoint, scValue) ← verifySumcheck π (airInitialSum claims gamma alphaPowers) tallest degree 0
  let mut colEvals : List EF := []
  for t in tables do
    colEvals := colEvals ++ (← nextEFs π (t.nColumns + t.nShift))
  require (airFinalValue withHeights claims.gkrPoint scPoint betaEq alphaPowers colEvals == scValue)
  let publicMemoryPoint ← sampleEFs π 3
  let publicMemoryEval := evalMultilinearByEvals (publicInput.map EF.ofBase) publicMemoryPoint
  let statements := globalStatements stackedNVars logMemory bytecodeLogSize withHeights claims
    scPoint colEvals publicMemoryPoint publicMemoryEval
  if zkWhir then
    let _ ← verifyZkWhir π cfg commitment.root statements none
  else
    verifyWhir π cfg commitment statements
  fullyConsumed

/-- The verification of a proof that is not masked, from the public input on. -/
def plainTail (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
    (profile : Option Profile) (bytecode publicInput : List F) : VerifierM m Unit := do
  observeMany π publicInput
  plainBody π whirConfig profile bytecode publicInput

/-- A step that may be skipped. -/
theorem ret_skip {α : Type} {c : Prop} [Decidable c] {x : VerifierM m PUnit}
    {rest : VerifierM m α} {s : State} {a : α} {s' : State}
    (h : Ret (if c then x >>= fun _ => rest else rest) s a s') : ∃ t, Ret rest t a s' := by
  split at h
  · rw [ret_bind] at h
    obtain ⟨_, t, -, h⟩ := h
    exact ⟨t, h⟩
  · exact ⟨s, h⟩

set_option maxHeartbeats 2000000 in
/-- **A proof that is not masked is verified by `plainTail`**, from some state. -/
theorem ret_verifyExecution_plain
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = false) {bytecode publicInput : List F} {proof : Proof}
    {s s' : State} {u : Unit}
    (h : Ret (verifyExecutionM π whirConfig profile bytecode publicInput proof) s u s') :
    bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4) ∧ publicInput.length = 8
      ∧ ∃ s₁, Ret (plainTail π whirConfig profile bytecode publicInput) s₁ u s' := by
  unfold verifyExecutionM at h
  simp only [hzk, Bool.false_eq_true, ↓reduceIte] at h
  rw [ret_bind] at h
  obtain ⟨_, _, -, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨_, _, hbc, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨_, _, hpub, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨_, _, -, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨_, _, -, h⟩ := h
  rw [ret_require] at hbc hpub
  refine ⟨?_, by simpa using hpub.1, ?_⟩
  · have := hbc.1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rw [Nat.sub_add_cancel this.2]
    exact this.1
  · cases profile with
    | none =>
      simp only [] at h
      rw [ret_bind] at h
      obtain ⟨_, _, -, h⟩ := h
      obtain ⟨t', h⟩ := ret_skip h
      exact ⟨t', by unfold plainTail plainBody; simp only []; exact h⟩
    | some p =>
      simp only [] at h
      rw [ret_bind] at h
      obtain ⟨_, _, -, h⟩ := h
      rw [ret_bind] at h
      obtain ⟨_, _, -, h⟩ := h
      obtain ⟨t', h⟩ := ret_skip h
      exact ⟨t', by unfold plainTail plainBody; simp only []; exact h⟩

theorem ret_parse (hπ : PermWF π) {nv nOod : ℕ} {s s' : State} {c : WhirCommitment}
    (h : Ret (WhirCommitment.parse π nv nOod) s c s') (hs : WF s) : WF s' := by
  unfold WhirCommitment.parse at h
  simp only [ret_bind, ret_pure] at h
  obtain ⟨_, s₁, hroot, _, s₂, hpts, _, s₃, hans, rfl, rfl⟩ := h
  exact (ret_nextEFs π hπ hans).2
    (ret_sampleEFs π hπ hpts ((ret_readPadded π hπ hroot).2 hs)).2

/-- The loop that reads each table's column evaluations: how many it reads, and that it leaves
a sponge of 16 elements if the last table has a column. -/
theorem ret_colEvals (hπ : PermWF π) : ∀ (ts : List Table) (acc : List EF) {s s' : State}
    {out : List EF},
    Ret (forIn ts acc fun t acc => do
      let x ← nextEFs π (t.nColumns + t.nShift)
      pure (ForInStep.yield (acc ++ x))) s out s' →
    out.length = acc.length + (ts.map fun t => t.nColumns + t.nShift).sum
      ∧ (WF s → WF s')
      ∧ ∀ t, ts.getLast? = some t → 0 < t.nColumns + t.nShift → WF s'
  | [], acc, s, s', out, h => by
    rw [List.forIn_nil, ret_pure] at h
    rw [h.1, h.2]
    exact ⟨rfl, id, fun t ht => by simp at ht⟩
  | t :: ts, acc, s, s', out, h => by
    rw [List.forIn_cons, ret_bind] at h
    obtain ⟨r, s₁, hbody, hrest⟩ := h
    rw [ret_bind] at hbody
    obtain ⟨x, sx, hx, hr⟩ := hbody
    rw [ret_pure] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hlen, hwf⟩ := ret_nextEFs π hπ hx
    obtain ⟨ih1, ih2, ih3⟩ := ret_colEvals hπ ts (acc ++ x) hrest
    refine ⟨?_, fun hs => ih2 (hwf hs), fun t' ht' hpos => ?_⟩
    · rw [ih1, List.length_append, hlen, List.map_cons, List.sum_cons]
      omega
    · cases ts with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at ht'
        subst ht'
        exact ih2 (ret_nextEFs_pos π hπ hpos hx)
      | cons t₂ ts₂ => exact ih3 t' (by rw [← ht', List.getLast?_cons_cons]) hpos

/-- **The opening's verifier returns** on the statements: the hiding one's, if the profile says
so. -/
def Opened (profile : Option Profile) (cfg : WhirConfig) (commitment : WhirCommitment)
    (statements : List SparseStatement) (s s' : State) : Prop :=
  if profile.any (·.zkWhir) = true then
    ∃ r, Ret (verifyZkWhir π cfg commitment.root statements none) s r s'
  else Ret (verifyWhir π cfg commitment statements) s () s'

set_option maxHeartbeats 2000000 in
/-- **What `plainTail` returning gives**: the opening's verifier returned on statements, and of
any polynomial over the base field of which these statements hold, no challenge being bad, the
program has a valid execution. -/
theorem plainTail_valid (hπ : PermWF π)
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    {program : Program} (hwf : program.WellFormed) {publicInput : List F}
    (hpub : publicInput.length = publicInputLen)
    (hbytecode : program.bytecode.length = 2 ^ (Nat.log2 program.bytecode.length - 4 + 4))
    {s s' : State} {u : Unit}
    (h : Ret (plainTail π whirConfig profile program.bytecode publicInput) s u s') :
    ∃ (nv logMemory he hx hp : ℕ) (gamma alpha : EF) (beta : List EF) (claims : LogupClaims EF)
      (rounds : List (List EF × EF)) (colEvals pm : List EF) (cfg : WhirConfig)
      (commitment : WhirCommitment) (s₁ s₂ : State),
      Opened π profile cfg commitment
        (globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4) (wh3 he hx hp)
          claims (rounds.map (·.2)) colEvals pm
          (evalMultilinearByEvals (publicInput.map EF.ofBase) pm)) s₁ s₂
      ∧ ∀ Pol : List EF, (∀ i, IsBase (Pol.getD i 0)) →
        (∀ st ∈ globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4)
          (wh3 he hx hp) claims (rounds.map (·.2)) colEvals pm
          (evalMultilinearByEvals (publicInput.map EF.ofBase) pm), st.Holds Pol) →
        ∃ τ : GkrTranscript, (∃ num den, gkrVerify τ = some (0, claims.gkrPoint, num, den)) ∧
          (Good τ gamma alpha beta logMemory program.bytecode (wh3 he hx hp) claims rounds pm
            publicInput Pol → ValidExecution Poseidon.permute program publicInput) := by
  unfold plainTail plainBody at h
  simp only [ret_bind, ret_require] at h
  obtain ⟨_, s1, hobs, dims, s2, hdims, _, _, ⟨-, rfl⟩, _, _, ⟨hlm, rfl⟩, _, _, ⟨-, rfl⟩,
    _, _, ⟨hmax, rfl⟩, _, _, ⟨hheights, rfl⟩, _, _, ⟨-, rfl⟩, hrest⟩ := h
  have hs1 : WF s1 := ret_observeMany_pos π hπ (by rw [hpub]; decide) hobs
  obtain ⟨hdl, hwf2⟩ := ret_readPadded π hπ hdims
  have hs2 := hwf2 hs1
  split at hrest
  · next cfg hcfg =>
    simp only [ret_bind, ret_require] at hrest
    obtain ⟨_, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, commitment, s3, hcommit, gamma, s4,
      hgamma, _, s5, hdup, beta, s6, hbeta, claims, s7, hlogup, alpha, s8, -,
      ⟨scPoint, scValue⟩, s9, hsc, colEvals, s10, hcols, _, _, ⟨hfinal, rfl⟩, pm, s11, hpm,
      hopen⟩ := hrest
    have hs3 := ret_parse π hπ hcommit hs2
    have hs4 := ret_sampleEF π hπ hgamma hs3
    have hs5 : WF s5 := ret_observe π hπ hdup
    obtain ⟨hbl, hs6⟩ := ret_sampleEFs π hπ hbeta hs5
    obtain ⟨-, rounds, hrounds, -, hclaim, rfl⟩ := ret_verifySumcheck π hπ hsc
    -- the dimensions
    obtain ⟨d0, d1, he, hx, hp, rfl⟩ : ∃ a b c d e, dims = [a, b, c, d, e] := by
      match dims, hdl with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    -- the column evaluations
    obtain ⟨hcl, -, hlast⟩ := ret_colEvals π hπ tables [] hcols
    have hs10 := hlast poseidonTable rfl (by decide)
    obtain ⟨hpml, -⟩ := ret_sampleEFs π hπ hpm hs10
    have hN : List.foldl (fun x1 x2 => x1 + x2) 0 (List.map (fun x => x.nConstraints) tables)
        = (tables.map (·.nConstraints)).sum := by rfl
    rw [hN] at hclaim hfinal
    -- the sizes
    have e1 : executionTable.maxLogHeight = 26 := rfl
    have e2 : extensionTable.maxLogHeight = 22 := rfl
    have e3 : poseidonTable.maxLogHeight = 22 := rfl
    have hh : ((decide (8 ≤ he.val) && decide (he.val ≤ executionTable.maxLogHeight))
        && ((decide (8 ≤ hx.val) && decide (hx.val ≤ extensionTable.maxLogHeight))
          && ((decide (8 ≤ hp.val) && decide (hp.val ≤ poseidonTable.maxLogHeight)) && true)))
        = true := hheights
    simp only [e1, e2, e3, Bool.and_eq_true, decide_eq_true_eq, and_true] at hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlm
    -- the opening
    have hopened : ∃ nv t, Opened π profile cfg commitment
        (globalStatements nv d1.val (Nat.log2 program.bytecode.length - 4)
          (wh3 he.val hx.val hp.val) claims (rounds.map (·.2)) colEvals pm
          (evalMultilinearByEvals (publicInput.map EF.ofBase) pm)) s11 t := by
      unfold Opened
      split at hopen
      · next hc =>
        rw [ret_bind] at hopen
        obtain ⟨r, t, hr, -⟩ := hopen
        exact ⟨_, t, by rw [ite_eq_left hc]; exact ⟨r, hr⟩⟩
      · next hc =>
        rw [ret_bind] at hopen
        obtain ⟨_, t, hr, -⟩ := hopen
        exact ⟨_, t, by rw [ite_eq_right hc]; exact hr⟩
    obtain ⟨nv, t, hopened⟩ := hopened
    refine ⟨nv, _, _, _, _, gamma, alpha, beta, claims, rounds, colEvals, pm, cfg, commitment,
      s11, t, hopened, fun Pol hbase hall => ?_⟩
    exact run_valid π hπ hwf hlogup hs6 hbl hlm.1 hlm.2 hh.1.2 hh.2.1.2 hh.2.2.2 hbytecode
      (of_decide_eq_true hmax) (wh3_le_max _ _ _) hclaim hrounds (eq_of_beq hfinal)
      (by rw [hcl]; rfl) hpml hpub hbase hall
  · exact absurd hrest (not_ret_failure _ _ _)

/-- **An accepted proof that is not masked, a polynomial the opening binds, and no bad
challenge: a valid execution.** If the verifier accepts a proof of a well-formed program in a
mode that does not mask the proof, then the opening's verifier returned on statements
(`Opened`), and of any polynomial over the base field of which these statements hold, no
challenge being bad for the witness it holds (`Good`), the program has a valid execution on the
public input. The permutation is any that returns 16 elements. -/
theorem verifier_valid (hπ : PermWF π) {whirConfigs : WhirConfigs} {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = false) {program : Program} (hwf : program.WellFormed)
    {publicInput : List F} {proof : Proof}
    (h : MonadSupport.mayReturn (verifier π whirConfigs profile program publicInput proof) true) :
    ∃ (nv logMemory he hx hp : ℕ) (gamma alpha : EF) (beta : List EF) (claims : LogupClaims EF)
      (rounds : List (List EF × EF)) (colEvals pm : List EF) (cfg : WhirConfig)
      (commitment : WhirCommitment) (s₁ s₂ : State),
      Opened π profile cfg commitment
        (globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4) (wh3 he hx hp)
          claims (rounds.map (·.2)) colEvals pm
          (evalMultilinearByEvals (publicInput.map EF.ofBase) pm)) s₁ s₂
      ∧ ∀ Pol : List EF, (∀ i, IsBase (Pol.getD i 0)) →
        (∀ st ∈ globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4)
          (wh3 he hx hp) claims (rounds.map (·.2)) colEvals pm
          (evalMultilinearByEvals (publicInput.map EF.ofBase) pm), st.Holds Pol) →
        ∃ τ : GkrTranscript, (∃ num den, gkrVerify τ = some (0, claims.gkrPoint, num, den)) ∧
          (Good τ gamma alpha beta logMemory program.bytecode (wh3 he hx hp) claims rounds pm
            publicInput Pol → ValidExecution Poseidon.permute program publicInput) := by
  unfold verifier verifyExecution at h
  rw [MonadSupport.mayReturn_bind] at h
  obtain ⟨r, hr, hpure⟩ := h
  rw [MonadSupport.mayReturn_pure] at hpure
  obtain ⟨⟨u, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hpure.symm
  obtain ⟨hbc, hpub, s₁, htail⟩ := ret_verifyExecution_plain π hzk hr
  exact plainTail_valid π hπ hwf hpub hbc htail

/-! ## A masked proof -/

/-- **No challenge of a masked run is bad** for the witness the polynomial `Pol` holds, the pads
being `pad`: those of `Good`, the masked sumcheck's for the masked summand, and the AIR's line's
challenge. -/
def GoodZk (pad : ℕ → EF) (τ : ZkGkrTranscript) (gamma alpha : EF) (beta : List EF)
    (logMemory : ℕ) (bytecode : List F) (wh : List (Table × ℕ)) (claims : LogupClaims Affine)
    (rounds : List (List EF × EF)) (D first direction : ℕ) (eps last t : EF) (sent w : List EF)
    (pm : List EF) (publicInput : List F) (Pol : List EF) : Prop :=
  let lb := Nat.log2 bytecode.length - 4
  let W := stackedWitness Pol gamma (evalEq beta) logMemory lb wh
  let lbPad := max lb (((sortTablesByHeight wh).head?.map (·.2)).getD 0)
  let sorted := sortTablesByHeight wh
  let z := claims.gkrPoint
  let N := (tables.map (·.nConstraints)).sum
  let sc := rounds.map (·.2)
  let real : List (EF × List EF) :=
    (allCells W (ptup W) logMemory lb lbPad z.length bytecode sorted).filterMap id
  SumcheckAvoids D (fun pt => eps * summand W.table z (evalEq beta) (powers alpha N) wh 0
      pt.reverse + maskFn pad first D pt.reverse) [] rounds
    ∧ t ∉ lineBad (lineImage pad direction (direction + w.length)
        (airFinalValue wh z sc (evalEq beta) (powers alpha N)) sent
        (wh.flatMap fun x => flatAt (W.table x.1.name) x.1 (lastN sc x.2).reverse
          ++ nextAt (W.table x.1.name) x.1 (lastN sc x.2).reverse))
      (eps⁻¹ * (last - maskFn pad first D sc))
    ∧ alpha ∉ coeffsBad
      (claimed (LinearSem.pads pad) gamma claims.precompileNums claims.precompileDens tables 0)
      (actual W.table z (evalEq beta) wh)
    ∧ τ.Avoids pad (allNums W logMemory lb lbPad z.length sorted,
      allDens gamma (evalEq beta) W logMemory lb lbPad z.length bytecode sorted)
    ∧ (∀ x ∈ wh, ∀ k, 2 ≤ k → k < x.1.nConstraints →
      DrawAvoids (fun z' => evalMultilinearByEvals
        (constraintTable (evalEq beta) (W.table x.1.name) x k) (lastN z' x.2)) z []
        (drawOrder z.length))
    ∧ (¬ Balanced real →
      gamma ∉ busGammaBad (fun i : Fin real.length => real[i].1) (fun i => real[i].2) beta.length
        ∧ BusAvoids (fun i : Fin real.length => real[i].1) (fun i => real[i].2) gamma [] beta)
    ∧ (blockAt Pol pm.length 0 ≠ publicInput.map EF.ofBase →
      MleAvoids (blockAt Pol pm.length 0) (publicInput.map EF.ofBase) pm)

/-- **A masked transcript's facts give a valid execution**, on pads on which the masked LogUp's
checks hold, no challenge being bad: the execution the polynomial holds. -/
theorem run_valid_zk_for {program : Program} (hwf : program.WellFormed)
    {publicInput : List F} {gamma alpha : EF} {beta : List EF} {logMemory he hx hp : ℕ}
    {claims : LogupClaims Affine} {τ : ZkGkrTranscript} {rels : List Affine}
    (hlogup : LogupOkZk gamma beta (evalEq beta) logMemory program.bytecode (wh3 he hx hp) claims
      τ rels)
    (hbeta : beta.length = 4)
    -- the sizes
    (hlog : 16 ≤ logMemory) (hlog' : logMemory ≤ 26)
    (hhe : he ≤ 26) (hhx : hx ≤ 22) (hhp : hp ≤ 22)
    (hbytecode : program.bytecode.length = 2 ^ (Nat.log2 program.bytecode.length - 4 + 4))
    (hpad : max (((wh3 he hx hp).map (·.2)).foldl max 0) (Nat.log2 program.bytecode.length - 4)
      ≤ logMemory)
    -- the pads, on which LogUp's checks hold
    (pad : ℕ → EF) (hzero : ∀ r ∈ rels, padEval pad r = 0)
    -- the AIR's masked sumcheck and line
    {n D first direction : ℕ} {eps value last t : EF} {rounds : List (List EF × EF)}
    {sent w : List EF} (hD : ∀ x ∈ wh3 he hx hp, x.1.airDegree + 1 ≤ D)
    (hn : ∀ x ∈ wh3 he hx hp, x.2 ≤ n) (heps : eps ≠ 0)
    (hrel : eps * padEval pad (airInitialSum claims gamma
        (powers alpha (tables.map (·.nConstraints)).sum))
      + cubeSum n (maskFn pad first D) - value = 0)
    (hclaim : sumcheckClaim value rounds = some last) (hrounds : rounds.length = n)
    (hfinal : eps⁻¹ * (last - maskFn pad first D (rounds.map (·.2)))
      - (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
          (powers alpha (tables.map (·.nConstraints)).sum) w
        - Verifier.dotProduct (lineHidden pad (direction + w.length) sent)
          ((powers t (sent.length + 1)).drop 1)) = 0)
    (hlen : w.length = ((wh3 he hx hp).map width).sum)
    -- the public input
    {pm : List EF} (hpm : pm.length = 3) (hpub : publicInput.length = publicInputLen)
    -- the polynomial
    {nv : ℕ} {Pol : List EF} (hbase : ∀ i, IsBase (Pol.getD i 0))
    (hall : ∀ st ∈ globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4)
        (wh3 he hx hp) claims (rounds.map (·.2))
        (lineForms direction (direction + w.length) sent.length
          (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
            (powers alpha (tables.map (·.nConstraints)).sum)) sent t w).1 pm
        (evalMultilinearByEvals (publicInput.map EF.ofBase) pm),
      (stmtSem (LinearSem.pads pad) st).Holds Pol)
    (hgood : GoodZk pad τ gamma alpha beta logMemory program.bytecode (wh3 he hx hp) claims rounds
      D first direction eps last t sent w pm publicInput Pol) :
    (traceOf (stackedWitness Pol gamma (evalEq beta) logMemory
        (Nat.log2 program.bytecode.length - 4) (wh3 he hx hp)) logMemory
        (Nat.log2 program.bytecode.length - 4) he hx hp).execution.Valid Poseidon.permute program
      publicInput := by
  have hts : (wh3 he hx hp).map (·.1) = tables := rfl
  obtain ⟨hmem, hlb, hh⟩ := le_logupNVars logMemory (Nat.log2 program.bytecode.length - 4)
    (wh3 he hx hp)
  have hsound := piop_sound_stacked_zk hlogup hts hbeta hbytecode hpad pad hzero hD rfl hn
    heps hrel hclaim hrounds hfinal hlen hall (drawOrder claims.gkrPoint.length)
    (fun i hi => mem_drawOrder hi)
  obtain ⟨g0, g0', g1, g2, g3, g4, g5⟩ := hgood
  obtain ⟨hrows, hbal⟩ := hsound.2 g0 g0' g1 g2
  have hnodup : ((wh3 he hx hp).map (·.1.name)).Nodup := wh3_nodup he hx hp
  obtain ⟨hz, _, _, hfound, _⟩ := id hlogup
  rw [← hz] at hmem hlb hh
  -- the statements, on the values the forms stand for
  have hall' : ∀ st ∈ globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4)
      (wh3 he hx hp) (claimsSem (LinearSem.pads pad) claims) (rounds.map (·.2))
      ((lineForms direction (direction + w.length) sent.length
        (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
          (powers alpha (tables.map (·.nConstraints)).sum)) sent t w).1.map
        (LinearSem.pads pad).sem) pm
      (evalMultilinearByEvals (publicInput.map EF.ofBase) pm), st.Holds Pol := by
    intro st hst
    rw [← globalStatements_sem] at hst
    obtain ⟨st', hst', rfl⟩ := List.mem_map.mp hst
    exact hall st' hst'
  obtain ⟨-, -, -, -, -, hpmEval, hpc⟩ := statements_sound gamma (evalEq beta) hall' hnodup
    (by simp [lineForms, hlen]) (by simpa [claimsSem] using hfound.length_eq.symm) hmem hlb
    fun x hx' => ⟨hh x hx', by
      rw [List.length_map, hrounds]
      exact hn x hx'⟩
  obtain ⟨hfirst, hlast⟩ := hpc (executionTable, he) (by simp [wh3]) rfl
  have hsize : program.code.size = 2 ^ (Nat.log2 program.bytecode.length - 4) := by
    have := length_bytecode program
    rw [hbytecode, pow_add] at this
    omega
  have hblock : blockAt Pol pm.length 0 = publicInput.map EF.ofBase := by
    by_contra hne
    exact evalML_ne (length_blockAt Pol pm.length 0)
      (by rw [List.length_map, hpub, hpm]; rfl) hne (g5 hne) hpmEval.symm
  refine stacked_valid (gamma := gamma) (beta := beta) hwf hbase hlog hlog' (le_trans (le_max_right _ _) hpad) hhe hhx hhp
    (fun y hy => le_trans (le_trans (wh3_le_max he hx hp y hy) (le_max_left _ _)) hpad) hsize
    (fun x hx' k hk hkn r hr => hrows x hx' k hk hkn (g3 x hx' k hk hkn) r hr)
    (by_contra fun hnb => hnb (hbal (g4 hnb).1 (g4 hnb).2)) hfirst hlast hpub fun i hi => ?_
  have hi8 : i < 2 ^ pm.length := by
    rw [hpm]
    rw [hpub] at hi
    exact hi
  have := blockAt_getD Pol pm.length 0 i
  rw [hblock, ite_eq_left hi8, Nat.zero_mul, Nat.zero_add] at this
  rw [← this]
  simp [List.getD, hi]

/-- **A masked run's facts give a valid execution**, on pads on which the ledger's checks
hold. -/
theorem run_valid_zk (hπ : PermWF π) {program : Program} (hwf : program.WellFormed)
    {publicInput : List F} {gamma alpha : EF} {beta : List EF} {logMemory he hx hp : ℕ}
    {l l' : Ledger} {s s' : State} {claims : LogupClaims Affine}
    (h : RetZ (verifyLogupZk π gamma beta (evalEq beta) logMemory program.bytecode
      (wh3 he hx hp)) l s claims l' s')
    (hs : WF s) (hbeta : beta.length = 4)
    -- the sizes
    (hlog : 16 ≤ logMemory) (hlog' : logMemory ≤ 26)
    (hhe : he ≤ 26) (hhx : hx ≤ 22) (hhp : hp ≤ 22)
    (hbytecode : program.bytecode.length = 2 ^ (Nat.log2 program.bytecode.length - 4 + 4))
    (hpad : max (((wh3 he hx hp).map (·.2)).foldl max 0) (Nat.log2 program.bytecode.length - 4)
      ≤ logMemory)
    -- the pads, on which LogUp's checks hold
    (pad : ℕ → EF) (hzero : ∀ r ∈ l'.relations, padEval pad r = 0)
    -- the AIR's masked sumcheck and line
    {n D first direction : ℕ} {eps value last t : EF} {rounds : List (List EF × EF)}
    {sent w : List EF} (hD : ∀ x ∈ wh3 he hx hp, x.1.airDegree + 1 ≤ D)
    (hn : ∀ x ∈ wh3 he hx hp, x.2 ≤ n) (heps : eps ≠ 0)
    (hrel : eps * padEval pad (airInitialSum claims gamma
        (powers alpha (tables.map (·.nConstraints)).sum))
      + cubeSum n (maskFn pad first D) - value = 0)
    (hclaim : sumcheckClaim value rounds = some last) (hrounds : rounds.length = n)
    (hfinal : eps⁻¹ * (last - maskFn pad first D (rounds.map (·.2)))
      - (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
          (powers alpha (tables.map (·.nConstraints)).sum) w
        - Verifier.dotProduct (lineHidden pad (direction + w.length) sent)
          ((powers t (sent.length + 1)).drop 1)) = 0)
    (hlen : w.length = ((wh3 he hx hp).map width).sum)
    -- the public input
    {pm : List EF} (hpm : pm.length = 3) (hpub : publicInput.length = publicInputLen)
    -- the polynomial
    {nv : ℕ} {Pol : List EF} (hbase : ∀ i, IsBase (Pol.getD i 0))
    (hall : ∀ st ∈ globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4)
        (wh3 he hx hp) claims (rounds.map (·.2))
        (lineForms direction (direction + w.length) sent.length
          (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
            (powers alpha (tables.map (·.nConstraints)).sum)) sent t w).1 pm
        (evalMultilinearByEvals (publicInput.map EF.ofBase) pm),
      (stmtSem (LinearSem.pads pad) st).Holds Pol) :
    ∃ τ : ZkGkrTranscript, (τ.top pad = 0 ∧ ∃ num den, τ.Ok pad (claims.gkrPoint, num, den)) ∧
      (GoodZk pad τ gamma alpha beta logMemory program.bytecode (wh3 he hx hp) claims rounds D
        first direction eps last t sent w pm publicInput Pol →
        ValidExecution Poseidon.permute program publicInput) := by
  have hts : (wh3 he hx hp).map (·.1) = tables := rfl
  have hshape : ∀ x ∈ wh3 he hx hp, TableShape x.1 := fun x hx' =>
    (tables_shape _ (hts ▸ List.mem_map_of_mem hx')).1
  have h5 : 5 ≤ logupNVars logMemory (Nat.log2 program.bytecode.length - 4) (wh3 he hx hp) := by
    have := le_logupNVars logMemory (Nat.log2 program.bytecode.length - 4) (wh3 he hx hp)
    omega
  obtain ⟨τ, rels, hrels, hlogup⟩ := logupOkZk_of_ret π hπ h hs hshape h5
  have hzero' : ∀ r ∈ rels, padEval pad r = 0 := fun r hr =>
    hzero r (by rw [hrels]; exact List.mem_append_right _ hr)
  obtain ⟨-, -, -, -, -, hτ⟩ := id hlogup
  obtain ⟨htop, hok⟩ := hτ pad hzero'
  exact ⟨τ, ⟨htop, _, _, hok⟩, fun hgood => ⟨_, run_valid_zk_for hwf hlogup hbeta hlog hlog' hhe
    hhx hhp hbytecode hpad pad hzero' hD hn heps hrel hclaim hrounds hfinal hlen hpm hpub hbase
    hall hgood⟩⟩

/-- The verification of a masked proof, from the mode's observation on: `verifyExecutionM`
after its sponge is started, with the masked proof's branch. -/
def zkTail (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
    (profile : Option Profile) (bytecode publicInput : List F) : VerifierM m Unit := do
  let zkWhir := profile.any (·.zkWhir)
  let bytecodeLogSize := Nat.log2 bytecode.length - 4
  observeMany π zkPiopModeObservation
  observeMany π publicInput
  let dims ← nextBaseScalars π (2 + tables.length)
  let logInvRate := (dims.getD 0 0).val
  let logMemory := (dims.getD 1 0).val
  let heights := (dims.drop 2).map (·.val)
  let withHeights := List.zip tables heights
  let tallest := heights.foldl max 0
  require (profile.all (·.logInvRate == logInvRate))
  require (16 ≤ logMemory && logMemory ≤ 26)
  require (8 ≤ bytecodeLogSize && bytecodeLogSize ≤ 22)
  require (max tallest bytecodeLogSize ≤ logMemory)
  require (withHeights.all fun (t, h) => 8 ≤ h && h ≤ t.maxLogHeight)
  let entries := 2 * 2 ^ logMemory + 2 ^ max bytecodeLogSize tallest
    + (withHeights.map fun (t, h) => t.nColumns * 2 ^ h).foldl (· + ·) 0
  let padCells := zkPadCells logMemory bytecodeLogSize withHeights
  let stackedNVars := log2Ceil (entries + padCells)
  require (profile.all (·.fits stackedNVars))
  let some cfg := whirConfig logInvRate stackedNVars | failure
  require (cfg.logInvRate == logInvRate && cfg.numVariables == stackedNVars)
  require (profile.all fun p =>
    cfg.firstFoldingFactor == p.firstFoldingFactor
      && cfg.subsequentFoldingFactor == p.subsequentFoldingFactor
      && cfg.rsDomainInitialReductionFactor == p.rsDomainInitialReductionFactor
      && cfg.maxNumVariablesToSendCoeffs == p.maxNumVariablesToSendCoeffs)
  require (log2Ceil entries + logInvRate ≤ 24 + cfg.firstFoldingFactor)
  let commitment ← WhirCommitment.parse π stackedNVars (if zkWhir then 0 else cfg.commitmentOodSamples)
  let padZeta ← sampleEFs π zkPadVars
  duplex π
  let gamma ← sampleEF π
  duplex π
  let beta ← sampleEFs π 4
  let betaEq := evalEq beta
  let nConstraints := (tables.map (·.nConstraints)).foldl (· + ·) 0
  let degree := (tables.map (·.airDegree + 1)).foldl max 0
  let nColumns := (tables.map fun t => t.nColumns + t.nShift).foldl (· + ·) 0
  let run : ZkM m (List (Statement Affine) × List EF × EF) := do
    let claims ← verifyLogupZk π gamma beta betaEq logMemory bytecode withHeights
    let alpha ← (sampleEF π : VerifierM m EF)
    let alphaPowers := powers alpha nConstraints
    let (scPoint, summand) ← zkSumcheck π tallest degree (airInitialSum claims gamma alphaPowers)
    let (colForms, image) ← line π nColumns (degree - 1)
      (airFinalValue withHeights claims.gkrPoint scPoint betaEq alphaPowers)
    assertZero (Affine.combine [(1, summand), (0 - 1, image)])
    let publicMemoryPoint ← (sampleEFs π 3 : VerifierM m (List EF))
    let publicMemoryEval := evalMultilinearByEvals (publicInput.map EF.ofBase) publicMemoryPoint
    let statements := globalStatements stackedNVars logMemory bytecodeLogSize withHeights claims
      scPoint colForms publicMemoryPoint publicMemoryEval
    let (covector, target) ← finish π
    pure (statements, covector, target)
  let ((statements, covector, target), _) ← run.run {}
  let pads : PadClaim :=
    { firstCell := 2 ^ stackedNVars - padCells, zeta := padZeta, covector, target,
      corrections := statementCorrections statements }
  let _ ← verifyZkWhir π cfg commitment.root (statements.map (·.constants)) (some pads)
  fullyConsumed

/-- A verification that returns has checked the profile. -/
theorem ret_verifyExecution_valid
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    {bytecode publicInput : List F} {proof : Proof} {s s' : State} {u : Unit}
    (h : Ret (verifyExecutionM π whirConfig profile bytecode publicInput proof) s u s') :
    profile.all (·.valid) = true := by
  unfold verifyExecutionM at h
  rw [ret_bind] at h
  obtain ⟨_, _, hv, -⟩ := h
  rw [ret_require] at hv
  exact hv.1

set_option maxHeartbeats 2000000 in
/-- **A masked proof is verified by `zkTail`**, from some state. -/
theorem ret_verifyExecution_zk
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = true) {bytecode publicInput : List F} {proof : Proof}
    {s s' : State} {u : Unit}
    (h : Ret (verifyExecutionM π whirConfig profile bytecode publicInput proof) s u s') :
    bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4) ∧ publicInput.length = 8
      ∧ ∃ s₁, Ret (zkTail π whirConfig profile bytecode publicInput) s₁ u s' := by
  unfold verifyExecutionM at h
  simp only [hzk, ↓reduceIte] at h
  rw [ret_bind] at h
  obtain ⟨_, _, -, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨_, _, hbc, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨_, _, hpub, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨_, _, -, h⟩ := h
  rw [ret_bind] at h
  obtain ⟨_, _, -, h⟩ := h
  rw [ret_require] at hbc hpub
  refine ⟨?_, by simpa using hpub.1, ?_⟩
  · have := hbc.1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rw [Nat.sub_add_cancel this.2]
    exact this.1
  · cases profile with
    | none => simp at hzk
    | some p =>
      simp only [] at h
      rw [ret_bind] at h
      obtain ⟨_, _, -, h⟩ := h
      rw [ret_bind] at h
      obtain ⟨_, _, -, h⟩ := h
      obtain ⟨t', h⟩ := ret_skip h
      exact ⟨t', by unfold zkTail; simp only []; exact h⟩

set_option maxHeartbeats 4000000 in
/-- **What `zkTail` returning gives**: the hiding opening's verifier returned on the statements'
constants and a claim on the pads, and of any pads and any polynomial over the base field such
that the claim on the pads holds and the statements hold read through the pads, no challenge
being bad, the program has a valid execution. -/
theorem zkTail_valid (hπ : PermWF π)
    {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig} {profile : Option Profile}
    {program : Program} (hwf : program.WellFormed) {publicInput : List F}
    (hpub : publicInput.length = publicInputLen)
    (hbytecode : program.bytecode.length = 2 ^ (Nat.log2 program.bytecode.length - 4 + 4))
    {s s' : State} {u : Unit}
    (h : Ret (zkTail π whirConfig profile program.bytecode publicInput) s u s') :
    ∃ (nv logMemory he hx hp : ℕ) (gamma alpha : EF) (beta : List EF)
      (claims : LogupClaims Affine) (rounds : List (List EF × EF)) (D first direction : ℕ)
      (eps last t eta : EF) (sent w pm : List EF) (ledger : Ledger) (cfg : WhirConfig)
      (root : List F) (padZeta : List EF) (padCells : ℕ) (s₁ s₂ : State) (r : List EF),
      Ret (verifyZkWhir π cfg root
        ((globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4) (wh3 he hx hp)
          claims (rounds.map (·.2))
          (lineForms direction (direction + w.length) sent.length
            (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
              (powers alpha (tables.map (·.nConstraints)).sum)) sent t w).1 pm
          (evalMultilinearByEvals (publicInput.map EF.ofBase) pm)).map (·.constants))
        (some { firstCell := 2 ^ nv - padCells, zeta := padZeta,
                covector := (finishOut ledger eta).1.toList, target := (finishOut ledger eta).2,
                corrections := statementCorrections
                  (globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4)
                    (wh3 he hx hp) claims (rounds.map (·.2))
                    (lineForms direction (direction + w.length) sent.length
                      (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2))
                        (evalEq beta) (powers alpha (tables.map (·.nConstraints)).sum))
                      sent t w).1 pm
                    (evalMultilinearByEvals (publicInput.map EF.ofBase) pm)) })) s₁ r s₂
      ∧ ∀ (pad : ℕ → EF) (Pol : List EF), (∀ i, ledger.next ≤ i → pad i = 0) →
        padDot pad (finishOut ledger eta).1 = (finishOut ledger eta).2 →
        eta ∉ coeffsBad (ledger.relations.map (padEval pad))
          (List.replicate ledger.relations.length 0) →
        (∀ i, IsBase (Pol.getD i 0)) →
        (∀ st ∈ globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4)
            (wh3 he hx hp) claims (rounds.map (·.2))
            (lineForms direction (direction + w.length) sent.length
              (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
                (powers alpha (tables.map (·.nConstraints)).sum)) sent t w).1 pm
            (evalMultilinearByEvals (publicInput.map EF.ofBase) pm),
          (stmtSem (LinearSem.pads pad) st).Holds Pol) →
        ∃ τ : ZkGkrTranscript,
          (τ.top pad = 0 ∧ ∃ num den, τ.Ok pad (claims.gkrPoint, num, den)) ∧
          (GoodZk pad τ gamma alpha beta logMemory program.bytecode (wh3 he hx hp) claims rounds D
            first direction eps last t sent w pm publicInput Pol →
            ValidExecution Poseidon.permute program publicInput) := by
  unfold zkTail at h
  simp only [ret_bind, ret_require] at h
  obtain ⟨_, s0, -, _, s1, hobs, dims, s2, hdims, _, _, ⟨-, rfl⟩, _, _, ⟨hlm, rfl⟩, _, _,
    ⟨-, rfl⟩, _, _, ⟨hmax, rfl⟩, _, _, ⟨hheights, rfl⟩, _, _, ⟨-, rfl⟩, hrest⟩ := h
  have hs1 : WF s1 := ret_observeMany_pos π hπ (by rw [hpub]; decide) hobs
  obtain ⟨hdl, hwf2⟩ := ret_readPadded π hπ hdims
  have hs2 := hwf2 hs1
  split at hrest
  · next cfg hcfg =>
    simp only [ret_bind, ret_require] at hrest
    obtain ⟨_, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, commitment, s3, hcommit, padZeta, s3',
      -, _, s3'', hdup0, gamma, s4, hgamma, _, s5, hdup, beta, s6, hbeta, hrest⟩ := hrest
    have hs4 := ret_sampleEF π hπ hgamma (ret_observe π hπ hdup0)
    have hs5 : WF s5 := ret_observe π hπ hdup
    obtain ⟨hbl, hs6⟩ := ret_sampleEFs π hπ hbeta hs5
    obtain ⟨⟨⟨statements, covector, target⟩, lfin⟩, s7, hrun, r, s8, hopen, -⟩ := hrest
    change RetZ _ {} s6 (statements, covector, target) lfin s7 at hrun
    simp only [retZ_bind, retZ_lift, retZ_pure, retZ_assertZero] at hrun
    obtain ⟨claims, _, t1, hlogup, alpha, l1, t2, ⟨-, rfl⟩, ⟨scPoint, summand⟩, l2, t3, hsc,
      ⟨colForms, image⟩, l3, t4, hline, _, l4, _, ⟨rfl, rfl⟩, pm, _, t5, ⟨hpm, rfl⟩,
      ⟨cov, tgt⟩, l5, t6, hfin, hout, rfl, rfl⟩ := hrun
    obtain ⟨ht3, eps, value, last, rounds, hn0, heps, hrounds, -, hclaim, hscout, hrel2⟩ :=
      retZ_zkSumcheck π hπ hsc
    obtain ⟨ht4, hrel3, sent, t, w, -, hwlen, hforms⟩ := retZ_line π hπ hline ht3
    obtain ⟨hpml, -⟩ := ret_sampleEFs π hπ hpm ht4
    obtain ⟨rfl, eta, hfinout⟩ := retZ_finish π hfin
    rw [← hwlen] at hforms
    simp only [Prod.mk.injEq] at hscout hout hfinout
    obtain ⟨rfl, rfl⟩ := hscout
    obtain rfl : colForms = _ := congrArg Prod.fst hforms
    obtain rfl : image = _ := congrArg Prod.snd hforms
    obtain ⟨rfl, rfl⟩ := hfinout
    obtain ⟨rfl, rfl, rfl⟩ := hout
    -- the dimensions
    obtain ⟨d0, d1, he, hx, hp, rfl⟩ : ∃ a b c d e, dims = [a, b, c, d, e] := by
      match dims, hdl with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    have e1 : executionTable.maxLogHeight = 26 := rfl
    have e2 : extensionTable.maxLogHeight = 22 := rfl
    have e3 : poseidonTable.maxLogHeight = 22 := rfl
    have hh : ((decide (8 ≤ he.val) && decide (he.val ≤ executionTable.maxLogHeight))
        && ((decide (8 ≤ hx.val) && decide (hx.val ≤ extensionTable.maxLogHeight))
          && ((decide (8 ≤ hp.val) && decide (hp.val ≤ poseidonTable.maxLogHeight)) && true)))
        = true := hheights
    simp only [e1, e2, e3, Bool.and_eq_true, decide_eq_true_eq, and_true] at hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlm
    refine ⟨_, d1.val, he.val, hx.val, hp.val, gamma, alpha, beta, claims, rounds,
      List.foldl max 0 (List.map (fun x => x.airDegree + 1) tables), l1.next, l2.next, eps, last,
      t, eta, sent, w, pm, _, cfg, commitment.root, padZeta, _, s7, s8, r, hopen,
      fun pad Pol hpad hclaimPad heta hbase hall => ?_⟩
    -- every check of the ledger holds on the pads
    have hzero := finish_sound pad _ hpad eta hclaimPad heta
    have hz1 : ∀ r ∈ l1.relations, padEval pad r = 0 := fun r hr => hzero r (by
      show r ∈ l3.relations ++ _
      rw [hrel3, hrel2]
      simp [hr])
    have hc1 := hzero _ (by
      show _ ∈ l3.relations ++ _
      rw [hrel3, hrel2]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    have hc2 := hzero _ (List.mem_append_right l3.relations List.mem_cons_self)
    rw [padEval_combine] at hc1 hc2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, padEval_const,
      padEval_maskSum pad _ _ hn0, padEval_unmask, padEval_lineImage] at hc1 hc2
    have hN : List.foldl (fun x1 x2 => x1 + x2) 0 (List.map (fun x => x.nConstraints) tables)
        = (tables.map (·.nConstraints)).sum := by rfl
    have hT : List.foldl max 0 (List.map (fun x : F => x.val) (List.drop 2 [d0, d1, he, hx, hp]))
        = ((wh3 he.val hx.val hp.val).map (·.2)).foldl max 0 := rfl
    have hW : tables.zip (List.map (fun x : F => x.val) (List.drop 2 [d0, d1, he, hx, hp]))
        = wh3 he.val hx.val hp.val := rfl
    rw [hN, hT] at hc1
    rw [hN, hW] at hc2
    exact run_valid_zk π hπ hwf hlogup hs6 hbl hlm.1 hlm.2 hh.1.2 hh.2.1.2 hh.2.2.2 hbytecode
      (of_decide_eq_true hmax) pad hz1
      (fun x hx' => by
        simp only [wh3, List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl | rfl
        · exact (by decide : executionTable.airDegree + 1
            ≤ List.foldl max 0 (List.map (fun x => x.airDegree + 1) tables))
        · exact (by decide : extensionTable.airDegree + 1
            ≤ List.foldl max 0 (List.map (fun x => x.airDegree + 1) tables))
        · exact (by decide : poseidonTable.airDegree + 1
            ≤ List.foldl max 0 (List.map (fun x => x.airDegree + 1) tables)))
      (wh3_le_max _ _ _) heps (by linear_combination hc1) hclaim hrounds
      (by linear_combination hc2) (hwlen.trans (by rfl)) hpml hpub hbase hall
  · exact absurd hrest (not_ret_failure _ _ _)

/-- **An accepted masked proof, pads and a polynomial the hiding opening binds, and no bad
challenge: a valid execution.** If the verifier accepts a proof of a well-formed program in a
mode that masks the proof, then the hiding opening's verifier returned on the statements'
constants and the claim on the pads `finish` leaves, and of any pads (zero past those the ledger
counts) and any polynomial over the base field such that the claim on the pads holds and the
statements hold read through the pads, `eta` not being bad for the ledger's checks and no
challenge bad for the witness the polynomial holds (`GoodZk`), the program has a valid execution
on the public input. -/
theorem verifier_valid_zk (hπ : PermWF π) {whirConfigs : WhirConfigs} {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = true) {program : Program} (hwf : program.WellFormed)
    {publicInput : List F} {proof : Proof}
    (h : MonadSupport.mayReturn (verifier π whirConfigs profile program publicInput proof) true) :
    ∃ (nv logMemory he hx hp : ℕ) (gamma alpha : EF) (beta : List EF)
      (claims : LogupClaims Affine) (rounds : List (List EF × EF)) (D first direction : ℕ)
      (eps last t eta : EF) (sent w pm : List EF) (ledger : Ledger) (cfg : WhirConfig)
      (root : List F) (padZeta : List EF) (padCells : ℕ) (s₁ s₂ : State) (r : List EF),
      Ret (verifyZkWhir π cfg root
        ((globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4) (wh3 he hx hp)
          claims (rounds.map (·.2))
          (lineForms direction (direction + w.length) sent.length
            (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
              (powers alpha (tables.map (·.nConstraints)).sum)) sent t w).1 pm
          (evalMultilinearByEvals (publicInput.map EF.ofBase) pm)).map (·.constants))
        (some { firstCell := 2 ^ nv - padCells, zeta := padZeta,
                covector := (finishOut ledger eta).1.toList, target := (finishOut ledger eta).2,
                corrections := statementCorrections
                  (globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4)
                    (wh3 he hx hp) claims (rounds.map (·.2))
                    (lineForms direction (direction + w.length) sent.length
                      (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2))
                        (evalEq beta) (powers alpha (tables.map (·.nConstraints)).sum))
                      sent t w).1 pm
                    (evalMultilinearByEvals (publicInput.map EF.ofBase) pm)) })) s₁ r s₂
      ∧ ∀ (pad : ℕ → EF) (Pol : List EF), (∀ i, ledger.next ≤ i → pad i = 0) →
        padDot pad (finishOut ledger eta).1 = (finishOut ledger eta).2 →
        eta ∉ coeffsBad (ledger.relations.map (padEval pad))
          (List.replicate ledger.relations.length 0) →
        (∀ i, IsBase (Pol.getD i 0)) →
        (∀ st ∈ globalStatements nv logMemory (Nat.log2 program.bytecode.length - 4)
            (wh3 he hx hp) claims (rounds.map (·.2))
            (lineForms direction (direction + w.length) sent.length
              (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
                (powers alpha (tables.map (·.nConstraints)).sum)) sent t w).1 pm
            (evalMultilinearByEvals (publicInput.map EF.ofBase) pm),
          (stmtSem (LinearSem.pads pad) st).Holds Pol) →
        ∃ τ : ZkGkrTranscript,
          (τ.top pad = 0 ∧ ∃ num den, τ.Ok pad (claims.gkrPoint, num, den)) ∧
          (GoodZk pad τ gamma alpha beta logMemory program.bytecode (wh3 he hx hp) claims rounds D
            first direction eps last t sent w pm publicInput Pol →
            ValidExecution Poseidon.permute program publicInput) := by
  unfold verifier verifyExecution at h
  rw [MonadSupport.mayReturn_bind] at h
  obtain ⟨r, hr, hpure⟩ := h
  rw [MonadSupport.mayReturn_pure] at hpure
  obtain ⟨⟨u, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hpure.symm
  obtain ⟨hbc, hpub, s₁, htail⟩ := ret_verifyExecution_zk π hzk hr
  exact zkTail_valid π hπ hwf hpub hbc htail

end ZkLeanVM
