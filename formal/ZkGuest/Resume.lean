module

public import ZkGuest.ReaderMaskedResume

@[expose] public section

/-!
# Resuming the statement verifier at the first commitment and at LogUp

The continuation comes from unfolding `verifyExecutionM`. Its code and
the initial capacity are independent of the proof supplied to the VM.
-/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM.Guest

def hashChunks (profile : Profile) (chunks : List (List F)) : VerifierM Id (List F) := do
  let root ← spongeHash (m := Id) Poseidon.permute chunks
  let cap ← compress (m := Id) Poseidon.permute root snarkDomainSep
  compress (m := Id) Poseidon.permute cap profile.encoding

def initialCapacity (profile : Profile) (code : List F) : VerifierM Id (List F) :=
  hashChunks profile (chunks8 code)

private theorem pure_capacity (profile : Profile) {code : List F} (hc : code.length = 2 ^ 21) :
    ∃ v, initialCapacity profile code = pure v := by
  have size : ((2 ^ 21 : ℕ) % rate == 0 && (2 ^ 21 : ℕ) > 0) = true := rfl
  simp only [initialCapacity, hashChunks, spongeHash, compress, ZkLeanVM.Fs.chunks8_total',
    hc, require, size, ↓reduceIte, pure_bind]
  erw [List.foldlM_pure (m := VerifierM Id) (f := fun (full chunk : List F) =>
    Poseidon.permute (full.take capacity ++ chunk))]
  apply Exists.intro
  rfl

theorem chunks_prepend {xs : List F} (hx : xs.length = 8) (ys : List F) :
    chunks8 (xs ++ ys) = xs :: chunks8 ys := by
  cases ys with
  | nil =>
    have hn : xs.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by rintro rfl; contradiction)
    rw [List.append_nil, chunks8, dite_eq_left (show xs.length ≤ rate from hx.le), hn, chunks8]
    rfl
  | cons y ys =>
    rw [chunks8, dite_eq_right (by simp [hx, rate]), rate, List.take_left' hx, List.drop_left' hx]

/-- Each instruction spans exactly two chunks. Splitting each row separately
avoids recomputing the length of every suffix of the entire bytecode. -/
def codeChunks (program : Program) : List (List F) :=
  program.code.toList.flatMap fun i =>
    let row := i.columns.toList ++ [0, 0, 0, 0]
    [row.take 8, row.drop 8]

theorem codeChunks_eq (program : Program) : chunks8 program.bytecode = codeChunks program := by
  unfold Program.bytecode codeChunks
  induction program.code.toList with
  | nil => rw [List.flatMap_nil, List.flatMap_nil, chunks8]; rfl
  | cons i is ih =>
    let r := i.columns.toList ++ [0, 0, 0, 0]
    rw [List.flatMap_cons, List.flatMap_cons]
    conv => lhs; arg 1; lhs; change r; rw [← List.take_append_drop 8 r]
    rw [List.append_assoc, chunks_prepend (xs := r.take 8) rfl,
      chunks_prepend (xs := r.drop 8) rfl, ih]
    rfl

/-- Computing the capacity needs no proof data. `capacityFor_eq` justifies
the empty transcript for any reader target of the compiled size. -/
def capacityFor (p : Profile) (program : Program) : Option (List F) :=
  let s := State.start [] ⟨#[], []⟩
  ((hashChunks p (codeChunks program)).run s).run.map Prod.fst

/-- The three fixed computations depend on the compiled programs, independently
of the proof and of the frame that passes a capacity to a child reader. -/
abbrev CapacitiesMatch (lift : Program) (steps : Fin 2 → Program)
    (liftCap : List F) (stepCap : Fin 2 → List F) : Prop :=
  capacityFor liftProfile lift = some liftCap ∧
    ∀ i, capacityFor stepProfile (steps i) = some (stepCap i)

theorem capacityFor_eq {profile : Profile} {program : Program} {cap : List F}
    (hc : program.bytecode.length = 2 ^ 21) :
    capacityFor profile program = some cap ↔ initialCapacity profile program.bytecode = pure cap := by
  obtain ⟨v, hv⟩ := pure_capacity profile hc
  rw [capacityFor, ← codeChunks_eq, ← initialCapacity, hv]
  change some v = some cap ↔ _
  constructor
  · rintro h
    rw [Option.some.inj h]
  · intro h
    exact congrArg (fun m : VerifierM Id (List F) =>
      (m.run (State.start [] ⟨#[], []⟩)).run.map Prod.fst) h

private theorem pass {b : Bool} {k : Unit → VerifierM Id Unit} {v : VerifierM Id Unit}
    (h : b = true) (hk : k () = v) : (require b >>= k) = v := by
  rw [h, require, ite_eq_left rfl, pure_bind]
  exact hk

/-- Both cuts are equations of verifier computations. In particular the
row selection and dimension guards lie between them. -/
def Continuation (masked : Bool) (code x : List F)
    (tail : WhirCommitment → VerifierM Id Unit) : Prop :=
  let p := if masked then stepProfile else liftProfile
  let cfg := if masked then stepConfig else liftConfig
  ∃ body : List F → VerifierM Id Unit,
    (∀ proof, verifyExecutionM (m := Id) Poseidon.permute (row cfg) (some p) code x proof =
      (do
        let cap ← initialCapacity p code
        set (State.start cap proof)
        let dims ← readDimensions (some p) x
        body dims)) ∧
    body ((dimensions masked).take 5) =
      (WhirCommitment.parse (m := Id) Poseidon.permute cfg.numVariables
        (if p.zkWhir then 0 else cfg.commitmentOodSamples) >>= tail)

abbrev LineData := List EF × EF × List EF

abbrev LineTail := WhirCommitment → List EF → EF → List EF → LineData → VerifierM Id Unit

/-- The top line in the masked quotient sends 32 coefficients, draws one
scalar, then sends 64 values. Allocation only updates the pad ledger. -/
def topLine : VerifierM Id LineData := do
  let sent ← nextEFs Poseidon.permute 32
  let t ← sampleEF Poseidon.permute
  let values ← nextEFs Poseidon.permute 64
  pure (sent, t, values)

def throughLine (k : LineTail) (w : WhirCommitment) : Rest := fun pad gamma beta =>
  topLine >>= k w pad gamma beta

abbrev BusTail := WhirCommitment → EF → List EF → (EF × List EF × EF × EF) → VerifierM Id Unit

abbrev ColumnData := LogupClaims EF × EF × EF

abbrev AirTail := WhirCommitment → EF → List EF → LogupClaims EF → VerifierM Id Unit

def liftTables : List (Table × ℕ) := tables.zip [18, 17, 14]

def airColumns : VerifierM Id (List EF) := do
  let mut cols : List EF := []
  for t in tables do
    cols := cols ++ (← nextEFs Poseidon.permute (t.nColumns + t.nShift))
  pure cols

def airRounds (gamma : EF) (claims : LogupClaims EF) : VerifierM Id (EF × List EF × EF) := do
  let a ← sampleEF Poseidon.permute
  let result ← verifySumcheck Poseidon.permute (airInitialSum claims gamma (powers a 145)) 18 11 0
  pure (a, result)

abbrev OpenData := List EF × List EF × List EF

def readAir (gamma : EF) (beta : List EF) (claims : LogupClaims EF) : VerifierM Id OpenData := do
  let (a, point, value) ← airRounds gamma claims
  let cols ← airColumns
  require (airFinalValue liftTables claims.gkrPoint point (evalEq beta) (powers a 145) cols == value)
  let publicPoint ← sampleEFs Poseidon.permute 3
  pure (point, cols, publicPoint)

def whirTail (x : List F) (w : WhirCommitment) (claims : LogupClaims EF)
    (data : OpenData) : VerifierM Id Unit := do
  let publicValue := evalMultilinearByEvals (x.map EF.ofBase) data.2.2
  let stmts := globalStatements 24 19 17 liftTables claims data.1 data.2.1 data.2.2 publicValue
  verifyWhir Poseidon.permute liftConfig w stmts
  fullyConsumed

def checkAir (x : List F) : AirTail := fun w gamma beta claims =>
  readAir gamma beta claims >>= whirTail x w claims

def afterColumns (k : AirTail) (w : WhirCommitment) (gamma : EF) (beta : List EF)
    (r : EF × List EF × EF × EF) (values : ColumnData) : VerifierM Id Unit := do
  require (values.2.1 == r.2.2.1 && values.2.2 == r.2.2.2)
  let claims ← pure values.1
  k w gamma beta claims

def throughColumns (code : List F) (k : AirTail) : BusTail := fun w gamma beta r =>
  logupClaims (nextEFs Poseidon.permute) gamma beta (evalEq beta) 19 code liftTables r.2.1 >>=
    fun values => afterColumns k w gamma beta r values

/-- In the unmasked profile the fraction sum must vanish before the bus claims are read. -/
def throughQuotient (k : BusTail) (w : WhirCommitment) : Rest := fun _ gamma beta => do
  let r ← verifyGkrQuotient Poseidon.permute 23
  require (r.1 == 0)
  k w gamma beta r

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem continuation_staged (masked : Bool) {code x : List F}
    (hc : code.length = 2 ^ 21) (hx : x.length = 8) :
    if masked then Continuation true code x
      (fun w => beforeLogUp true (Masked.throughGkr code x w))
    else Continuation false code x
      (fun w => beforeLogUp false (throughQuotient (throughColumns code (checkAir x)) w)) := by
  have size : (code.length == 2 ^ Nat.log2 code.length && 4 ≤ Nat.log2 code.length) = true := by
    rw [hc]
    rfl
  let p := if masked then stepProfile else liftProfile
  have valid : (some p).all (·.valid) = true := by cases masked <;> rfl
  have hw : (some p).any (·.zkWhir) = masked := by cases masked <;> rfl
  have hp : (some p).any (·.zkPiop) = masked := by cases masked <;> rfl
  dsimp only [p] at valid hw hp
  cases masked
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Continuation
    simp only [Bool.false_eq_true, ↓reduceIte] at valid hw hp ⊢
    apply Exists.intro
    constructor
    · intro proof
      simp only [verifyExecutionM, valid, size, hx, beq_self_eq_true,
        show (require true : VerifierM Id Unit) = pure () from rfl,
        hw, hp, Bool.false_eq_true, ↓reduceIte, initialCapacity, hashChunks,
        readDimensions, bind_assoc, pure_bind]
      rfl
    · simp only [hc]
      repeat refine pass rfl ?_
      simp only [beforeLogUp, Bool.false_eq_true, ↓reduceIte]
      first
      | simp only [throughQuotient, throughColumns, afterColumns, verifyLogup, checkAir, readAir, airRounds,
          airColumns, whirTail, hc, bind_assoc, pure_bind]
        rfl
      | unfold Masked.throughGkr Masked.afterGkr Masked.afterColumns Masked.columns Masked.air
          Masked.opening
        simp only [verifyLogupZk, hc, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
        rfl

theorem throughGkr_line (code x : List F) :
    ∃ k, Masked.throughGkr code x = throughLine k := by
  apply Exists.intro
  funext w zeta gamma beta
  simp only [Masked.throughGkr, throughLine, verifyGkrQuotientZk, Verifier.line, alloc,
    StateT.run_bind, StateT.run_modifyGet, StateT.run_monadLift, StateT.run_pure,
    bind_assoc, pure_bind]
  rfl

theorem continuation_draws (masked : Bool) {code x : List F}
    (hc : code.length = 2 ^ 21) (hx : x.length = 8) :
    ∃ rest : WhirCommitment → Rest,
      Continuation masked code x (fun w => beforeLogUp masked (rest w)) := by
  cases masked
  · exact ⟨throughQuotient (throughColumns code (checkAir x)), continuation_staged false hc hx⟩
  · exact ⟨Masked.throughGkr code x, continuation_staged true hc hx⟩

theorem continuation (masked : Bool) {code x : List F}
    (hc : code.length = 2 ^ 21) (hx : x.length = 8) :
    ∃ tail, Continuation masked code x tail := by
  obtain ⟨_, hh⟩ := continuation_draws masked hc hx
  exact ⟨_, hh⟩

/-- The continuation is common to all completions of this proof prefix.
It need not succeed on the remaining proof. -/
def Resumes (m : Memory) (masked : Bool) (fp : F) (program : Program)
    (x cap front : List F) : Prop :=
  let p := if masked then stepProfile else liftProfile
  let cfg := if masked then stepConfig else liftConfig
  let post := cell m (fp + if masked then 98 else 40)
  ∃ tail, Continuation masked program.bytecode x tail ∧
    ∀ (proof : Proof) suffix, proof.transcript.toList = front ++ suffix →
      (verifyExecutionM (m := Id) Poseidon.permute (row cfg) (some p)
        program.bytecode x proof).run (State.start [] proof) =
      (tail (commitmentAt m fp masked)).run { State.start cap proof with
        sponge := cells m post 16, rateFresh := true, offset := if masked then 16 else 24 }

theorem Header.resume_with {m : Memory} {fp : F} {masked : Bool} {program : Program}
    (h : Header Poseidon.permute m masked fp) (hc : program.bytecode.length = 2 ^ 21)
    (eq : capacityFor (if masked then stepProfile else liftProfile) program =
      some (cells m (cell m (fp + 3)) 8))
    {tail : WhirCommitment → VerifierM Id Unit}
    (rest : Continuation masked program.bytecode (cells m (cell m (fp + 2)) 8) tail)
    (proof : Proof) (suffix : List F) (ht : proof.transcript.toList =
      cells m (cell m (fp + 6)) (if masked then 16 else 24) ++ suffix) :
    (verifyExecutionM (m := Id) Poseidon.permute (row (if masked then stepConfig else liftConfig))
      (some (if masked then stepProfile else liftProfile)) program.bytecode
      (cells m (cell m (fp + 2)) 8) proof).run (State.start [] proof) =
    (tail (commitmentAt m fp masked)).run
      { State.start (cells m (cell m (fp + 3)) 8) proof with
        sponge := cells m (cell m (fp + if masked then 98 else 40)) 16
        rateFresh := true
        offset := if masked then 16 else 24 } := by
  have hcap := (capacityFor_eq hc).mp eq
  obtain ⟨body, start, parse⟩ := rest
  have front : proof.transcript.toList.take 8 = cells m (cell m (fp + 6)) 8 := by
    rw [ht]
    cases masked
    · rw [ite_eq_right (by decide), cells_add m _ 8 16, List.append_assoc, take_cells_append]
    · rw [ite_eq_left rfl, cells_add m _ 8 8, List.append_assoc, take_cells_append]
  have first := (h.1.1.verifier (length_cells _ _ _) (length_cells _ _ _)
    (p := some (if masked then stepProfile else liftProfile))
    (by cases masked <;> rfl) (by cases masked <;> rfl) front).2
  have result := (h.verifier ht).2
  simp only [readPrefix, StateT.run_bind, first, pure_bind] at result
  simp only [start, hcap, pure_bind, StateT.run_bind, StateT.run_set, first, parse, result]

theorem Header.resume {m : Memory} {fp : F} {masked : Bool} {program : Program}
    (h : Header Poseidon.permute m masked fp) (hc : program.bytecode.length = 2 ^ 21)
    (eq : capacityFor (if masked then stepProfile else liftProfile) program =
      some (cells m (cell m (fp + 3)) 8)) :
    Resumes m masked fp program (cells m (cell m (fp + 2)) 8) (cells m (cell m (fp + 3)) 8)
      (cells m (cell m (fp + 6)) (if masked then 16 else 24)) := by
  obtain ⟨tail, rest⟩ := continuation masked hc (length_cells m (cell m (fp + 2)) 8)
  exact ⟨tail, rest, h.resume_with hc eq rest⟩

def afterDraws (m : Memory) (masked : Bool) (fp : F) (cap : List F)
    (rest : WhirCommitment → Rest) (proof : Proof) :=
  (rest (commitmentAt m fp masked) (padAt m masked fp) (gammaAt m masked fp)
    (betaAt m masked fp)).run { State.start cap proof with
      sponge := cells m (betaState m masked fp) 16
      rateFresh := false
      offset := if masked then 16 else 24 }

def Aligned (m : Memory) (masked : Bool) (fp : F) (program : Program) (x cap front : List F)
    (rest : WhirCommitment → Rest) : Prop :=
  let p := if masked then stepProfile else liftProfile
  let cfg := if masked then stepConfig else liftConfig
  cell m (betaState m masked fp + 16) = cell m (fp + 6) + natToF (if masked then 16 else 24) ∧
  Continuation masked program.bytecode x (fun w => beforeLogUp masked (rest w)) ∧
  ∀ (proof : Proof) suffix, proof.transcript.toList = front ++ suffix →
    (verifyExecutionM (m := Id) Poseidon.permute (row cfg) (some p)
      program.bytecode x proof).run (State.start [] proof) =
    afterDraws m masked fp cap rest proof

def AtLogUp (m : Memory) (masked : Bool) (fp : F) (program : Program) (x cap front : List F) : Prop :=
  ∃ rest, Aligned m masked fp program x cap front rest

theorem Header.align {m : Memory} {fp : F} {masked : Bool} {program : Program}
    (h : Header Poseidon.permute m masked fp) (hc : program.bytecode.length = 2 ^ 21)
    (eq : capacityFor (if masked then stepProfile else liftProfile) program =
      some (cells m (cell m (fp + 3)) 8))
    (zero : cells m 8 8 = List.replicate 8 0) (draws : Draws Poseidon.permute m masked fp)
    {k : WhirCommitment → Rest}
    (rest : Continuation masked program.bytecode (cells m (cell m (fp + 2)) 8)
      (fun w => beforeLogUp masked (k w))) :
    Aligned m masked fp program (cells m (cell m (fp + 2)) 8) (cells m (cell m (fp + 3)) 8)
      (cells m (cell m (fp + 6)) (if masked then 16 else 24)) k := by
  refine ⟨draws.next.trans ?_, rest, fun proof suffix ht => ?_⟩
  · let xs := cells m (cell m (fp + 6)) (if masked then 16 else 24)
    exact (h.verifier (proof := ⟨xs.toArray, []⟩) (suffix := []) (by simp [xs])).1
  · exact (h.resume_with hc eq rest proof suffix ht).trans (Draws.run zero draws rfl rfl _)

theorem Header.at_logup {m : Memory} {fp : F} {masked : Bool} {program : Program}
    (h : Header Poseidon.permute m masked fp) (hc : program.bytecode.length = 2 ^ 21)
    (eq : capacityFor (if masked then stepProfile else liftProfile) program =
      some (cells m (cell m (fp + 3)) 8))
    (zero : cells m 8 8 = List.replicate 8 0) (draws : Draws Poseidon.permute m masked fp) :
    AtLogUp m masked fp program (cells m (cell m (fp + 2)) 8) (cells m (cell m (fp + 3)) 8)
      (cells m (cell m (fp + 6)) (if masked then 16 else 24)) := by
  obtain ⟨k, rest⟩ := continuation_draws masked hc (length_cells m (cell m (fp + 2)) 8)
  exact ⟨k, h.align hc eq zero draws rest⟩

/-- A failure after the VM's draws, for every extension of its actual prefix. -/
def Stalled (m : Memory) (masked : Bool) (fp : F) (program : Program) (x cap front : List F) : Prop :=
  ∃ rest, Aligned m masked fp program x cap front rest ∧
    ∀ (proof : Proof) suffix, proof.transcript.toList = front ++ suffix →
      (afterDraws m masked fp cap rest proof).run = none

variable {m : Memory} {masked : Bool} {fp : F} {program : Program} {x cap front : List F}

theorem Aligned.accepts {rest : WhirCommitment → Rest}
    (h : Aligned m masked fp program x cap front rest)
    {proof : Proof} {suffix : List F} (ht : proof.transcript.toList = front ++ suffix) :
    verifier (m := Id) Poseidon.permute (layer masked).configs (layer masked).profile
      program x proof = true ↔ (afterDraws m masked fp cap rest proof).run ≠ none := by
  rw [← h.2.2 proof suffix ht]
  cases masked <;> exact Option.isSome_iff_ne_none

theorem AtLogUp.stalled_iff (h : AtLogUp m masked fp program x cap front) :
    Stalled m masked fp program x cap front ↔
      ¬ ∃ proof : Proof, front <+: proof.transcript.toList ∧
        verifier (m := Id) Poseidon.permute (layer masked).configs (layer masked).profile
          program x proof = true := by
  constructor
  · rintro ⟨_, align, reject⟩ ⟨proof, ⟨suffix, eq⟩, ok⟩
    exact (align.accepts eq.symm).mp ok (reject proof suffix eq.symm)
  · intro no
    obtain ⟨k, align⟩ := h
    exact ⟨k, align, fun proof suffix eq => by
      by_contra success
      exact no ⟨proof, ⟨suffix, eq.symm⟩, (align.accepts eq).mpr success⟩⟩

end ZkGuest.Reader
