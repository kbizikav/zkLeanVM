module

public import ZkLeanVM.Extract.Execution
public import ZkLeanVM.Extract.HashLog
public import ZkLeanVM.Extract.Plain
public import ZkLeanVM.Chain.Table

@[expose] public section

/-!
# Selecting a terminal execution

The public region belongs to the submitted proof. Comparing it before returning
a candidate prevents substituting another execution with different deferred claims.
-/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal ZkLeanVM.Chain

variable (backend : Decoder.Backend)

def plainExecutions (cfg : WhirConfig) (a mult lb : ℕ) (t : Array F)
    (get : List F → Fs.Word) : List Execution :=
  match readHeader t with
  | some d =>
    if d.bounded lb then
      (Plain.decode backend cfg a mult (get (firstRoot t))).map (unpack d lb)
    else []
  | none => []

theorem plainExecutions_mem {cfg : WhirConfig} {a mult lb : ℕ} {t : Array F}
    {get : List F → Fs.Word} {e : Execution}
    (ok : Plain.checks cfg a mult = true) (src : Committed cfg a lb t get e) :
    e ∈ plainExecutions backend cfg a mult lb t get ∧ e.steps ≤ maxSteps := by
  obtain ⟨d, P, bounds, size, head, close, rfl⟩ := src
  have header : readHeader t = some d := by
    unfold readHeader
    rw [ite_eq_right (Nat.not_lt.mpr size), ← head]
    rfl
  simp only [plainExecutions, header, bounds, ↓reduceIte]
  simp only [Fs.ZkHeader.bounded, decide_eq_true_eq] at bounds
  exact ⟨List.mem_map.mpr ⟨P, Plain.complete backend ok close, unpack_eq _ _ _⟩,
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) bounds.2.2.1.2) 1⟩

def checkRegion (p : Program) (b : TInput) (e : Execution) : Bool :=
  verify maxSteps p b.publicInput e &&
    (List.finRange b.region.values.length).all fun i =>
      decide (e.memory.cell (b.region.start + i.val) = b.region.values[i])

theorem checkRegion_iff (p : Program) (b : TInput) (e : Execution) :
    checkRegion p b e = true ↔ e.steps ≤ maxSteps ∧ RegionRun b.publicInput b.region p e := by
  simp only [checkRegion, Bool.and_eq_true, verify_iff, List.all_eq_true, List.mem_finRange,
    forall_const, decide_eq_true_eq, RegionRun]
  exact ⟨fun ⟨⟨bound, valid⟩, got⟩ => ⟨bound, valid, fun i hi => got ⟨i, hi⟩⟩,
    fun ⟨bound, valid, got⟩ => ⟨⟨bound, valid⟩, fun i => got i.val i.isLt⟩⟩

def terminalCandidates (cfg : WhirConfig) (mult lb : ℕ) (b : TInput) (log : HLog) :=
  let m := HashLog.index log
  plainExecutions backend cfg (certA (nodeCert cfg) 0) mult lb b.proof.transcript
    (HashLog.wordAtWidth (2 ^ cfg.factorAt 0) m)

private theorem table_at_width (m : HashLog.Index) (root : List F) (h k : ℕ) :
    Whir.tableOf (HashLog.wordAtWidth (2 ^ k) m root) h true k =
      Whir.tableOf (HashLog.word m root) h true k := by
  funext j
  simp only [Whir.tableOf, Whir.leafOf, HashLog.wordAtWidth, HashLog.read_eq,
    ↓reduceIte, Nat.one_mul]
  cases HashLog.word m root h j with
  | none => rfl
  | some xs =>
    by_cases size : xs.length = 2 ^ k <;> simp [size, Option.filter]

theorem terminalCandidates_eq (cfg : WhirConfig) (mult lb : ℕ) (b : TInput) (log : HLog) :
    terminalCandidates backend cfg mult lb b log =
      plainExecutions backend cfg (certA (nodeCert cfg) 0) mult lb b.proof.transcript
        (HashLog.word (HashLog.index log)) := by
  simp only [terminalCandidates, plainExecutions, Plain.decode, table_at_width]

def terminalExecution (cfg : WhirConfig) (mult lb : ℕ) (p : Program) (b : TInput) (log : HLog) :
    Option Execution :=
  (terminalCandidates backend cfg mult lb b log).find? (checkRegion p b)

variable {cfg : WhirConfig} {mult lb : ℕ} {p : Program} {b : TInput} {log : HLog} {e : Execution}

theorem terminalExecution_valid (found : terminalExecution backend cfg mult lb p b log = some e) :
    RegionRun b.publicInput b.region p e :=
  ((checkRegion_iff p b e).mp (List.find?_some found)).2

theorem terminalExecution_complete {profile : Profile}
    (row : nodeTable profile.logInvRate b.fixed.numVariables = some cfg)
    (ok : Plain.checks cfg (certA (nodeCert cfg) 0) mult = true)
    (run : RegionRun b.publicInput b.region p e)
    (src : TraceFrom nodeTable profile lb nodeParams b log e) :
    ∃ selected, terminalExecution backend cfg mult lb p b log = some selected ∧
      RegionRun b.publicInput b.region p selected := by
  obtain ⟨⟨E, safe, sub⟩, cfg', found, src⟩ := src
  have same := Option.some.inj (found.symm.trans row)
  subst cfg'
  have words : HashLog.word (HashLog.index log) = Terminal.wordIn log :=
    funext (HashLog.word_eq safe sub)
  obtain ⟨mem, cost⟩ := plainExecutions_mem backend ok src
  have inside : e ∈ terminalCandidates backend cfg mult lb b log := by
    rw [terminalCandidates_eq, words]
    exact mem
  obtain ⟨out, hit⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨e, inside, (checkRegion_iff p b e).mpr ⟨cost, run⟩⟩)
  exact ⟨out, hit, terminalExecution_valid backend hit⟩

/-- Applies even when no candidate survives the executable checks. -/
theorem plain_pool {c : RoundCert} {t : Array F} {get : List F → Fs.Word}
    (ok : Plain.checks cfg c.a mult = true) (fit : c.fits (Whir.lh cfg 0) (2 ^ Whir.nv cfg 1) = true)
    (pos : 1 ≤ c.listBound (Whir.lh cfg 0) (2 ^ Whir.nv cfg 1)) :
    let es := plainExecutions backend cfg c.a mult lb t get
    es.length ≤ c.listBound (Whir.lh cfg 0) (2 ^ Whir.nv cfg 1) ∧
      ∀ x ∈ es, x.steps ≤ maxSteps ∧ x.memory.size ≤ 2 ^ 26 := by
  simp only [plainExecutions]
  split
  · split
    · rename_i d _ bounds
      simp only [List.length_map]
      refine ⟨Plain.length_le backend ok fit pos _, ?_⟩
      intro x hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      simp only [Fs.ZkHeader.bounded, decide_eq_true_eq] at bounds
      exact ⟨Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) bounds.2.2.1.2) 1,
        Nat.pow_le_pow_right (by decide) bounds.2.1.2⟩
    · simp
  · simp

end ZkLeanVM.Extract
