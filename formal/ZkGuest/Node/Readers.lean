module

public import ZkGuest.LiftExtraction
public import ZkGuest.ReaderEvidence

@[expose] public section

/-! Both Lift verifiers run after the same adaptive prover. Only its prefix
is available to the decoders, even if the verifiers open the same root. -/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Fs ZkLeanVM.Extract ZkGuest.Recursion

structure LiftRequest where
  input : List F
  proof : Proof

abbrev Requests := Fin 2 → LiftRequest

def requests (root : Execution) : Requests := fun j =>
  ⟨liftInput root j, Reader.liftProof root.memory (reader root j)⟩

def LiftRequest.verify {m : Type → Type} [Monad m] (π : List F → m (List F)) (r : LiftRequest) :
    m Bool :=
  verifier π (Reader.row Reader.liftConfig) (some Reader.liftProfile) Lift.program r.input r.proof

def verifyBoth {m : Type → Type} [Monad m] (π : List F → m (List F)) (r : Requests) : m Bool := do
  let a ← (r 0).verify π
  let b ← (r 1).verify π
  return a && b

def LiftRequest.prefix (r : LiftRequest) := r.proof.transcript.extract 0 16

def LiftRequest.decode (idx : IndexData) (r : LiftRequest) : Option Execution :=
  Reader.extractLift idx Lift.program r.input r.prefix

def missingChild (r : Requests) (idx : IndexData) : Bool :=
  ((r 0).decode idx).isNone || ((r 1).decode idx).isNone

theorem missing_iff {r : Requests} {idx : IndexData} :
    missingChild r idx = true ↔ ∃ j, (r j).decode idx = none := by
  simp only [missingChild, Bool.or_eq_true, Option.isNone_iff_eq_none]
  constructor
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨j, h⟩
    fin_cases j
    · exact .inl h
    · exact .inr h

/-- A single bit tests both a successful verification and a failed extraction.
The public verifiers cannot add anything to the supplied index. -/
def readerTest {m : Type → Type} [Monad m] (π : List F → m (List F)) (idx : IndexData) :
    Option Requests → m Bool
  | none => pure false
  | some r => do
    let ok ← verifyBoth π r
    return ok && missingChild r idx

def readerExperiment (A : Comp (Option Requests)) : Comp Bool :=
  (A.interp recordQuery).run [] >>= fun v => readerTest oraclePermutation (index v.2) v.1

private def roots : Option Requests → List (List F)
  | some r => [firstRoot (r 0).prefix, firstRoot (r 1).prefix]
  | none => []

private theorem both_found {r : Requests} {log : Log} {prior E : Edges}
    (ok : NoFail prior) (save : recorded log = prior)
    (sub : ∀ e ∈ prior, e ∈ E) (stable : ¬ Moved (roots (some r)) prior E)
    (good : Reliable Reader.liftFamily E)
    (checked : ∀ j, MayIn E ((r j).verify oraclePermutation) true) :
    missingChild r (index log) ≠ true := by
  intro miss
  obtain ⟨j, missing⟩ := missing_iff.mp miss
  have mem : firstRoot (r j).prefix ∈ roots (some r) := by fin_cases j <;> simp [roots]
  have same : wordIn E (firstRoot (r j).prefix) = wordIn prior (firstRoot (r j).prefix) :=
    wordIn_congr fun h i l => ⟨fun a => Classical.byContradiction fun b => stable ⟨_, mem, h, i, l, a, b⟩,
      PathIn.mono sub⟩
  obtain ⟨e, valid, src⟩ := Reader.lift_source (p := Lift.program)
    (x := (r j).input) (proof := (r j).proof) good (reader_target_wellFormed (.inl rfl))
    lift_width (checked j)
  obtain ⟨_, hit⟩ := Reader.lift_found (idx := index log) ok (by rw [index_eq, save]) same valid src
  exact Option.some_ne_none _ (hit.symm.trans missing)

/-- Both statements and proofs can be chosen together after forward and
inverse queries. No restriction is placed on the overlap of the two trees. -/
theorem reader_pair_knowledge {q : ℕ} (A : Comp (Option Requests))
    (cost : A.QueryCostAtMost permutationCallCost q) :
    Pr (Rpm.run (readerExperiment A)) (· = true) ≤ fsBound Reader.error (2 * liftCalls) 2 q := by
  unfold fsBound
  split
  swap
  · exact pr_le_one _ _
  next small =>
  refine fs_bound_two Reader.liftFamily _ 2 small ((A.interp recordQuery).run [])
    (fun v => readerTest oraclePermutation (index v.2) v.1)
    (fun v => roots v.1) (by rintro ⟨_ | _, _⟩ <;> simp [roots]) (· = true) ?_
  rintro ⟨_ | r, log⟩ prior o E init finish fail
  · obtain ⟨rfl, _⟩ := (runs_pure _ _ _ _).mp finish
    contradiction
  obtain ⟨pass, H, both, ret⟩ := (runs_bind _ _ _ _ _).mp finish
  obtain ⟨rfl, rfl⟩ := (runs_pure _ _ _ _).mp ret
  obtain ⟨hpass, missing⟩ := (Bool.and_eq_true _ _).mp fail
  obtain ⟨a, M, left, rest⟩ := (runs_bind _ _ _ _ _).mp both
  obtain ⟨b, J, right, ret⟩ := (runs_bind _ _ _ _ _).mp rest
  obtain ⟨rfl, rfl⟩ := (runs_pure _ _ _ _).mp ret
  obtain ⟨rfl, rfl⟩ := (Bool.and_eq_true _ _).mp hpass
  have sub := runs_sub _ right
  constructor
  · have h := runs_length _ (cost_record A q [] cost) init
    have l := reader_bound (p := Lift.program) lift_width (CallPath.of_runs left)
    have t := reader_bound (p := Lift.program) lift_width (CallPath.of_runs right)
    change M.length ≤ prior.length + liftCalls at l
    change _ ≤ M.length + liftCalls at t
    simp only [List.length_nil] at h
    omega
  · intro good stable
    by_contra no
    have ok := noFail_before _ left (noFail_before _ right good)
    refine both_found ok (recorded_eq_edges A init rfl ok)
      (fun e h => sub _ (runs_sub _ left e h)) stable ⟨good, no⟩ ?_ missing
    intro j
    fin_cases j
    · exact runs_mayIn _ left sub
    · exact runs_mayIn _ right (fun _ h => h)

theorem reader_pair_40 :
    fsBound Reader.error (2 * liftCalls) 2 (2 ^ 40) < (1001 / 1000) / 2 ^ 60 := by
  rw [lift_size]
  decide +kernel

end ZkGuest.Node
