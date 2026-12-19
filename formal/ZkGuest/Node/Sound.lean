module

public import ZkGuest.Composition
public import ZkGuest.Node.Prover

@[expose] public section

/-!
# From the checked parent to the two Lift witnesses

The existential terminal theorem supplies the truth of the public claims.
The executable selection can return a different run. Its public region
fixes the same claims, and only its own two reader frames are used below.
-/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Guest
open ZkLeanVM.Chain ZkLeanVM.Fs ZkLeanVM.Terminal ZkLeanVM.Extract ZkGuest.Recursion

variable {b : TInput} {root : Execution} {prior log : Edges} {hashes : HLog}

theorem select_parent (w : Witness 23 b root)
    (src : TraceFrom nodeTable vectorProfile 17 nodeParams b hashes root) :
    ∃ e, extractParent b hashes = some e ∧ ParentClaims b e := by
  have row : nodeTable vectorProfile.logInvRate b.fixed.numVariables = some vectorConfig := by
    rw [w.input.1]
    exact vectorConfig_spec.1
  obtain ⟨e, hit, _, cells⟩ := terminalExecution_complete Decoder.reference row node_checks
    (p := program) ⟨w.valid, w.region⟩ src
  have hdr := (readClaims_iff _ _ _).mpr w.input
  have selected : extractParent b hashes = some e := by
    simpa only [extractParent, decodeParent_eq, w.valid.2.1, beq_self_eq_true, hdr, Option.isSome_some,
      Bool.and_self, ↓reduceIte] using hit
  obtain ⟨_, hs, hl, _, _, hr⟩ := w.input
  obtain ⟨h₁, h₂⟩ := Node.region (e := e) rfl hl hs (hr ▸ cells)
  refine ⟨e, selected, ?_, h₁.symm ▸ w.lift, h₂.symm ▸ w.pair⟩
  rw [h₁, h₂]
  exact w.input

def Selected (o : Outcome) : Prop :=
  ∃ e, extractParent (input o) o.2.1 = some e ∧ ParentClaims (input o) e

theorem parent_error {Q : ℕ} (A : Prover vectorConfig 23 Q) :
    Pr (experiment vectorProfile A) (fun o => accepted 23 o ∧ ¬ Selected o) ≤
      nodeError 23 17 8 Q := by
  refine (Terminal.pr_mono _ ?_).trans
    (recorded_error vectorProfile le_rfl vectorConfig_spec.1 vectorConfig_spec.2 A)
  rintro o ⟨ok, miss⟩
  refine ⟨ok, ?_⟩
  rintro ⟨_, w, src⟩
  exact miss (select_parent w src)

def nodeKeys : List Reduction.Key := [liftKey, pairKey]

def Checks (log : Edges) : Prop :=
  Reliable Reader.liftFamily log ∧ ∀ k ∈ nodeKeys, k.Good log

def Calls (prior : Edges) (e : Execution) (log : Edges) : Prop :=
  liftKey.Checked log [claims e 0, claims e 1] (nodeLift e) ∧
  pairKey.Checked log
    [halfClaim 0 (leaves e 0).claim, halfClaim 1 (leaves e 1).claim] (nodePair e) ∧
  ∀ j, trueOf Lift.program (claims e j) → ChildCalls prior e j log

def Supported (prior : Edges) (e : Execution) (log : Edges) : Prop :=
  Calls prior e log ∧ ∀ j, Reader.Pinned prior (firstRoot (liftPrefix e j)) log

/-- The two reduction outputs are true for a terminal witness. The first two
cases therefore identify a false input to one of the compiled reductions. -/
inductive LocalFailure (prior : Edges) (e : Execution) : Prop where
  | liftClaim (j : Fin 2) : ¬ trueOf Lift.program (claims e j) → LocalFailure prior e
  | stepClaim (j : Fin 2) : ¬ trueOf (programs.step j) (leaves e j).claim → LocalFailure prior e
  | missing (j : Fin 2) : LiftAccepted e j →
      extractChild (indexEdges prior.reverse) e j = none → LocalFailure prior e
  | binding (j : Fin 2) (child : Execution) :
      extractChild (indexEdges prior.reverse) e j = some child →
      programs.hashLeaf (Lift.leaf child) = liftInput e j →
      Lift.leaf child ≠ leaves e j → LocalFailure prior e

theorem recover_both (cap : LiftCapacity) (w : ParentClaims b root)
    (hr : extractParent b hashes = some root) (clean : ¬ LocalFailure prior root) :
    ∃ t, extractOneLevel b hashes prior = some t ∧ t.Sound b := by
  have lift (j : Fin 2) : trueOf Lift.program (claims root j) :=
    of_not_not fun h => clean (.liftClaim j h)
  have step (j : Fin 2) : trueOf (programs.step j) (leaves root j).claim :=
    of_not_not fun h => clean (.stepClaim j h)
  have read (j : Fin 2) : LiftAccepted root j := verify_lift cap
    (extractParent_valid hr).1 j (lift j)
  have children (j : Fin 2) : ∃ child, extractChild (indexEdges prior.reverse) root j = some child ∧
      Lift.leaf child = leaves root j := by
    cases hit : extractChild (indexEdges prior.reverse) root j with
    | none => exact (clean (.missing j (read j) hit)).elim
    | some child =>
      exact ⟨_, rfl, of_not_not fun diff =>
        clean (.binding j child hit (lift_calls (extractChild_valid hit)).1 diff)⟩
  obtain ⟨t, found, same⟩ := extractOneLevel_of_children hr children
  refine ⟨t, found, (extractOneLevel_valid found).1, ?_⟩
  rw [same]
  exact ⟨w, fun j => ⟨read j, lift j, step j⟩⟩

theorem no_local_failure (w : ParentClaims b root) (support : Supported prior root log)
    (good : Checks log) : ¬ LocalFailure prior root := by
  obtain ⟨⟨lift, pair, calls⟩, pinned⟩ := support
  have l := Reduction.Key.sound (good.2 _ (.head _)) lift w.lift
  have p := Reduction.Key.sound (good.2 _ (.tail _ (.head _))) pair w.pair
  have truth := child_claims (e := root) l p
  have found (j : Fin 2) := (calls j (truth j).1).recover good.1
    (reader_target_wellFormed (.inl rfl)) lift_width (pinned j)
  intro failure
  cases failure with
  | liftClaim j bad => exact bad (truth j).1
  | stepClaim j bad => exact bad (truth j).2
  | missing j _ miss =>
    obtain ⟨_, hit, _⟩ := found j
    exact Option.some_ne_none _ (hit.symm.trans miss)
  | binding j _ hit _ diff =>
    obtain ⟨_, h, same⟩ := found j
    exact diff (Option.some.inj (hit.symm.trans h) ▸ same)

variable {st : List F}

def recordLog (idx : IndexData) (root : Execution) (j : Fin 2) : Edges :=
  match extractChild idx root j with
  | none => []
  | some e => infoLog leafHead (leaves root j) ++ infoLog leafHead (Lift.leaf e)

private theorem record_calls (v : root.Valid Poseidon.permute program st) (idx : IndexData) (j : Fin 2) :
    Captures (recordLog idx root j) (17 + 17) (fun E => ∀ e, extractChild idx root j = some e →
      InfoHash E leafHead (Lift.leaf e) (liftInput root j) ∧
      InfoHash E leafHead (leaves root j) (liftInput root j)) := by
  unfold recordLog
  cases hit : extractChild idx root j with
  | none =>
    exact ⟨by simp [Chain.Fixed], Nat.zero_le _, fun _ _ _ h => by contradiction⟩
  | some e =>
    obtain ⟨eq, read, _⟩ := lift_calls (extractChild_valid hit)
    have a := info_log (tag := leafHead) rfl read.1
    have b' := info_log (tag := leafHead) rfl (node_calls v j).2.2.1.1
    refine (a.both b').map le_rfl ?_
    rintro E ⟨ha, hb⟩ e' h
    obtain rfl := Option.some.inj h
    exact ⟨by rw [← eq]; exact ha, hb⟩

def childLog (idx : IndexData) (root : Execution) (j : Fin 2) : Edges :=
  recordLog idx root j ++ Fixed.verifierLog (Reader.row Reader.liftConfig) Reader.liftProfile
    Lift.program (liftInput root j) (Reader.liftProof root.memory (reader root j))

private theorem child_calls (cap : LiftCapacity) (v : root.Valid Poseidon.permute program st)
    (prior : Edges) (j : Fin 2) :
    Captures (childLog (indexEdges prior.reverse) root j) (liftCalls + (17 + 17))
      (fun E => trueOf Lift.program (claims root j) → ChildCalls prior root j E) := by
  let proof := Reader.liftProof root.memory (reader root j)
  have same : proof.transcript.extract 0 16 = liftPrefix root j := by
    exact Reader.liftTranscript_prefix _ _
  have calls := verification_log Reader.liftConfig Reader.liftProfile (liftInput root j)
    proof (p := Lift.program) lift_width
  exact (calls.both (record_calls v _ j)).map le_rfl fun _ h truth =>
    ⟨⟨proof, same, h.1 (verify_lift cap v j truth)⟩, h.2⟩

def extraCalls : ℕ := 2 * reductionCalls + 2 * (liftCalls + (17 + 17)) + 1

theorem extra_size : extraCalls = 558765 := by rw [extraCalls, lift_size]; decide

/-- This trace is for the error estimate. Only the earlier prefix is available
to the two decoders, even when one of them fails. -/
def supportingLog (prior : Edges) (root : Execution) : Edges :=
  let idx := indexEdges prior.reverse
  let reduce := fun (a : ReductionInput) (n : ℕ) => reductionLog root.memory a.state a.seed a.claims n
  pinnedLog root prior ((childLog idx root 1 ++ childLog idx root 0) ++
    (reduce (pairReduction root) 22 ++ reduce (liftReduction root) 21))

theorem supporting_log (cap : LiftCapacity) (v : root.Valid Poseidon.permute program st)
    (fixed : Fixed prior) :
    let E := supportingLog prior root
    Fixed E ∧ E.Nodup ∧ E.length ≤ prior.length + extraCalls ∧ Supported prior root E := by
  have run : RunsProgram root program := ⟨_, v⟩
  have lift := reduction_log (k := liftKey) (.nodeLift run) rfl rfl (.inl rfl)
  have pair := reduction_log (k := pairKey) (.nodePair run) rfl rfl (.inr rfl)
  have both := (child_calls cap v prior 0).both (child_calls cap v prior 1)
  obtain ⟨real, size, calls⟩ := (lift.both pair).both both
  obtain ⟨he, distinct, cost, sub, pins⟩ := pin_both root fixed real
  obtain ⟨⟨l, p⟩, a, b'⟩ := calls _ sub
  refine ⟨he, distinct, cost.trans ?_, ⟨l, p, ?_⟩, pins⟩
  · unfold extraCalls
    omega
  · intro j
    fin_cases j
    · exact a
    · exact b'

end ZkGuest.Node
