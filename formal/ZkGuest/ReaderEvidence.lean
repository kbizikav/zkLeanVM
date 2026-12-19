module

public import ZkGuest.BaseRun
public import ZkGuest.Calls
public import ZkGuest.ProgramDraws
public import ZkGuest.ReaderFinish
public import ZkLeanVM.Chain.Simulate

@[expose] public section

/-!
# From the sample's guest calls to standalone verifier evidence

A masked read already has a valid step execution. For the unmasked
reader the true bytecode claim and matching initial capacity give an
accepting proof and hence a bounded supporting log.
-/

namespace ZkGuest.Recursion

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Guest
open ZkLeanVM.Chain ZkLeanVM.Fs ZkGuest.Fixture.Base

def readerCalls (cfg : WhirConfig) : ℕ := verifierCallsFor (2 ^ 18) (openCalls cfg)

def liftCalls : ℕ := readerCalls Reader.liftConfig

theorem lift_size : liftCalls = 279249 := by decide +kernel

theorem step_size : readerCalls Reader.stepConfig = 343179 := by decide +kernel

theorem lift_width : programs.lift.bytecode.length = 2 ^ 21 := by
  rw [length_bytecode]
  exact congrArg (16 * ·) Lift.size_eq

variable {p : Program} {x : List F} {c : BClaim} {root e : Execution}

theorem reader_bound {cfg : WhirConfig} {profile : Profile} {proof : Proof} {E H : Edges}
    (width : p.bytecode.length = 2 ^ 21)
    (run : CallPath (verifier oraclePermutation (Reader.row cfg) (some profile) p x proof) E true H) :
    H.length ≤ E.length + readerCalls cfg := by
  have bound : ∀ a b v, Reader.row cfg a b = some v → openCalls v ≤ openCalls cfg := by
    intro a b v h
    obtain rfl := Reader.row_eq (c := cfg) ⟨a, b, h⟩
    exact le_rfl
  have size := (verifier_path_size _ _ (openCalls cfg) bound run).1
  rw [width] at size
  exact size

theorem verification_log (cfg : WhirConfig) (profile : Profile) (x : List F) (proof : Proof)
    (width : p.bytecode.length = 2 ^ 21) :
    Captures (Fixed.verifierLog (Reader.row cfg) profile p x proof) (readerCalls cfg) (fun E =>
      verifier (m := Id) Poseidon.permute (Reader.row cfg) (some profile) p x proof = true →
      MayIn E (verifier oraclePermutation (Reader.row cfg) (some profile) p x proof) true) := by
  by_cases ha : verifier (m := Id) Poseidon.permute (Reader.row cfg) (some profile) p x proof = true
  · obtain ⟨fixed, run⟩ := Fixed.verifier_log ha
    have size := reader_bound width (CallPath.of_runs run)
    rw [List.length_nil, Nat.zero_add] at size
    exact ⟨fixed, size, fun _ sub _ => runs_mayIn _ run sub⟩
  · rw [Fixed.verifier_log_empty ha]
    exact ⟨by simp [Fixed], Nat.zero_le _, fun _ _ yes => (ha yes).elim⟩

theorem verifier_calls {cfg : WhirConfig} {profile : Profile} {proof : Proof}
    (width : p.bytecode.length = 2 ^ 21)
    (ha : verifier (m := Id) Poseidon.permute (Reader.row cfg) (some profile) p x proof = true) :
    Evidence (readerCalls cfg) (fun E =>
      MayIn E (verifier oraclePermutation (Reader.row cfg) (some profile) p x proof) true) :=
  ⟨_, (verification_log cfg profile x proof width).map le_rfl (fun _ h => h ha)⟩

theorem proof_evidence {D : Layer} {cfg : WhirConfig} {profile : Profile} {proof : Proof}
    (wf : p.WellFormed) (width : p.bytecode.length = 2 ^ 21) (row : D.configs = Reader.row cfg)
    (hp : D.profile = some profile)
    (ha : verifier (m := Id) Poseidon.permute D.configs D.profile p x proof = true) :
    Evidence (readerCalls cfg) (fun E => D.Checked E p x) := by
  rw [row, hp] at ha
  refine (verifier_calls width ha).map le_rfl ?_
  intro E run
  refine ⟨wf, proof, ?_⟩
  rw [row, hp]
  exact run

theorem reader_support {proof : Proof}
    (ha : verifier (m := Id) Poseidon.permute (Reader.row Reader.liftConfig)
      (some Reader.liftProfile) programs.lift x proof = true) :
    Evidence liftCalls (fun E => Reader.liftLayer.Checked E programs.lift x) := by
  exact proof_evidence (cfg := Reader.liftConfig) (profile := Reader.liftProfile)
    (reader_target_wellFormed (.inl rfl)) lift_width rfl rfl ha

private theorem distinct (i : Fin 2) : Node.liftCap ≠ Node.halfCap i := by
  fin_cases i <;> decide +kernel

private theorem masked_cap {caller pc fp v} (site : ProofSite e caller pc true fp v x c)
    (ih : Inherits e) : Known v := by
  cases site with
  | lift h => exact ih.1 h
  | step h hp _ =>
    apply ih.2
    rcases hp with rfl | rfl
    · exact .inl h
    · exact .inr h

/-- Both a valid lift and an accepting standalone proof are absent
at the same true call. Neither by itself counts as a gap. -/
def MissingLift (e : Execution) : Prop :=
  ∃ j, programs.TrueOf programs.lift (Node.claims e j) ∧
    ¬ ValidExecution Poseidon.permute programs.lift (liftInput e j) ∧
    ¬ ∃ proof, verifier (m := Id) Poseidon.permute (Reader.row Reader.liftConfig)
      (some Reader.liftProfile) programs.lift (liftInput e j) proof = true

/-- The compiled reader provides the exact statement verifier with a
complete transcript and paths for every true Lift bytecode claim. -/
theorem verify_lift (cap : Reader.capacityFor Reader.liftProfile Lift.program =
    some Node.liftCap) {st} (v : root.Valid Poseidon.permute Node.program st) (j : Fin 2)
    (truth : programs.TrueOf programs.lift (Node.claims root j)) :
    verifier (m := Id) Poseidon.permute (Reader.row Reader.liftConfig)
      (some Reader.liftProfile) programs.lift (liftInput root j)
      (Reader.liftProof root.memory (Node.reader root j)) = true := by
  have frame := ((Node.node_spec Poseidon.permute (node_recursion_returns v)
    (node_reductions_return v _ (.inl rfl)) (node_reductions_return v _ (.inr rfl)) v).1 j).2.2.2
  have started := (node_reader v).started frame
  have site := ProofSite.node (e := root) ⟨_, v⟩ j
  obtain ⟨-, -, h8, h32, ones⟩ := Node.start Poseidon.permute v
  obtain ⟨⟨_, eq, -, le⟩, -⟩ := v
  obtain ⟨_, call, input, _⟩ := frame
  have size : root.memory.size ≤ 2 ^ 26 := by rw [eq]; exact Nat.pow_le_pow_right (by decide) le
  obtain ⟨_, -, -, post⟩ := Node.Recursion.recursion Poseidon.permute root.memory
    size ones h32 h8 call
  have buses := started.buses size lift_width cap site.zeros h8 h32 post.1 post.2.1 truth
  have columns := buses.columns post lift_width h8 h32
  exact (columns.opening post size site.zeros h8 h32).verify
    (Reader.whir_read post input site.zeros h8 h32 Reader.lift_heights)

theorem lift_proof (cap : Reader.capacityFor Reader.liftProfile Lift.program =
    some Node.liftCap) {N b} (he : Node.Witness N b root) (j : Fin 2)
    (truth : programs.TrueOf programs.lift (Node.claims root j)) :
    ∃ proof : Proof, proof.transcript.size = 9888 ∧
      verifier (m := Id) Poseidon.permute (Reader.row Reader.liftConfig)
        (some Reader.liftProfile) programs.lift (liftInput root j) proof = true :=
  ⟨Reader.liftProof root.memory (Node.reader root j), Reader.liftTranscript_size _ _,
    verify_lift cap he.valid j truth⟩

theorem MissingLift.impossible (cap : Reader.capacityFor Reader.liftProfile Lift.program =
    some Node.liftCap) {N b} (he : Node.Witness N b root) : ¬ MissingLift root := by
  rintro ⟨j, truth, _, missing⟩
  obtain ⟨proof, _, accept⟩ := lift_proof cap he j truth
  exact missing ⟨proof, accept⟩

private theorem masked_valid {caller pc fp cap} (i : Fin 2)
    (site : ProofSite e caller pc true fp cap x c) :
    ValidExecution Poseidon.permute (programs.step i) x := by
  have leaf {a : Record} (h : programs.Reads e a) :
      ValidExecution Poseidon.permute (programs.step i) (programs.hashStep a) :=
    (Fixture.Base.leaf i (sized_of_read h.1)).imp fun _ v => v.1
  cases site with
  | lift run =>
    obtain ⟨_, v⟩ := run
    exact leaf (lift_calls v).2.2.1
  | step run hp mem =>
    have hs : RunsStep e := by
      rcases hp with rfl | rfl
      · exact .inl run
      · exact .inr run
    obtain ⟨j, _, v⟩ := runs_step hs
    exact leaf (((step_calls j v).2.2.2.1 _ (List.mem_map.mpr ⟨_, mem, rfl⟩)).2.1)

private theorem only_root (r : Reached root e) (run : RunsProgram e Node.program) : e = root := by
  obtain ⟨nl, ns⟩ := node_roles run
  cases r with
  | node => rfl
  | child _ hp _ _ v =>
    rcases hp with rfl | ⟨i, rfl⟩
    · exact (nl ⟨_, v⟩).elim
    · fin_cases i
      · exact (ns (.inl ⟨_, v⟩)).elim
      · exact (ns (.inr ⟨_, v⟩)).elim

/-- Any masked call already has a valid step witness. In the absence
of a record collision the capacity prevents switching to the lift. -/
private theorem only_lift {caller pc m fp cap} (r : Reached root e) (ih : Inherits e)
    (hp : p = programs.lift ∨ ∃ i, p = programs.step i)
    (site : ProofSite e caller pc m fp cap x c) (hc : cap = programs.capOf p)
    (bad : ¬ ValidExecution Poseidon.permute p x) :
    p = programs.lift ∧ ∃ j, x = liftInput root j ∧ c = Node.claims root j := by
  cases m
  · cases site with
    | node run j =>
      obtain rfl := only_root r run
      rcases hp with rfl | ⟨i, rfl⟩
      · exact ⟨rfl, j, rfl, rfl⟩
      · exact (distinct i (hc.trans (capOf_step i))).elim
  · rcases hp with rfl | ⟨i, rfl⟩
    · obtain ⟨i, eq⟩ := masked_cap site ih
      exact (distinct i ((hc.trans capOf_lift).symm.trans eq)).elim
    · exact (bad (masked_valid i site)).elim

theorem reader_evidence (ih : Inherits e) (r : Reached root e)
    (hp : p = programs.lift ∨ ∃ i, p = programs.step i)
    (call : programs.Verified e (programs.capOf p) x c) (ht : programs.TrueOf p c)
    (bad : ¬ ValidExecution Poseidon.permute p x) :
    Evidence liftCalls (fun E => Reader.liftLayer.Checked E p x) ∨ MissingLift root := by
  obtain ⟨_, _, _, _, site, _⟩ := call
  obtain ⟨rfl, j, rfl, rfl⟩ := only_lift r ih hp site rfl bad
  refine Classical.or_iff_not_imp_left.mpr fun no => ⟨j, ht, bad, ?_⟩
  rintro ⟨proof, ok⟩
  exact no (reader_support (proof := proof) ok)

end ZkGuest.Recursion
