module

public import ZkGuest.Node.Prover
public import ZkLeanVM.Extract.Reference

@[expose] public section

/-!
# Work of the unmasked node and Lift decoders

The decoding bounds include invalid inputs and failed joins.
Matrix sizes describe the reference algorithm.
-/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Chain ZkLeanVM.Terminal
open ZkLeanVM.Whir ZkLeanVM.Extract CompPoly CompPoly.GuruswamiSudan GuruswamiSudan
open PolynomialMatrix

/-- The two children share one set of three indexes on the local log. -/
theorem index_bounds {Q q : ℕ} (A : TracedProver Q q)
    {E E' hashes : HLog} {a : Observation q}
    (run : HRuns ((A.submit.interp hrecord).run []) E (a, hashes) E') :
    let m := indexEdges a.2.edges.reverse
    logSize hashes ≤ Q ∧ (HashLog.index hashes).size ≤ Q ∧
      m.cap.size + m.rate.size + m.digest.size ≤ 3 * q := by
  have size : logSize hashes ≤ Q := by
    simpa [logSize] using recorded_size A.submit A.submit_cost run
  exact ⟨size, (HashLog.index_size hashes).trans ((length_le_logSize hashes).trans size),
    indexEdges_size (by simpa using a.2.bound)⟩

def DecoderBounds (cfg : WhirConfig) (a mult count tests width coeffs : ℕ) : Prop :=
  let h := lh cfg 0
  let k := 2 ^ nv cfg 1
  let n := 2 ^ h
  let p := (Decoder.spec n k a mult).interp
  (∀ t get,
    let es := plainExecutions Decoder.reference cfg a mult 17 t get
    es.length ≤ count ∧ ∀ e ∈ es, e.steps ≤ maxSteps ∧ e.memory.size ≤ 2 ^ 26) ∧
  (∀ u,
    let r := Masked.recover (Decoder.scalar Decoder.reference h k a mult)
      n k (domPt h) a (cfg.factorAt 0) u
    r.decodes = 32 ∧ r.tests ≤ tests) ∧
  (∀ ys,
    let points := (Decoder.receive h ys).points
    Reference.SearchBound points p n (width - 1) (coeffs * n) ∧
    muldersStorjohannFuel (Interpolation.initial points p) (leeOSullivanShifts p)
      ≤ (width + 1) ^ 2 * (coeffs * n) ∧
    ∀ steps,
      let A := muldersStorjohannReduceWithFuelFast steps
        (Interpolation.initial points p) (leeOSullivanShifts p)
      A.size = width ∧ MatrixWidth A = width ∧
        Interpolation.Bounded A (leeOSullivanShifts p) (coeffs * n - 1))

private theorem bounds {cfg : WhirConfig} {c : RoundCert} {mult count tests width coeffs : ℕ}
    (ok : Plain.checks cfg c.a mult = true) (fit : c.fits (lh cfg 0) (2 ^ nv cfg 1) = true)
    (limits : let n := 2 ^ lh cfg 0
              let p := (Decoder.spec n (2 ^ nv cfg 1) c.a mult).interp
              0 < count ∧ c.listBound (lh cfg 0) (2 ^ nv cfg 1) = count ∧ cfg.factorAt 0 = 5 ∧
                32 * count + 31 * count ^ 2 = tests ∧ leeOSullivanWidth p = width ∧
                Interpolation.limit n p + 1 ≤ coeffs * n ∧
                1 < p.messageDegree ∧ p.messageDegree ≤ n ∧
                p.weightedDegreeBound + p.messageDegree * interpolationYCap p + 1 ≤ coeffs * n) :
    DecoderBounds cfg c.a mult count tests width coeffs := by
  obtain ⟨pos, length, fold, joins, cols, room, positive, len, area⟩ := limits
  refine ⟨fun t get => ?_, fun u => ?_, fun ys => ?_⟩
  · rw [← length]
    exact plain_pool Decoder.reference ok fit (length ▸ pos)
  · obtain ⟨n, cost, _⟩ := Plain.work Decoder.reference ok fit u
    refine ⟨n.trans (by rw [fold]; rfl), cost.trans ?_⟩
    rw [length, fold]
    exact joins.le
  · let p := (Decoder.spec (2 ^ lh cfg 0) (2 ^ nv cfg 1) c.a mult).interp
    have size : (Decoder.receive (lh cfg 0) ys).points.size = 2 ^ lh cfg 0 := by
      simp [Decoder.receive]
    have fuel := Interpolation.fuel (Decoder.receive (lh cfg 0) ys).points p
    rw [size, cols] at fuel
    have lim : interpolationYCap p ≤ width - 1 := by rw [← cols]; exact le_rfl
    refine ⟨Reference.search_bound _ positive len lim area,
      fuel.trans (Nat.mul_le_mul_left _ room), fun steps => ?_⟩
    obtain ⟨len, w, _, deg⟩ := Interpolation.stages (Decoder.receive (lh cfg 0) ys).points p steps
    rw [size] at deg
    exact ⟨len.trans cols, w.trans cols, fun i hi j hj ne =>
      (deg i hi j hj ne).trans (Nat.le_sub_one_of_lt room)⟩

theorem parent_bounds :
    DecoderBounds vectorConfig (certA (nodeCert vectorConfig) 0) nodeMultiplicity
      789 19323399 796 112 :=
  bounds (c := (nodeCert vectorConfig)[0]!) node_checks (by decide +kernel) (by decide +kernel)

theorem child_bounds :
    DecoderBounds Reader.liftConfig Reader.liftAgreement Reader.liftMultiplicity
      48 72960 50 16 :=
  bounds (c := Reader.liftCert[0]!) Reader.lift_checks (by decide +kernel) (by decide +kernel)

private def ChargeBound (p : Program) : Prop :=
  ∀ i (h : i < p.code.size), Replay.charge p.code[i] ≤ 513

private theorem charge_of_chunks {cs : List (Array Instruction)}
    (ok : cs.all (fun c => c.toList.all (fun i => decide (Replay.charge i ≤ 513))) = true) :
    ChargeBound (Guest.ofChunks cs) := by
  intro i h
  have mem : (Guest.ofChunks cs).code[i] ∈ cs.flatMap Array.toList := by
    simp only [Guest.ofChunks, List.getElem_toArray]
    exact List.getElem_mem _
  obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp mem
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok c hc) _ hi)

def replayWork (p : Program) (es : List Execution) : ℕ :=
  (es.map fun e => (Replay.run p e.memory e.steps ⟨0, e.fp⟩ 0).1).sum

private theorem pool_work {p : Program} (charge : ChargeBound p)
    {es : List Execution} {n : ℕ}
    (limits : es.length ≤ n ∧ ∀ e ∈ es, e.steps ≤ maxSteps ∧ e.memory.size ≤ 2 ^ 26) :
    replayWork p es ≤ n * (513 * maxSteps) := by
  refine le_trans (List.sum_le_length_nsmul _ (513 * maxSteps) ?_) ?_
  · intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    have h := Replay.work_le_of p e.memory (by decide : 0 < 513) charge e.steps ⟨0, e.fp⟩ 0
    rw [Nat.zero_add] at h
    exact h.trans (Nat.mul_le_mul_left _ (limits.2 e he).1)
  · rw [smul_eq_mul, List.length_map]
    exact Nat.mul_le_mul_right _ limits.1

/-- Budget every candidate, including rejected ones. The compiled instructions
request at most 512 extension terms in addition to the fetch. -/
theorem replay_budget (b : TInput) (hashes : HLog) (prior : Rpm.Edges) (parent : Execution) :
    let ps := terminalCandidates Decoder.reference vectorConfig nodeMultiplicity 17 b (HashLog.index hashes)
    let children := fun j => plainExecutions Decoder.reference Reader.liftConfig
      Reader.liftAgreement Reader.liftMultiplicity 17 (Recursion.liftPrefix parent j)
      (Reader.liftWord (indexEdges prior.reverse))
    ps.length + (children 0).length + (children 1).length ≤ 885 ∧
    replayWork program ps + replayWork Lift.program (children 0) +
      replayWork Lift.program (children 1) ≤ 885 * (513 * maxSteps) := by
  have pn : ChargeBound program := program_eq ▸ charge_of_chunks (by decide +kernel)
  have pl : ChargeBound Lift.program := Lift.program_eq ▸ charge_of_chunks (by decide +kernel)
  have a := parent_bounds.1 b.proof.transcript
    (HashLog.wordAtWidth (2 ^ vectorConfig.factorAt 0) (HashLog.index hashes))
  have c (j : Fin 2) := child_bounds.1 (Recursion.liftPrefix parent j)
    (Reader.liftWord (indexEdges prior.reverse))
  have work := Nat.add_le_add (Nat.add_le_add (pool_work pn a) (pool_work pl (c 0)))
    (pool_work pl (c 1))
  rw [← Nat.add_mul, ← Nat.add_mul] at work
  exact ⟨Nat.add_le_add (Nat.add_le_add a.1 (c 0).1) (c 1).1, work⟩

/-- Every row lookup starts at its own commitment. The comparison includes
the leaf blocks and also applies when the log is incomplete. -/
theorem lookup_budget (m : HashLog.Index) (idx : IndexData) (root : List F) :
    let n := lh vectorConfig 0
    let h := lh Reader.liftConfig 0
    let leaf := 2 ^ Reader.liftConfig.factorAt 0
    ((List.range (2 ^ n)).map fun i =>
      (HashLog.read (2 ^ vectorConfig.factorAt 0) m root n i).1).sum ≤ 25 * 2 ^ 24 ∧
    ((List.range (2 ^ h)).map fun i =>
      (Merkle.read idx.get (h + leaf / 8) root h i).1).sum ≤ 27 * 2 ^ 23 := by
  intro n h leaf
  have height : n = 24 := by decide +kernel
  have child : h = 23 := by decide +kernel
  have blocks : leaf = 32 := by decide +kernel
  rw [height, child, blocks]
  constructor
  · exact (List.sum_le_length_nsmul _ 25 (by
      intro v hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact HashLog.lookups _ _ _ _ _)).trans (by simp [mul_comm])
  · exact (List.sum_le_length_nsmul _ 27 (by
      intro v hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact Merkle.lookups _ _ _ _ _)).trans (by simp [mul_comm])

/-- Each output of a multilinear fold uses one neighbouring pair of evaluations. -/
def foldWork : List EF → List EF → ℕ
  | _, [] => 0
  | t, x :: xs =>
    let next := foldPairs x t
    next.length + foldWork next xs

def claimWork (p : Program) (c : BClaim) : ℕ :=
  foldWork (progTable p) c.1.reverse

private theorem claim_budget (p : Program) (c : BClaim) :
    claimWork p c ≤ p.bytecode.length - 1 := by
  suffices ∀ t xs, foldWork t xs ≤ t.length - 1 by
    rw [← length_progTable]
    exact this _ _
  intro t xs
  induction xs generalizing t with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have h := ih (foldPairs x t)
    rw [foldWork]
    rw [length_foldPairs] at h ⊢
    omega

/-- The six bytecode evaluations in the output check, including both
step claims and the claim about their concatenation. -/
theorem claim_checks_budget (e : Execution) :
    claimWork Lift.program (nodeLift e) + claimWork pairKey.table (nodePair e) +
    claimWork Lift.program (claims e 0) + claimWork Step0.program (leaves e 0).claim +
    claimWork Lift.program (claims e 1) + claimWork Step1.program (leaves e 1).claim ≤ 14680058 := by
  have l : Lift.program.bytecode.length = 2 ^ 21 := Recursion.lift_width
  have a : Step0.program.bytecode.length = 2 ^ 21 := by rw [length_bytecode, Step0.size_eq]; decide
  have b : Step1.program.bytecode.length = 2 ^ 21 := by rw [length_bytecode, Step1.size_eq]; decide
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (claim_budget _ _) (claim_budget _ _)) (claim_budget _ _))
    (claim_budget _ _)) (claim_budget _ _)) (claim_budget _ _)) ?_
  rw [pair_width, l, a, b]
  decide

/-- Every parent passing replay either stops before the proof checks or
runs two successful verifications within budget, including repeated calls. -/
theorem proof_checks_budget (cap : LiftCapacity) (b : TInput) {e : Execution}
    (valid : e.Valid Poseidon.permute program b.publicInput) :
    checkBytecode b e = false ∨ ∃ left right,
      Fixed.record ((requests e 0).verify oraclePermutation) [] = some (true, left) ∧
      Fixed.record ((requests e 1).verify oraclePermutation) [] = some (true, right) ∧
      left.length + right.length ≤ 558498 := by
  cases h : checkBytecode b e
  · exact .inl rfl
  right
  simp only [checkBytecode, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, claimHolds, decide_eq_true_iff] at h
  have cost (j : Fin 2) : ∃ log,
      Fixed.record ((requests e j).verify oraclePermutation) [] = some (true, log) ∧
      log.length ≤ 279249 := by
    have accepted : LiftAccepted e j := Recursion.verify_lift cap valid j (h.2 j).1
    obtain ⟨log, hit, path⟩ := Fixed.verifier_path accepted
    have len := Recursion.reader_bound Recursion.lift_width path
    change log.length ≤ 0 + Recursion.liftCalls at len
    rw [Recursion.lift_size] at len
    exact ⟨log, hit, len⟩
  obtain ⟨left, a, l⟩ := cost 0
  obtain ⟨right, b, r⟩ := cost 1
  exact ⟨left, right, a, b, Nat.add_le_add l r⟩

end ZkGuest.Node
