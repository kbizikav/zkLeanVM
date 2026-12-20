module

public import Guest.Node.Main
public import Guest.Node.GenRecursion
public import Guest.Node.GenReduce
public import Guest.Lift.GenReduce
public import Guest.Lift.GenZk
public import Guest.Lift.Main
public import Guest.Node.Inputs
public import LeanVM.Sound
public import Guest.ChallengeRun
public import Guest.ClaimReduction

@[expose] public section

/-!
# The node's chain, over any two step programs

The node holds the capacities of the two step programs it reads (`Node.Caps`), and its proofs
hold for any (`Node.program k`). The lift is the same for any step programs of one shape. So
`programsOf k S` is the chain of the node with capacities `k`, the lift, and the step programs
of `S`, and `specOf k S` establishes `Programs.Spec` for it from what `S` says of the step
programs' `main` (`StepPrograms`): where it calls the reader, the reduction and the rule, and
what those calls do. `terminal_chain_of` bounds the terminal experiment for it.

`Guest/Programs.lean` instantiates this for the two sample step programs.
-/

namespace Guest

open LeanVMStatement LeanVMStatement.Verifier LeanVM LeanVM.Guest LeanVM.Chain LeanVM.Whir
open LeanVM.Terminal LeanVM.Fs LeanVMStatement.Rpm

/-! ## The node, for any capacities -/

section Node

variable {k : Node.Caps}

/-- The Node's initialization supplies the constants needed by the plain
reader at either Lift call. -/
theorem node_reader {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute (Node.program k) x) :
    Reader.Runs Poseidon.permute (Node.program k) 40198 false e := by
  obtain ⟨-, -, h8, h32, hones⟩ := Node.start Poseidon.permute h
  obtain ⟨⟨κ, hκ, -, hle⟩, -⟩ := h
  intro d fp s
  obtain ⟨d', -, s', post⟩ := Node.Recursion.recursion Poseidon.permute e.memory
    (by rw [hκ]; exact Nat.pow_le_pow_right (by decide) hle) hones h32 h8 s
  exact ⟨d', s', Reader.plain _ _ h32 post.1⟩

theorem node_recursion_returns {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute (Node.program k) x) :
    Returns Poseidon.permute (Node.program k) e.memory e.steps 40198 :=
  (node_reader h).returns

/-- Both compiled reductions dispatch on the number of claims. The Node
always supplies two, including for the paired table. -/
theorem node_reductions_return {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute (Node.program k) x) :
    ∀ pc, pc = 40216 ∨ pc = 40254 → ∀ d fp,
      After Poseidon.permute (Node.program k) e.memory e.steps d ⟨pc, fp⟩ →
      cell e.memory (fp + 3) = 2 →
      ∃ d', After Poseidon.permute (Node.program k) e.memory e.steps d'
        ⟨cell e.memory fp, cell e.memory (fp + 1)⟩ := by
  obtain ⟨-, -, -, h32, hones⟩ := Node.start Poseidon.permute h
  rintro pc (rfl | rfl) d fp s harg
  · obtain ⟨d', -, s', -⟩ :=
      Node.Reduce.reduce_bytecode_claims Poseidon.permute e.memory hones h32 2 le_rfl
        (by decide) harg s
    exact ⟨d', s'⟩
  · obtain ⟨d', -, s', -⟩ :=
      Node.Reduce.reduce_original_bytecode_claims Poseidon.permute e.memory hones h32 2 le_rfl
        (by decide) harg s
    exact ⟨d', s'⟩

end Node

/-! ## The lift -/

/-- The compiled reduction handles two to four claims. A Lift supplies two. -/
theorem lift_reduction_returns {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Lift.program x) : ∀ d fp,
      After Poseidon.permute Lift.program e.memory e.steps d ⟨40862, fp⟩ →
      (∃ K, 2 ≤ K ∧ K ≤ 4 ∧ cell e.memory (fp + 3) = natToF K) →
      ∃ d', After Poseidon.permute Lift.program e.memory e.steps d'
        ⟨cell e.memory fp, cell e.memory (fp + 1)⟩ := by
  obtain ⟨-, -, h32, hones⟩ := Lift.start Poseidon.permute h
  rintro d fp s ⟨K, hlo, hhi, harg⟩
  obtain ⟨d', -, s', -⟩ :=
    Lift.Reduce.reduce_bytecode_claims Poseidon.permute e.memory hones h32 K hlo hhi harg s
  exact ⟨d', s'⟩

/-- The Lift's own proof is plain, but its reader runs `zk_recursion` for a masked Step. -/
theorem lift_reader {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Lift.program x) :
    Reader.Runs Poseidon.permute Lift.program 41421 true e := by
  obtain ⟨-, h8, h32, hones⟩ := Lift.start Poseidon.permute h
  obtain ⟨⟨κ, hκ, -, hle⟩, -⟩ := h
  intro d fp s
  obtain ⟨d', -, s', header⟩ := Lift.Zk.zk_recursion_n_pads_1768 Poseidon.permute e.memory
    ⟨by rw [hκ]; exact Nat.pow_le_pow_right (by decide) hle, hones, h32, h8⟩ s
  exact ⟨d', s', header⟩

theorem lift_recursion_returns {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Lift.program x) :
    Returns Poseidon.permute Lift.program e.memory e.steps 41421 :=
  (lift_reader h).returns

/-! ## Step programs -/

/-- **What a step program's `main` does**, at its own addresses: where it calls the reader of a
proof (`rec`), the reduction of claims (`red`) and its rule (`rule`). It is the conclusion of a
step program's `step_spec`. -/
def StepMain (p : Program) (rec red rule : F) (e : Execution) (x : List F) : Prop :=
  hashStep Poseidon.permute (Step.record e) = x ∧ ReadsInfo e (Step.record e)
    ∧ (Step.children e).length ≤ 2
    ∧ (∀ c ∈ Step.children e, c.1.cap = (Step.record e).cap ∧ ReadsInfo e c.1
      ∧ ∃ fp, (c, fp) ∈ Step.calls e ∧ ReaderFrame Poseidon.permute p rec e fp
        (Step.record e).cap (hashStep Poseidon.permute c.1) c.2)
    ∧ StatedAt Poseidon.permute p rule 2 e ((Step.children e).map (·.1.statement))
        (Step.record e).statement
    ∧ (Step.children e ≠ [] →
      ReductionFrame Poseidon.permute p red 21 e (cell e.memory (e.fp + 188)) (Step.record e).cap
        ((Step.children e).flatMap fun c => [c.1.claim, c.2]) (Step.record e).claim)

/-- **Two step programs for the node**, compiled for its shape, with what the chain needs of
each: its size, well-formed instructions, that it is not the lift nor the other, the constants
its `main` sets up, that its reader and its reduction run as compiled, and what its `main` does
(`StepMain`). -/
structure StepPrograms where
  program : Fin 2 → Program
  /-- Where `main` calls the reader of a proof. -/
  recursionAt : Fin 2 → F
  /-- Where `main` calls the reduction of claims. -/
  reductionAt : Fin 2 → F
  /-- Where `main` calls the rule. -/
  ruleAt : Fin 2 → F
  size : ∀ i, (program i).code.size = 131072
  wellFormed : ∀ i, (program i).WellFormed
  ne_lift : ∀ i, program i ≠ Lift.program
  ne : program 1 ≠ program 0
  start : ∀ i {x : List F} {e : Execution}, e.Valid Poseidon.permute (program i) x →
    Ones e.memory ∧ ef e.memory 32 = 1
  reader : ∀ i {x : List F} {e : Execution}, e.Valid Poseidon.permute (program i) x →
    Reader.Runs Poseidon.permute (program i) (recursionAt i) true e
  reduce : ∀ i (m : Memory) {n d : ℕ} {fp : F}, Ones m → ef m 32 = 1 → ∀ K : ℕ, 2 ≤ K → K ≤ 4 →
    cell m (fp + 3) = natToF K → After Poseidon.permute (program i) m n d ⟨reductionAt i, fp⟩ →
    ∃ d', d ≤ d' ∧ After Poseidon.permute (program i) m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ ClaimReduction.Spec m Poseidon.permute 21 542 true fp
  main : ∀ i {x : List F} {e : Execution}, e.Valid Poseidon.permute (program i) x →
    StepMain (program i) (recursionAt i) (reductionAt i) (ruleAt i) e x

/-!
## Identifying calls in valid executions
-/

theorem ReductionFrame.computed {e : Execution} {p : Program} {pc fp offset : F} {width : ℕ} {masked : Bool}
    {cap : List F} {cs : List BClaim} {out : BClaim}
    (h : ReductionFrame Poseidon.permute p pc width e fp cap cs out)
    (hc : 2 ≤ cs.length ∧ cs.length ≤ 4) (ones : Ones e.memory) (one : ef e.memory 32 = 1)
    (run : ∀ {n d : ℕ} {fp : F}, Ones e.memory → ef e.memory 32 = 1 → ∀ K : ℕ, 2 ≤ K →
      K ≤ 4 → cell e.memory (fp + 3) = natToF K →
      After Poseidon.permute p e.memory n d ⟨pc, fp⟩ →
      ∃ d', d ≤ d' ∧ After Poseidon.permute p e.memory n d'
        ⟨cell e.memory fp, cell e.memory (fp + 1)⟩ ∧
        ClaimReduction.Spec e.memory Poseidon.permute width offset masked fp) :
    ClaimReduction.Computed e.memory Poseidon.permute out.1.length (fp + offset)
      (ClaimReduction.startAt e.memory masked fp cap) cs out := by
  obtain ⟨d, s, rfl, rfl, rfl⟩ := h
  simp only [ClaimReduction.inputs, List.length_map, List.length_range] at hc
  obtain ⟨_, _, _, h⟩ := run ones one _ hc.1 hc.2 (natToF_val_self _).symm s
  rw [show (claimAt e.memory (cell e.memory (fp + 4)) width).1.length = width by
    simp [claimAt, efs]]
  exact h

theorem Step.reduction_count {ch : List (StepInfo BClaim × BClaim)}
    (h : ch.length ≤ 2) (hne : ch ≠ []) :
    let cs := ch.flatMap fun c => [c.1.claim, c.2]
    2 ≤ cs.length ∧ cs.length ≤ 4 := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  match t with
  | [] => simp
  | [_] => simp
  | _ :: _ :: _ => simp at h

/-- A suffix from an arbitrary frame need not be a call from `main`.
Only valid executions of the corresponding role contribute sites. -/
def RunsProgram (e : Execution) (p : Program) : Prop :=
  ∃ x, e.Valid Poseidon.permute p x

def RunsStep (S : StepPrograms) (e : Execution) : Prop :=
  ∃ i, RunsProgram e (S.program i)

inductive ProofSite (k : Node.Caps) (S : StepPrograms) (e : Execution) :
    Program → F → Bool → F → List F → List F → BClaim → Prop
  | node (h : RunsProgram e (Node.program k)) (i : Fin 2) :
      ProofSite k S e (Node.program k) 40198 false (Node.reader e i) Node.liftCap
        (hashLeaf Poseidon.permute (Node.leaves e i)) (Node.claims e i)
  | lift (h : RunsProgram e Lift.program) :
      ProofSite k S e Lift.program 41421 true (Lift.reader e) (Lift.leaf e).cap
        (hashStep Poseidon.permute (Lift.child e)) (Lift.childClaim e)
  | step (i : Fin 2) (h : RunsProgram e (S.program i)) {c frame} (hc : (c, frame) ∈ Step.calls e) :
      ProofSite k S e (S.program i) (S.recursionAt i) true frame (Step.record e).cap
        (hashStep Poseidon.permute c.1) c.2

structure Node.ReductionInput where
  state : F
  seed : ClaimReduction.Start
  claims : List BClaim

def Node.liftReduction (e : Execution) : Node.ReductionInput :=
  let frame := cell e.memory (e.fp + 636)
  ⟨frame + 542, ClaimReduction.startAt e.memory false frame Node.liftCap,
    [Node.claims e 0, Node.claims e 1]⟩

def Node.pairReduction (k : Node.Caps) (e : Execution) : Node.ReductionInput :=
  let frame := cell e.memory (e.fp + 647)
  ⟨frame + 568, ClaimReduction.startAt e.memory false frame (Node.pairCap k),
    [halfClaim 0 (Node.leaves e 0).claim, halfClaim 1 (Node.leaves e 1).claim]⟩

inductive ReductionSite (k : Node.Caps) (S : StepPrograms) (e : Execution) :
    F → ClaimReduction.Start → List BClaim → BClaim → Prop
  | nodeLift (h : RunsProgram e (Node.program k)) :
      ReductionSite k S e (Node.liftReduction e).state (Node.liftReduction e).seed
        (Node.liftReduction e).claims (Node.nodeLift e)
  | nodePair (h : RunsProgram e (Node.program k)) :
      ReductionSite k S e (Node.pairReduction k e).state (Node.pairReduction k e).seed
        (Node.pairReduction k e).claims (Node.nodePair e)
  | lift (h : RunsProgram e Lift.program) :
      ReductionSite k S e (cell e.memory (e.fp + 455) + 542)
        (ClaimReduction.startAt e.memory false (cell e.memory (e.fp + 455)) (Lift.leaf e).cap)
        [(Lift.child e).claim, Lift.childClaim e] (Lift.leaf e).claim
  | step (h : RunsStep S e) (hne : Step.children e ≠ []) :
      ReductionSite k S e (cell e.memory (e.fp + 188) + 542)
        (ClaimReduction.startAt e.memory true (cell e.memory (e.fp + 188)) (Step.record e).cap)
        ((Step.children e).flatMap fun c => [c.1.claim, c.2]) (Step.record e).claim

variable {k : Node.Caps} {S : StepPrograms}

/-- The state and the capacity are determined by the call site, including
the two different domains used in the same execution of the node. -/
theorem ReductionSite.computed {e fs cap cs out} (s : ReductionSite k S e fs cap cs out) :
    ClaimReduction.Computed e.memory Poseidon.permute out.1.length fs cap cs out := by
  cases s with
  | nodeLift h =>
    obtain ⟨_, v⟩ := h
    obtain ⟨_, _, _, one, ones⟩ := Node.start Poseidon.permute v
    obtain ⟨_, call, _⟩ := Node.node_spec Poseidon.permute (node_recursion_returns v)
      (node_reductions_return v _ (.inl rfl)) (node_reductions_return v _ (.inr rfl)) v
    exact ReductionFrame.computed call (by simp [Node.liftReduction]) ones one
      (Node.Reduce.reduce_bytecode_claims _ _)
  | nodePair h =>
    obtain ⟨_, v⟩ := h
    obtain ⟨_, _, _, one, ones⟩ := Node.start Poseidon.permute v
    obtain ⟨_, _, call⟩ := Node.node_spec Poseidon.permute (node_recursion_returns v)
      (node_reductions_return v _ (.inl rfl)) (node_reductions_return v _ (.inr rfl)) v
    exact ReductionFrame.computed call (by simp [Node.pairReduction]) ones one
      (Node.Reduce.reduce_original_bytecode_claims _ _)
  | lift h =>
    obtain ⟨_, v⟩ := h
    obtain ⟨_, _, one, ones⟩ := Lift.start Poseidon.permute v
    obtain ⟨_, _, _, _, _, _, call⟩ :=
      Lift.lift_spec Poseidon.permute (lift_recursion_returns v) (lift_reduction_returns v) v
    exact ReductionFrame.computed call (by simp) ones one (Lift.Reduce.reduce_bytecode_claims _ _)
  | step h hne =>
    obtain ⟨i, _, v⟩ := h
    obtain ⟨ones, one⟩ := S.start i v
    obtain ⟨_, _, hl, _, _, call⟩ := S.main i v
    exact ReductionFrame.computed (call hne) (Step.reduction_count hl hne) ones one
      (S.reduce i e.memory)

/-! ## The chain -/

variable (k S) in
open Classical in
/-- **The chain of the node with capacities `k`, the lift, and the step programs of `S`.** The
node fixes the expected capacities. Each Step rule is represented by a `StatedAt` frame in its
program. -/
noncomputable def programsOf : Programs BClaim where
  node := Node.program k
  lift := Lift.program
  pair := pairProgram (S.program 0) (S.program 1)
  step := S.program
  rule := fun i cs s => ∃ e, StatedAt Poseidon.permute (S.program i) (S.ruleAt i) 2 e cs s
  maxChildren := fun _ => 2
  capOf := fun P => if P = Lift.program then Node.liftCap
    else if P = S.program 0 then Node.halfCap k 0 else Node.halfCap k 1
  TrueOf := trueOf
  half := halfClaim
  hashStep := hashStep Poseidon.permute
  hashLeaf := hashLeaf Poseidon.permute
  Verified := fun e cap x c => ∃ p pc masked fp, ProofSite k S e p pc masked fp cap x c ∧
    Reader.Started Poseidon.permute p pc masked e fp cap x c
  Reduced := fun e cs out => ∃ fs cap, ReductionSite k S e fs cap cs out
  nodeLift := Node.nodeLift
  nodePair := Node.nodePair
  Reads := fun e a => ReadsInfo e a ∧
    ((RunsProgram e Lift.program ∧ a = Lift.child e) ∨
      (RunsStep S e ∧ (a = Step.record e ∨ ∃ c ∈ Step.children e, a = c.1)))
  ReadsLeaf := fun e a => ReadsInfo e a ∧
    ((RunsProgram e Lift.program ∧ a = Lift.leaf e) ∨
      (RunsProgram e (Node.program k) ∧ ∃ i, a = Node.leaves e i))

theorem capOf_lift : (programsOf k S).capOf (programsOf k S).lift = Node.liftCap :=
  ite_eq_left rfl

theorem capOf_step (i : Fin 2) :
    (programsOf k S).capOf ((programsOf k S).step i) = Node.halfCap k i := by
  fin_cases i
  · exact (ite_eq_right (S.ne_lift 0)).trans (ite_eq_left rfl)
  · exact (ite_eq_right (S.ne_lift 1)).trans (ite_eq_right S.ne)

theorem step_calls (i : Fin 2) {e : Execution} {x : List F}
    (h : e.Valid Poseidon.permute ((programsOf k S).step i) x) :
    let a := Step.record e
    let ch := Step.children e
    (programsOf k S).hashStep a = x ∧ (programsOf k S).Reads e a ∧
      ch.length ≤ (programsOf k S).maxChildren i ∧
      (∀ c ∈ ch, c.1.cap = a.cap ∧ (programsOf k S).Reads e c.1 ∧
        (programsOf k S).Verified e a.cap ((programsOf k S).hashStep c.1) c.2) ∧
      (programsOf k S).rule i (ch.map (·.1.statement)) a.statement ∧ RunsStep S e := by
  obtain ⟨h1, hr, h2, h3, h4, _⟩ := S.main i h
  have run : RunsStep S e := ⟨i, x, h⟩
  refine ⟨h1, ⟨hr, .inr ⟨run, .inl rfl⟩⟩, h2, fun c hc => ?_, ⟨e, h4⟩, run⟩
  obtain ⟨cap, read, fp, mem, call⟩ := h3 c hc
  exact ⟨cap, ⟨read, .inr ⟨run, .inr ⟨c, hc, rfl⟩⟩⟩, S.program i, S.recursionAt i, true, fp,
    .step i ⟨x, h⟩ mem, (S.reader i h).started call⟩

theorem lift_calls {e : Execution} {x : List F}
    (h : e.Valid Poseidon.permute (programsOf k S).lift x) :
    let a := Lift.leaf e
    let b := Lift.child e
    (programsOf k S).hashLeaf a = x ∧ (programsOf k S).ReadsLeaf e a ∧
      (programsOf k S).Reads e b ∧ b.cap = a.cap ∧ b.statement = a.statement ∧
      (programsOf k S).Verified e a.cap ((programsOf k S).hashStep b) (Lift.childClaim e) := by
  obtain ⟨h1, hr, hr', h2, h3, h4, _⟩ :=
    Lift.lift_spec Poseidon.permute (lift_recursion_returns h) (lift_reduction_returns h) h
  have run : RunsProgram e Lift.program := ⟨x, h⟩
  exact ⟨h1, ⟨hr, .inl ⟨run, rfl⟩⟩, ⟨hr', .inl ⟨run, rfl⟩⟩, h2, h3,
    Lift.program, 41421, true, Lift.reader e, .lift run, (lift_reader h).started h4⟩

theorem node_calls {e : Execution} {st : List F}
    (h : e.Valid Poseidon.permute (programsOf k S).node st) (i : Fin 2) :
    let a := Node.leaves e i
    a.cap = (programsOf k S).capOf ((programsOf k S).step i) ∧ a.statement = st ∧
      (programsOf k S).ReadsLeaf e a ∧
      (programsOf k S).Verified e ((programsOf k S).capOf (programsOf k S).lift)
        ((programsOf k S).hashLeaf a) (Node.claims e i) := by
  obtain ⟨h1, _, _⟩ :=
    Node.node_spec Poseidon.permute (node_recursion_returns h)
      (node_reductions_return h _ (.inl rfl)) (node_reductions_return h _ (.inr rfl)) h
  have run : RunsProgram e (Node.program k) := ⟨st, h⟩
  refine ⟨(h1 i).1.trans (capOf_step i).symm, (h1 i).2.1, ⟨(h1 i).2.2.1, .inr ⟨run, i, rfl⟩⟩, ?_⟩
  rw [capOf_lift]
  exact ⟨Node.program k, 40198, false, Node.reader e i, .node run i,
    (node_reader h).started (h1 i).2.2.2⟩

variable (k S) in
/-- The entry-point proofs and their return conditions give the local
requirements for recursive composition. -/
theorem specOf : (programsOf k S).Spec where
  step i e _ h := by
    obtain ⟨hx, hr, hn, hc, hs, run⟩ := step_calls i h
    exact ⟨Step.record e, Step.children e, hx, hr, hn, hc, hs, fun hne => ⟨_, _, .step run hne⟩⟩
  lift e x h := by
    obtain ⟨hx, hr, hr', hc, hs, hv⟩ := lift_calls h
    exact ⟨Lift.leaf e, Lift.child e, Lift.childClaim e, hx, hr, hr', hc, hs, hv,
      _, _, .lift ⟨x, h⟩⟩
  node e st h := ⟨Node.leaves e, Node.claims e, node_calls h,
    ⟨_, _, .nodeLift ⟨st, h⟩⟩, ⟨_, _, .nodePair ⟨st, h⟩⟩⟩
  half := fun i c h => by
    have h' := half_true (a := S.program 0) (b := S.program 1)
      (by rw [length_bytecode, length_bytecode, S.size 0, S.size 1]) i h
    fin_cases i
    · exact h'
    · exact h'

/-!
## Public region and bytecode checks
-/

/-- The 21- and 22-coordinate claims decode at fixed offsets in the public region. -/
theorem Node.region {e : Execution} {st cap : List F} {lift spark : BClaim}
    (hcap : cap.length = 8) (hl : lift.1.length = 21) (hs : spark.1.length = 22)
    (h : ∀ i, (hi : i < (nodeRegion lift spark cap st).values.length) →
      e.memory.cell ((nodeRegion lift spark cap st).start + i)
        = (nodeRegion lift spark cap st).values[i]) :
    Node.nodeLift e = lift ∧ Node.nodePair e = spark := by
  have hA : ((lift.1 ++ [lift.2]).flatMap EF.toList).length = 110 := by
    rw [length_flatMap_toList, List.length_append, hl]
    rfl
  have hB : ((spark.1 ++ [spark.2]).flatMap EF.toList).length = 115 := by
    rw [length_flatMap_toList, List.length_append, hs]
    rfl
  have hv : (nodeRegion lift spark cap st).values
      = [0x4e4f4431, 2, 0, 0, 0, 0, 0, 0].map natToF
        ++ ((lift.1 ++ [lift.2]).flatMap EF.toList ++ ([0, 0] ++ (cap
        ++ ((spark.1 ++ [spark.2]).flatMap EF.toList ++ ([0, 0, 0, 0, 0] ++ st))))) := by
    simp only [nodeRegion, flatClaim, hA, hB, List.append_assoc]
    rfl
  have hlen : (nodeRegion lift spark cap st).values.length = 248 + st.length := by
    rw [hv]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hA, hB,
      hcap]
    omega
  constructor
  · have hc := cells_of_region e.memory (start := 4096) h 8 110 (by omega) (by decide)
    rw [hv, List.drop_left' (by rfl), List.take_left' hA] at hc
    rw [Node.nodeLift, ← hl]
    exact claimAt_eq e.memory lift (by rw [hl]; exact hc)
  · have hc := cells_of_region e.memory (start := 4096) h 128 115 (by omega) (by decide)
    rw [hv, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      List.drop_left' (by
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hA,
          hcap]),
      List.take_left' hB] at hc
    rw [Node.nodePair, ← hs]
    exact claimAt_eq e.memory spark (by rw [hs]; exact hc)

theorem wellFormed_of_wfb {i : Instruction} (h : wfb i = true) : i.WellFormed := by
  cases i <;> simp_all [wfb, Instruction.WellFormed]

theorem mem_of_lookup {hs : List (ℕ × Instruction)} {n : ℕ} {x : Instruction}
    (h : hs.lookup n = some x) : ∃ q ∈ hs, q.2 = x := by
  induction hs with
  | nil => simp at h
  | cons q hs ih =>
    rw [List.lookup_cons] at h
    split at h
    · exact ⟨q, List.mem_cons_self, Option.some_inj.mp h⟩
    · obtain ⟨r, hr, rfl⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, rfl⟩

/-- A program of well-formed chunks with well-formed holes is well formed. -/
theorem withHoles_wellFormed {p : Program} {cs : List (Array Instruction)}
    {hs : List (ℕ × Instruction)} (hp : p = ⟨withHoles (ofChunks cs).code hs⟩)
    (h : cs.all (fun c => c.toList.all wfb) = true) (hh : hs.all (fun x => wfb x.2) = true) :
    p.WellFormed := by
  subst hp
  have base := ofChunks_wellFormed h
  intro j hj
  simp only [withHoles, Array.getElem_ofFn]
  cases hl : hs.lookup j with
  | none => exact base j (by simpa [withHoles_size] using hj)
  | some x =>
    obtain ⟨q, hq, rfl⟩ := mem_of_lookup hl
    exact wellFormed_of_wfb (List.all_eq_true.mp hh q hq)

variable (k) in
/-- The node's instructions are well formed, whatever its capacities: the chunks checked by the
kernel, the holes by their shape. -/
theorem node_wellFormed : (Node.program k).WellFormed :=
  withHoles_wellFormed (Node.program_eq k) (by decide +kernel) rfl

/-- Each target of a recursive proof reader meets the verifier's
instruction bounds, checked against its compiled chunks. -/
theorem reader_target_wellFormed {p : Program}
    (h : p = (programsOf k S).lift ∨ ∃ i, p = (programsOf k S).step i) : p.WellFormed := by
  rcases h with rfl | ⟨i, rfl⟩
  · change Lift.program.WellFormed
    exact Lift.program_eq ▸ ofChunks_wellFormed (by decide +kernel)
  · exact S.wellFormed i

/-!
## Terminal witness
-/

variable (k S) in
abbrev Node.WitnessOf (N : ℕ) (b : TInput) (e : Execution) : Prop :=
  NodeWitness (programsOf k S) N 17 Node.liftCap b e

variable (k S) in
/-- Bound the joint event of Node acceptance and absence of a matching
terminal witness. The witness leaves recursive coverage conditional. -/
theorem terminal_chain_of (profile : Profile) {N : ℕ} (hN : 23 ≤ N)
    {cfg : WhirConfig} (hcfg : nodeTable profile.logInvRate N = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = N)
    (A : List F → HComp {b : TInput // b.Small})
    (hroot : ∀ root E₀ b E₁, HRuns (A root) E₀ b E₁ → b.1.fixed.root = root)
    (Q : ℕ) (hQ : (treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0)
        (fixedTable (programsOf k S).pair (programsOf k S).lift (programsOf k S).node N)
        (lh cfg 0)) (lh cfg 0) 0
      >>= fun D => A (encode240 D)).QueryCostAtMost hashCost Q) :
    Pr (hrun (kexperiment (treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0)
          (fixedTable (programsOf k S).pair (programsOf k S).lift (programsOf k S).node N)
          (lh cfg 0)) (lh cfg 0) 0
          >>= fun D => A (encode240 D))
          (tVerify nodeTable profile 17)))
        (fun o => o.2.2 = true ∧ (∃ spark lift, NodeInput N 17 Node.liftCap o.1.1 spark lift)
          ∧ ¬ ∃ e, Node.WitnessOf k S N o.1.1 e ∧
            TraceFrom nodeTable profile 17 nodeParams o.1.1 o.2.1 e)
      ≤ ((Q + nodeQV N 17 8 nodeCW : ℕ) : ℚ)
        * (kfsDelta (1 / 2 ^ nodeBits) (Q + nodeQV N 17 8 nodeCW)
          + nodeT N 17 8 nodeCW / 256 ^ 30) :=
  terminal_chain_node profile 17 hN (programsOf k S) Node.liftCap (specOf k S) (node_wellFormed k)
    (Node.size_eq k) (fun _ _ h => h)
    (by
      rw [length_bytecode]
      show 16 * ((S.program 0).code ++ (S.program 1).code).size = _
      rw [Array.size_append, S.size 0, S.size 1]
      rfl)
    (by rw [length_bytecode]; exact congrArg (16 * ·) Lift.size_eq)
    (by rw [length_bytecode]; exact congrArg (16 * ·) (Node.size_eq k))
    (fun _ _ _ _ _ hl hs h => Node.region rfl hl hs h) hcfg hnv A hroot Q hQ

end Guest
