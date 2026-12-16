module

public import ZkGuest.Node.Main
public import ZkGuest.Node.GenRecursion
public import ZkGuest.Node.GenReduce
public import ZkGuest.Lift.GenReduce
public import ZkGuest.Step0.GenReduce
public import ZkGuest.Step1.GenReduce
public import ZkGuest.ReductionSound
public import ZkGuest.Lift.GenZk
public import ZkGuest.Step0.GenZk
public import ZkGuest.Step1.GenZk
public import ZkGuest.Lift.Main
public import ZkGuest.Step0.Main
public import ZkGuest.Step1.Main
public import ZkLeanVM.Chain.Table
public import ZkLeanVM.Sound

@[expose] public section

/-!
# The four programs, as the chain's

The node, the lift and the two step programs of the vectors are a chain's programs
(`programs`): a proof is read, claims are reduced and a rule is asked where a run of one of them
calls the function that does it. What `Chain.Programs.Spec` asks of them is what their `main`s
do (`spec`): the functions they call are read to their returns, the readers of a proof
(`node_recursion_returns`, `lift_recursion_returns`, `step0_recursion_returns`,
`step1_recursion_returns`) and the reductions. For each reduction we also retain
the state, seed and sumcheck equations of the call (`ClaimReduction.Computed`).
Each valid execution fixes the relevant records and call arguments by its frame
addresses. The node's two claims are the ones its region has (`Node.region`),
its instructions are well formed (`node_wellFormed`), and the tables are of the sizes
the fixed polynomial has.

The terminal theorem gives a valid execution of the node with both table claims true
in the random-oracle model. The abstract chain argument needs an ideal family
containing that execution. The sample rules accept any eight-field statement.
-/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain ZkLeanVM.Whir
open ZkLeanVM.Terminal ZkLeanVM.Fs ZkStatement.Rpm

/-- **The node's reader of a proof returns to its caller**, in a valid execution: `recursion`,
read from its first instruction to its return, on the memory `main` laid its constants in. -/
theorem node_recursion_returns {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Node.program x) :
    Returns Poseidon.permute Node.program e.memory e.steps 40198 := by
  obtain ⟨-, -, h8, h32, hones⟩ := Node.start Poseidon.permute h
  obtain ⟨⟨κ, hκ, -, hle⟩, -⟩ := h
  intro d fp s
  obtain ⟨d', -, s', -⟩ := Node.Recursion.recursion Poseidon.permute e.memory
    (by rw [hκ]; exact Nat.pow_le_pow_right (by decide) hle) hones h32 h8 s
  exact ⟨d', s'⟩

/-- **The node's reductions return to their caller on two claims**, in a valid execution:
`reduce_bytecode_claims` and `reduce_original_bytecode_claims`, read to their returns (on
another count they jump by it: it is two where the node's `main` calls them). -/
theorem node_reductions_return {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Node.program x) :
    ∀ pc, pc = 40216 ∨ pc = 40254 → ∀ d fp,
      After Poseidon.permute Node.program e.memory e.steps d ⟨pc, fp⟩ →
      cell e.memory (fp + 3) = 2 →
      ∃ d', After Poseidon.permute Node.program e.memory e.steps d'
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

/-- **The lift's reduction returns to its caller on two to four claims**, in a valid
execution: `reduce_bytecode_claims`, read to its return. -/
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

/-- **A step's reduction returns to its caller on two to four claims**, in a valid
execution: `reduce_bytecode_claims`, read to its return. -/
theorem step0_reduction_returns {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Step0.program x) : ∀ d fp,
      After Poseidon.permute Step0.program e.memory e.steps d ⟨40819, fp⟩ →
      (∃ K, 2 ≤ K ∧ K ≤ 4 ∧ cell e.memory (fp + 3) = natToF K) →
      ∃ d', After Poseidon.permute Step0.program e.memory e.steps d'
        ⟨cell e.memory fp, cell e.memory (fp + 1)⟩ := by
  obtain ⟨-, -, h32, hones⟩ := Step0.start Poseidon.permute h
  rintro d fp s ⟨K, hlo, hhi, harg⟩
  obtain ⟨d', -, s', -⟩ :=
    Step0.Reduce.reduce_bytecode_claims Poseidon.permute e.memory hones h32 K hlo hhi harg s
  exact ⟨d', s'⟩

/-- **A step's reduction returns to its caller on two to four claims**, in a valid
execution: `reduce_bytecode_claims`, read to its return. -/
theorem step1_reduction_returns {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Step1.program x) : ∀ d fp,
      After Poseidon.permute Step1.program e.memory e.steps d ⟨40819, fp⟩ →
      (∃ K, 2 ≤ K ∧ K ≤ 4 ∧ cell e.memory (fp + 3) = natToF K) →
      ∃ d', After Poseidon.permute Step1.program e.memory e.steps d'
        ⟨cell e.memory fp, cell e.memory (fp + 1)⟩ := by
  obtain ⟨-, -, h32, hones⟩ := Step1.start Poseidon.permute h
  rintro d fp s ⟨K, hlo, hhi, harg⟩
  obtain ⟨d', -, s', -⟩ :=
    Step1.Reduce.reduce_bytecode_claims Poseidon.permute e.memory hones h32 K hlo hhi harg s
  exact ⟨d', s'⟩

/-- **The lift's reader of a masked proof returns to its caller**, in a valid execution:
`zk_recursion`, read from its first instruction to its return with the functions it calls, on
the memory `main` laid its constants in. -/
theorem lift_recursion_returns {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Lift.program x) :
    Returns Poseidon.permute Lift.program e.memory e.steps 41421 := by
  obtain ⟨-, h8, h32, hones⟩ := Lift.start Poseidon.permute h
  obtain ⟨⟨κ, hκ, -, hle⟩, -⟩ := h
  intro d fp s
  obtain ⟨d', -, s', -⟩ := Lift.Zk.zk_recursion_n_pads_1768 Poseidon.permute e.memory
    ⟨by rw [hκ]; exact Nat.pow_le_pow_right (by decide) hle, hones, h32, h8⟩ s
  exact ⟨d', s'⟩

/-- **A step's reader of a masked proof returns to its caller**, in a valid execution:
`zk_recursion`, read from its first instruction to its return with the functions it calls, on
the memory `main` laid its constants in. -/
theorem step0_recursion_returns {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Step0.program x) :
    Returns Poseidon.permute Step0.program e.memory e.steps 41382 := by
  obtain ⟨-, h8, h32, hones⟩ := Step0.start Poseidon.permute h
  obtain ⟨⟨κ, hκ, -, hle⟩, -⟩ := h
  intro d fp s
  obtain ⟨d', -, s', -⟩ := Step0.Zk.zk_recursion_n_pads_1768 Poseidon.permute e.memory
    ⟨by rw [hκ]; exact Nat.pow_le_pow_right (by decide) hle, hones, h32, h8⟩ s
  exact ⟨d', s'⟩

/-- **A step's reader of a masked proof returns to its caller**, in a valid execution:
`zk_recursion`, read from its first instruction to its return with the functions it calls, on
the memory `main` laid its constants in. -/
theorem step1_recursion_returns {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Step1.program x) :
    Returns Poseidon.permute Step1.program e.memory e.steps 41382 := by
  obtain ⟨-, h8, h32, hones⟩ := Step1.start Poseidon.permute h
  obtain ⟨⟨κ, hκ, -, hle⟩, -⟩ := h
  intro d fp s
  obtain ⟨d', -, s', -⟩ := Step1.Zk.zk_recursion_n_pads_1768 Poseidon.permute e.memory
    ⟨by rw [hκ]; exact Nat.pow_le_pow_right (by decide) hle, hones, h32, h8⟩ s
  exact ⟨d', s'⟩

/-! ## The programs differ -/

theorem step0_ne_lift : Step0.program ≠ Lift.program := fun h => by
  have h66 : Step0.program.code[66]? = Lift.program.code[66]? := by rw [h]
  simp only [guest_code] at h66
  exact absurd h66 (by decide)

theorem step1_ne_lift : Step1.program ≠ Lift.program := fun h => by
  have h66 : Step1.program.code[66]? = Lift.program.code[66]? := by rw [h]
  simp only [guest_code] at h66
  exact absurd h66 (by decide)

theorem step1_ne_step0 : Step1.program ≠ Step0.program := fun h => by
  have h' : Step1.program.code[40902]? = Step0.program.code[40902]? := by rw [h]
  simp only [guest_code] at h'
  exact absurd h' (by decide)

/-! ## The chain's programs -/

private theorem computation {e : Execution} {p : Program} {pc fp offset : F} {width : ℕ}
    {cap : List F} {cs : List BClaim} {out : BClaim}
    (h : ReductionFrame Poseidon.permute p pc width e fp cap cs out)
    (hc : 2 ≤ cs.length ∧ cs.length ≤ 4) (ones : Ones e.memory) (one : ef e.memory 32 = 1)
    (run : ∀ {n d : ℕ} {fp : F}, Ones e.memory → ef e.memory 32 = 1 → ∀ K : ℕ, 2 ≤ K →
      K ≤ 4 → cell e.memory (fp + 3) = natToF K →
      After Poseidon.permute p e.memory n d ⟨pc, fp⟩ →
      ∃ d', d ≤ d' ∧ After Poseidon.permute p e.memory n d'
        ⟨cell e.memory fp, cell e.memory (fp + 1)⟩ ∧
        ClaimReduction.Spec e.memory Poseidon.permute width offset fp) :
    ClaimReduction.Computed e.memory Poseidon.permute out.1.length (fp + offset)
      (cap.modifyHead (· + 1)) cs out := by
  obtain ⟨d, s, rfl, rfl, rfl⟩ := h
  simp only [ClaimReduction.inputs, List.length_map, List.length_range] at hc
  obtain ⟨_, _, _, h⟩ := run ones one _ hc.1 hc.2 (natToF_val_self _).symm s
  rw [show (claimAt e.memory (cell e.memory (fp + 4)) width).1.length = width by
    simp [claimAt, efs]]
  exact h

private theorem step_count {ch : List (StepInfo BClaim × BClaim)}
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

def RunsStep (e : Execution) : Prop :=
  RunsProgram e Step0.program ∨ RunsProgram e Step1.program

inductive ProofSite (e : Execution) : List F → List F → BClaim → Prop
  | node (h : RunsProgram e Node.program) (i : Fin 2) :
      ProofSite e Node.liftCap (hashLeaf Poseidon.permute (Node.leaves e i)) (Node.claims e i)
  | lift (h : RunsProgram e Lift.program) :
      ProofSite e (Lift.leaf e).cap (hashStep Poseidon.permute (Lift.child e)) (Lift.childClaim e)
  | step (h : RunsStep e) {c} (hc : c ∈ Step.children e) :
      ProofSite e (Step.record e).cap (hashStep Poseidon.permute c.1) c.2

inductive ReductionSite (e : Execution) : F → List F → List BClaim → BClaim → Prop
  | nodeLift (h : RunsProgram e Node.program) :
      ReductionSite e (cell e.memory (e.fp + 636) + 542) Node.liftCap
        [Node.claims e 0, Node.claims e 1] (Node.nodeLift e)
  | nodePair (h : RunsProgram e Node.program) :
      ReductionSite e (cell e.memory (e.fp + 647) + 568) Node.pairCap
        [halfClaim 0 (Node.leaves e 0).claim, halfClaim 1 (Node.leaves e 1).claim]
        (Node.nodePair e)
  | lift (h : RunsProgram e Lift.program) :
      ReductionSite e (cell e.memory (e.fp + 455) + 542) (Lift.leaf e).cap
        [(Lift.child e).claim, Lift.childClaim e] (Lift.leaf e).claim
  | step (h : RunsStep e) (hne : Step.children e ≠ []) :
      ReductionSite e (cell e.memory (e.fp + 188) + 542) (Step.record e).cap
        ((Step.children e).flatMap fun c => [c.1.claim, c.2]) (Step.record e).claim

/-- The state and the capacity are determined by the call site, including
the two different domains used in the same execution of the node. -/
theorem ReductionSite.computed {e fs cap cs out} (s : ReductionSite e fs cap cs out) :
    ClaimReduction.Computed e.memory Poseidon.permute out.1.length fs
      (cap.modifyHead (· + 1)) cs out := by
  cases s with
  | nodeLift h =>
    obtain ⟨_, v⟩ := h
    obtain ⟨_, _, _, one, ones⟩ := Node.start Poseidon.permute v
    obtain ⟨_, call, _⟩ := Node.node_spec Poseidon.permute (node_recursion_returns v)
      (node_reductions_return v _ (.inl rfl)) (node_reductions_return v _ (.inr rfl)) v
    exact computation call (by simp) ones one (Node.Reduce.reduce_bytecode_claims _ _)
  | nodePair h =>
    obtain ⟨_, v⟩ := h
    obtain ⟨_, _, _, one, ones⟩ := Node.start Poseidon.permute v
    obtain ⟨_, _, call⟩ := Node.node_spec Poseidon.permute (node_recursion_returns v)
      (node_reductions_return v _ (.inl rfl)) (node_reductions_return v _ (.inr rfl)) v
    exact computation call (by simp) ones one (Node.Reduce.reduce_original_bytecode_claims _ _)
  | lift h =>
    obtain ⟨_, v⟩ := h
    obtain ⟨_, _, one, ones⟩ := Lift.start Poseidon.permute v
    obtain ⟨_, _, _, _, _, _, call⟩ :=
      Lift.lift_spec Poseidon.permute (lift_recursion_returns v) (lift_reduction_returns v) v
    exact computation call (by simp) ones one (Lift.Reduce.reduce_bytecode_claims _ _)
  | step h hne =>
    rcases h with ⟨_, v⟩ | ⟨_, v⟩
    · obtain ⟨_, _, one, ones⟩ := Step0.start Poseidon.permute v
      obtain ⟨_, _, hl, _, _, call⟩ :=
        Step0.step_spec Poseidon.permute (step0_recursion_returns v) (step0_reduction_returns v) v
      exact computation (call hne) (step_count hl hne) ones one (Step0.Reduce.reduce_bytecode_claims _ _)
    · obtain ⟨_, _, one, ones⟩ := Step1.start Poseidon.permute v
      obtain ⟨_, _, hl, _, _, call⟩ :=
        Step1.step_spec Poseidon.permute (step1_recursion_returns v) (step1_reduction_returns v) v
      exact computation (call hne) (step_count hl hne) ones one (Step1.Reduce.reduce_bytecode_claims _ _)

open Classical in
/-- **The chain's programs.** A step's rule is its rule's function being asked in a run; the
capacities are the ones the node holds. -/
noncomputable def programs : Programs BClaim where
  node := Node.program
  lift := Lift.program
  pair := pairProgram Step0.program Step1.program
  step := ![Step0.program, Step1.program]
  rule := ![fun cs s => ∃ e, StatedAt Poseidon.permute Step0.program 40902 2 e cs s,
    fun cs s => ∃ e, StatedAt Poseidon.permute Step1.program 40902 2 e cs s]
  maxChildren := fun _ => 2
  capOf := fun P => if P = Lift.program then Node.liftCap
    else if P = Step0.program then Node.halfCap 0 else Node.halfCap 1
  TrueOf := trueOf
  half := halfClaim
  hashStep := hashStep Poseidon.permute
  hashLeaf := hashLeaf Poseidon.permute
  Verified := fun e cap x c => ProofSite e cap x c ∧ (Node.Verified Poseidon.permute e cap x c
    ∨ Lift.Verified Poseidon.permute e cap x c ∨ Step0.Verified Poseidon.permute e cap x c
    ∨ Step1.Verified Poseidon.permute e cap x c)
  Reduced := fun e cs out => ∃ fs cap, ReductionSite e fs cap cs out
  nodeLift := Node.nodeLift
  nodePair := Node.nodePair
  Reads := fun e a => ReadsInfo e a ∧
    ((RunsProgram e Lift.program ∧ a = Lift.child e) ∨
      (RunsStep e ∧ (a = Step.record e ∨ ∃ c ∈ Step.children e, a = c.1)))
  ReadsLeaf := fun e a => ReadsInfo e a ∧
    ((RunsProgram e Lift.program ∧ a = Lift.leaf e) ∨
      (RunsProgram e Node.program ∧ ∃ i, a = Node.leaves e i))

theorem capOf_lift : programs.capOf programs.lift = Node.liftCap := ite_eq_left rfl

/-- A reduction of the compiled programs can only hide an incorrect
input at an exceptional draw of the transcript of that execution. -/
theorem reduction_bad {e : Execution} {cs : List BClaim} {out : BClaim} {p : Program}
    (h : programs.Reduced e cs out) (ht : programs.TrueOf p out)
    (hw : ¬ ∀ c ∈ cs, programs.TrueOf p c) :
    ∃ fs cap, ReductionSite e fs cap cs out ∧
      ClaimReduction.BadChallenge e.memory fs p cs out := by
  obtain ⟨fs, cap, hc⟩ := h
  exact ⟨fs, cap, hc, hc.computed.bad_of_false (p := p) ht hw⟩

theorem capOf_step (i : Fin 2) : programs.capOf (programs.step i) = Node.halfCap i := by
  fin_cases i
  · exact (ite_eq_right step0_ne_lift).trans (ite_eq_left rfl)
  · exact (ite_eq_right step1_ne_lift).trans (ite_eq_right step1_ne_step0)

theorem step_calls (i : Fin 2) {e : Execution} {x : List F}
    (h : e.Valid Poseidon.permute (programs.step i) x) :
    let a := Step.record e
    let ch := Step.children e
    programs.hashStep a = x ∧ programs.Reads e a ∧ ch.length ≤ programs.maxChildren i ∧
      (∀ c ∈ ch, c.1.cap = a.cap ∧ programs.Reads e c.1 ∧
        programs.Verified e a.cap (programs.hashStep c.1) c.2) ∧
      programs.rule i (ch.map (·.1.statement)) a.statement ∧ RunsStep e := by
    fin_cases i
    · obtain ⟨h1, hr, h2, h3, h4, _⟩ :=
        Step0.step_spec Poseidon.permute (step0_recursion_returns h) (step0_reduction_returns h) h
      have run : RunsStep e := .inl ⟨x, h⟩
      exact ⟨h1, ⟨hr, .inr ⟨run, .inl rfl⟩⟩, h2,
        fun c hc' => ⟨(h3 c hc').1, ⟨(h3 c hc').2.1, .inr ⟨run, .inr ⟨c, hc', rfl⟩⟩⟩,
          .step run hc', .inr (.inr (.inl (h3 c hc').2.2))⟩,
        ⟨e, h4⟩, run⟩
    · obtain ⟨h1, hr, h2, h3, h4, _⟩ :=
        Step1.step_spec Poseidon.permute (step1_recursion_returns h) (step1_reduction_returns h) h
      have run : RunsStep e := .inr ⟨x, h⟩
      exact ⟨h1, ⟨hr, .inr ⟨run, .inl rfl⟩⟩, h2,
        fun c hc' => ⟨(h3 c hc').1, ⟨(h3 c hc').2.1, .inr ⟨run, .inr ⟨c, hc', rfl⟩⟩⟩,
          .step run hc', .inr (.inr (.inr (h3 c hc').2.2))⟩,
        ⟨e, h4⟩, run⟩

theorem lift_calls {e : Execution} {x : List F} (h : e.Valid Poseidon.permute programs.lift x) :
    let a := Lift.leaf e
    let b := Lift.child e
    programs.hashLeaf a = x ∧ programs.ReadsLeaf e a ∧ programs.Reads e b ∧ b.cap = a.cap ∧
      b.statement = a.statement ∧ programs.Verified e a.cap (programs.hashStep b) (Lift.childClaim e) := by
    obtain ⟨h1, hr, hr', h2, h3, h4, _⟩ :=
      Lift.lift_spec Poseidon.permute (lift_recursion_returns h) (lift_reduction_returns h) h
    have run : RunsProgram e Lift.program := ⟨x, h⟩
    exact ⟨h1, ⟨hr, .inl ⟨run, rfl⟩⟩, ⟨hr', .inl ⟨run, rfl⟩⟩, h2, h3, .lift run, .inr (.inl h4)⟩

theorem node_calls {e : Execution} {st : List F} (h : e.Valid Poseidon.permute programs.node st)
    (i : Fin 2) :
    let a := Node.leaves e i
    a.cap = programs.capOf (programs.step i) ∧ a.statement = st ∧ programs.ReadsLeaf e a ∧
      programs.Verified e (programs.capOf programs.lift) (programs.hashLeaf a) (Node.claims e i) := by
    obtain ⟨h1, _, _⟩ :=
      Node.node_spec Poseidon.permute (node_recursion_returns h)
        (node_reductions_return h _ (.inl rfl)) (node_reductions_return h _ (.inr rfl)) h
    have run : RunsProgram e Node.program := ⟨st, h⟩
    refine ⟨(h1 i).1.trans (capOf_step i).symm, (h1 i).2.1, ⟨(h1 i).2.2.1, .inr ⟨run, i, rfl⟩⟩, ?_⟩
    rw [capOf_lift]
    exact ⟨.node run i, .inl (h1 i).2.2.2⟩

/-- **The programs do what the chain asks of them.** -/
theorem spec : programs.Spec where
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
    have h' := half_true (a := Step0.program) (b := Step1.program)
      (by rw [length_bytecode, length_bytecode, Step0.size_eq, Step1.size_eq]) i h
    fin_cases i
    · exact h'
    · exact h'

/-! ## The node -/

/-- **The node's two claims are the ones its region has**, if they are of the tables' sizes. -/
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

/-- The node's instructions are well formed, each checked by the kernel. -/
theorem node_wellFormed : Node.program.WellFormed :=
  Node.program_eq ▸ ofChunks_wellFormed (by decide +kernel)

/-! ## The chain -/

/-- An accepted node input has a valid execution with both table claims true, up to
the terminal error in the random-oracle model. Deriving the two trees also requires an ideal
family containing such an execution. The terminal bound does not account for its absence. -/
theorem terminal_chain_programs (profile : Profile) {N : ℕ} (hN : 23 ≤ N)
    {cfg : WhirConfig} (hcfg : nodeTable profile.logInvRate N = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = N)
    (A : List F → HComp {b : TInput // b.Small})
    (hroot : ∀ root E₀ b E₁, HRuns (A root) E₀ b E₁ → b.1.fixed.root = root)
    (Q : ℕ) (hQ : (treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0)
        (fixedTable programs.pair programs.lift programs.node N) (lh cfg 0)) (lh cfg 0) 0
      >>= fun D => A (encode240 D)).QueryCostAtMost hashCost Q) :
    Pr (hrun (kexperiment (treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0)
          (fixedTable programs.pair programs.lift programs.node N) (lh cfg 0)) (lh cfg 0) 0
          >>= fun D => A (encode240 D))
          (tVerify nodeTable profile 17)))
        (fun o => o.2.2 = true ∧ (∃ spark lift, NodeInput N 17 Node.liftCap o.1.1 spark lift)
          ∧ ¬ ∃ e, NodeEvidence programs e o.1.1.publicInput)
      ≤ ((Q + nodeQV N 17 8 nodeCW : ℕ) : ℚ)
        * (kfsDelta (1 / 2 ^ nodeBits) (Q + nodeQV N 17 8 nodeCW)
          + nodeT N 17 8 nodeCW / 256 ^ 30) :=
  terminal_chain_node profile 17 hN programs Node.liftCap spec node_wellFormed
    Node.size_eq (fun _ _ h => h)
    (by
      rw [length_bytecode]
      show 16 * (Step0.program.code ++ Step1.program.code).size = _
      rw [Array.size_append, Step0.size_eq, Step1.size_eq]
      rfl)
    (by rw [length_bytecode]; exact congrArg (16 * ·) Lift.size_eq)
    (by rw [length_bytecode]; exact congrArg (16 * ·) Node.size_eq)
    (fun _ _ _ _ _ hl hs h => Node.region rfl hl hs h) hcfg hnv A hroot Q hQ

/-- The table has the configuration of the vectors' node, whose fixed polynomial is of `2^23`
cells at rate `1/2^6`: the theorem's `hcfg` and `hnv` hold of it. -/
theorem node_config : ∃ cfg, nodeTable 6 23 = some cfg ∧ cfg.factorAt 0 + nv cfg 1 = 23 := by
  have h : ((nodeTable 6 23).map fun cfg => decide (cfg.factorAt 0 + nv cfg 1 = 23))
      = some true := by decide +kernel
  obtain ⟨cfg, hcfg, hd⟩ := Option.map_eq_some_iff.mp h
  exact ⟨cfg, hcfg, of_decide_eq_true hd⟩

end ZkGuest
