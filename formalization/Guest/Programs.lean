module

public import Guest.NodeChain
public import Guest.Node.Compiled
public import Guest.Step0.GenReduce
public import Guest.Step1.GenReduce
public import Guest.Step0.GenZk
public import Guest.Step1.GenZk
public import Guest.Step0.Main
public import Guest.Step1.Main

@[expose] public section

/-!
# The four compiled programs and the terminal witness

The chain of `Guest/NodeChain.lean` for the two sample Step programs, with the node compiled for
them (`Node.compiled`): `samples` gives what the chain needs of the two programs, from their
`main` proofs and the return conditions of their reader and reduction calls; `programs` is the
chain and `spec` establishes `Programs.Spec` for it.

`terminal_chain_programs` concerns a Node execution with the submitted region
and both table claims true (`Results.Terminal`). An application of
`chain_sound` still needs an ideal family containing that execution
(`Results.Application`). The sample Step rules accept any eight-field statement.
-/

namespace Guest

open LeanVMStatement LeanVMStatement.Verifier LeanVM LeanVM.Guest LeanVM.Chain LeanVM.Whir
open LeanVM.Terminal LeanVM.Fs LeanVMStatement.Rpm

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

theorem step0_reader {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Step0.program x) :
    Reader.Runs Poseidon.permute Step0.program 41375 true e := by
  obtain ⟨-, h8, h32, hones⟩ := Step0.start Poseidon.permute h
  obtain ⟨⟨κ, hκ, -, hle⟩, -⟩ := h
  intro d fp s
  obtain ⟨d', -, s', header⟩ := Step0.Zk.zk_recursion_n_pads_1768 Poseidon.permute e.memory
    ⟨by rw [hκ]; exact Nat.pow_le_pow_right (by decide) hle, hones, h32, h8⟩ s
  exact ⟨d', s', header⟩

theorem step0_recursion_returns {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Step0.program x) :
    Returns Poseidon.permute Step0.program e.memory e.steps 41375 :=
  (step0_reader h).returns

theorem step1_reader {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Step1.program x) :
    Reader.Runs Poseidon.permute Step1.program 41375 true e := by
  obtain ⟨-, h8, h32, hones⟩ := Step1.start Poseidon.permute h
  obtain ⟨⟨κ, hκ, -, hle⟩, -⟩ := h
  intro d fp s
  obtain ⟨d', -, s', header⟩ := Step1.Zk.zk_recursion_n_pads_1768 Poseidon.permute e.memory
    ⟨by rw [hκ]; exact Nat.pow_le_pow_right (by decide) hle, hones, h32, h8⟩ s
  exact ⟨d', s', header⟩

theorem step1_recursion_returns {x : List F} {e : Execution}
    (h : e.Valid Poseidon.permute Step1.program x) :
    Returns Poseidon.permute Step1.program e.memory e.steps 41375 :=
  (step1_reader h).returns

/-!
## Distinguishing compiled programs
-/

theorem step0_ne_lift : Step0.program ≠ Lift.program := fun h => by
  have h66 : Step0.program.code[66]? = Lift.program.code[66]? := by rw [h]
  simp only [guest_code] at h66
  exact absurd h66 (by decide)

theorem step1_ne_lift : Step1.program ≠ Lift.program := fun h => by
  have h66 : Step1.program.code[66]? = Lift.program.code[66]? := by rw [h]
  simp only [guest_code] at h66
  exact absurd h66 (by decide)

theorem step1_ne_step0 : Step1.program ≠ Step0.program := fun h => by
  have h' : Step1.program.code[40895]? = Step0.program.code[40895]? := by rw [h]
  simp only [guest_code] at h'
  exact absurd h' (by decide)

/-!
## The sample chain
-/

/-- The two sample Step programs, for the node. -/
def samples : StepPrograms where
  program := ![Step0.program, Step1.program]
  recursionAt := fun _ => 41375
  reductionAt := fun _ => 40819
  ruleAt := fun _ => 40895
  size i := by
    fin_cases i
    · exact Step0.size_eq
    · exact Step1.size_eq
  wellFormed i := by
    fin_cases i
    · exact Step0.program_eq ▸ ofChunks_wellFormed (by decide +kernel)
    · exact Step1.program_eq ▸ ofChunks_wellFormed (by decide +kernel)
  ne_lift i := by
    fin_cases i
    · exact step0_ne_lift
    · exact step1_ne_lift
  ne := step1_ne_step0
  start i x e h := by
    fin_cases i
    · obtain ⟨-, -, h32, hones⟩ := Step0.start Poseidon.permute h
      exact ⟨hones, h32⟩
    · obtain ⟨-, -, h32, hones⟩ := Step1.start Poseidon.permute h
      exact ⟨hones, h32⟩
  reader i x e h := by
    fin_cases i
    · exact step0_reader h
    · exact step1_reader h
  reduce i m := by
    fin_cases i
    · exact Step0.Reduce.reduce_bytecode_claims Poseidon.permute m
    · exact Step1.Reduce.reduce_bytecode_claims Poseidon.permute m
  main i x e h := by
    fin_cases i
    · exact Step0.step_spec Poseidon.permute (step0_recursion_returns h)
        (step0_reduction_returns h) h
    · exact Step1.step_spec Poseidon.permute (step1_recursion_returns h)
        (step1_reduction_returns h) h

/-- The node compiled for the sample Step programs, the lift, and the two programs. -/
noncomputable abbrev programs : Programs BClaim := programsOf Node.compiled samples

theorem spec : programs.Spec := specOf Node.compiled samples

/-!
## Terminal witness
-/

abbrev Node.Witness (N : ℕ) (b : TInput) (e : Execution) : Prop :=
  Node.WitnessOf Node.compiled samples N b e

/-- Bound the joint event of Node acceptance and absence of a matching
terminal witness. The witness leaves recursive coverage conditional. -/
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
          ∧ ¬ ∃ e, Node.Witness N o.1.1 e ∧
            TraceFrom nodeTable profile 17 nodeParams o.1.1 o.2.1 e)
      ≤ ((Q + nodeQV N 17 8 nodeCW : ℕ) : ℚ)
        * (kfsDelta (1 / 2 ^ nodeBits) (Q + nodeQV N 17 8 nodeCW)
          + nodeT N 17 8 nodeCW / 256 ^ 30) :=
  terminal_chain_of Node.compiled samples profile hN hcfg hnv A hroot Q hQ

end Guest
