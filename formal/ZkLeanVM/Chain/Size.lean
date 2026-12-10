module

public import ZkLeanVM.Chain.Tables
public import ZkLeanVM.Terminal.Size

@[expose] public section

/-!
# What the terminal verifier hashes on a node's input

`terminal_chain_tables` asks what an accepting verifier adds to the oracle's log and how long a
proof it reads (`hsize`), on the inputs that are a node's. `Terminal/Size.lean` bounds both by
what the verifier absorbs of its input and by its program's count; a node's input has two
statements of `N` variables and a region of the two claims, the capacity and the public input
(`node_inputCost`). With them, `terminal_chain`: the chains from the terminal verifier's
acceptance, with `QV = nodeQV` and `T = nodeT`, where `CW` bounds the count of an opening of the
parameters' table (`kwhirCost`).
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Verifier ZkLeanVM.Whir ZkLeanVM.Terminal ZkLeanVM.Fs
open ZkStatement.Rpm

theorem length_flatMap_toList (l : List EF) : (l.flatMap EF.toList).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [EF.toList, List.length_cons, List.length_nil]
    omega

theorem length_flatClaim_le (c : BClaim) : (flatClaim c).length ≤ 5 * c.1.length + 12 := by
  simp only [flatClaim, List.length_append, List.length_replicate, length_flatMap_toList,
    List.length_cons, List.length_nil]
  omega

/-- **What the verifier absorbs of a node's input**, in bytes, at most. -/
def nodeInputCost (N bytecodeLog capLength : ℕ) : ℕ :=
  4 * (133 + 10 * bytecodeLog + capLength + 10 * N)

theorem node_inputCost {N bytecodeLog : ℕ} {cap : List F} {b : TInput} {spark lift : BClaim}
    (hN : bytecodeLog + 6 ≤ N) (h : NodeInput N bytecodeLog cap b spark lift)
    (hpub : b.publicInput.length = 8) :
    tinputCost b.region b.fixed ≤ nodeInputCost N bytecodeLog cap.length := by
  obtain ⟨-, hsl, hll, hst, -, hreg⟩ := h
  have h1 := length_flatClaim_le lift
  have h2 := length_flatClaim_le spark
  have hr : b.region.values.length
      = 8 + (flatClaim lift).length + cap.length + (flatClaim spark).length + 8 := by
    rw [hreg]
    simp only [nodeRegion, List.length_append, List.length_map, List.length_cons,
      List.length_nil, hpub]
  have hs : (statementObservation b.fixed.statements).length = 24 + 10 * N := by
    rw [hst]
    simp only [statementObservation, nodeStatements, denseStatement, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, List.length_append, List.length_cons,
      List.length_nil, List.length_replicate, length_flatMap_toList, EF.toList, hsl, hll]
    omega
  unfold tinputCost nodeInputCost
  omega

/-- **Bytes an accepting verifier adds to the log on a node's input**, at most. -/
def nodeQV (N bytecodeLog capLength CW : ℕ) : ℕ :=
  51 + (nodeInputCost N bytecodeLog capLength + tbodyCost 26 CW)

/-- **Chunks of 8 elements of a proof the verifier accepts on a node's input**, at most. -/
def nodeT (N bytecodeLog capLength CW : ℕ) : ℕ :=
  (nodeInputCost N bytecodeLog capLength + tbodyCost 26 CW) / 32 + 1

/-- **What an accepting terminal verifier spends on a node's input**: `hsize` of
`terminal_chain_tables`. -/
theorem node_size (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ) (CW : ℕ)
    (hW : ∀ a b cfg, whirConfig a b = some cfg → kwhirCost cfg ≤ CW)
    {N : ℕ} (hN : bytecodeLog + 6 ≤ N) (cap : List F)
    (b : {b : TInput // b.Small}) (E₁ E : HLog)
    (hin : ∃ spark lift, NodeInput N bytecodeLog cap b.1 spark lift)
    (h0 : ∀ e ∈ E₁, e.2.length = 32)
    (h : HRuns (tVerify whirConfig profile bytecodeLog b) E₁ true E) :
    logSize E ≤ logSize E₁ + nodeQV N bytecodeLog cap.length CW
      ∧ b.1.proof.transcript.size ≤ 8 * nodeT N bytecodeLog cap.length CW := by
  obtain ⟨spark, lift, hin⟩ := hin
  obtain ⟨hE, hT, hpub⟩ := terminal_size whirConfig profile bytecodeLog CW hW b h0 h
  have hc := node_inputCost hN hin hpub
  unfold nodeQV nodeT
  omega

/-- **The terminal verifier's acceptance gives the chains.** As `terminal_chain_tables`, what
an accepting verifier spends being proved (`node_size`): `CW` bounds the bytes counted for an
opening of the parameters' table. -/
theorem terminal_chain {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig) (profile : Profile)
    (bytecodeLog : ℕ)
    (p : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → MParams cfg ε 3 batchingPowBits)
    {L : ℕ} (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L)
    (hagr : ∀ cfg h, 2 ^ nv cfg 1 ≤ (p cfg h).a 0)
    (hlh : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → lh cfg 0 ≤ 24)
    (hε₁ : ((5 * (L ^ 2 * 2 ^ 30) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : ((26 * (L ^ 3 * tNcons) + L ^ 3 * tNcons + L ^ 3 * 1 : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L ^ 3 * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L ^ 3 * (tValues 2 - 1) + (3 + 26) * L ^ 3 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (CW : ℕ) (hW : ∀ a b cfg, whirConfig a b = some cfg → kwhirCost cfg ≤ CW)
    {N : ℕ} (hN : bytecodeLog + 6 ≤ N)
    (C : Programs BClaim) (cap : List F) {E : Execution → Prop} {rank : Execution → ℕ}
    (hS : C.Spec) (hI : C.Ideal E rank)
    (hE : ∀ e st, Execution.Valid Poseidon.permute C.node st e → E e)
    (hwf : C.node.WellFormed) (hcode : C.node.code.size = 2 ^ bytecodeLog)
    (hT : ∀ P c, trueOf P c → C.TrueOf P c)
    (hp : C.pair.bytecode.length = 2 ^ (bytecodeLog + 5))
    (hl : C.lift.bytecode.length = 2 ^ (bytecodeLog + 4))
    (hn : C.node.bytecode.length = 2 ^ (bytecodeLog + 4))
    (hreg : ∀ (e : Execution) (st : List F) (lift spark : BClaim),
      Execution.Valid Poseidon.permute C.node st e →
      lift.1.length = bytecodeLog + 4 → spark.1.length = bytecodeLog + 5 →
      (∀ i, (hi : i < (nodeRegion lift spark cap st).values.length) →
        e.memory.cell ((nodeRegion lift spark cap st).start + i)
          = (nodeRegion lift spark cap st).values[i]) →
      C.nodeLift e = lift ∧ C.nodePair e = spark)
    {cfg : WhirConfig} (hcfg : whirConfig profile.logInvRate N = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = N)
    (A : List F → HComp {b : TInput // b.Small})
    (hroot : ∀ root E₀ b E₁, HRuns (A root) E₀ b E₁ → b.1.fixed.root = root)
    (Q : ℕ) (hQ : (treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0)
        (fixedTable C.pair C.lift C.node N) (lh cfg 0)) (lh cfg 0) 0
      >>= fun D => A (encode240 D)).QueryCostAtMost hashCost Q) :
    Pr (hrun (kexperiment (treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0)
          (fixedTable C.pair C.lift C.node N) (lh cfg 0)) (lh cfg 0) 0
          >>= fun D => A (encode240 D))
          (tVerify whirConfig profile bytecodeLog)))
        (fun o => o.2.2 = true ∧ (∃ spark lift, NodeInput N bytecodeLog cap o.1.1 spark lift)
          ∧ ¬ ∀ i, Derivable (C.rule i) (C.maxChildren i) o.1.1.publicInput)
      ≤ ((Q + nodeQV N bytecodeLog cap.length CW : ℕ) : ℚ)
        * (kfsDelta ε (Q + nodeQV N bytecodeLog cap.length CW)
          + nodeT N bytecodeLog cap.length CW / 256 ^ 30) :=
  terminal_chain_tables hε0 hε1 whirConfig profile bytecodeLog p hL hagr hlh hε₁ hε₂ hε₃ hε₄ _ _
    hN C cap (node_size whirConfig profile bytecodeLog CW hW hN cap) hS hI hE hwf hcode hT hp hl hn
    hreg hcfg hnv A hroot Q hQ

end ZkLeanVM.Chain
