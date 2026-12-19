module

public import ZkLeanVM.Chain.TableData
public import ZkLeanVM.Chain.Size

@[expose] public section

/-!
# Node evidence for the checked parameter table

`terminal_chain` asks the parameters of the opening's configurations (`MParams`), four
conditions on their first lists, and a bound of an opening's count. For the table of
`Chain/TableData.lean` they are checked by the kernel (`nodeEntries_ok`, `node_termOk`,
`nodeEntries_cost`), at `ε = 1 / 2 ^ nodeBits`; so `terminal_chain_node`, of that table, asks
none of them.
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Verifier ZkLeanVM.Whir ZkLeanVM.Terminal ZkLeanVM.Fs
open ZkStatement.Rpm

def nodeEntry (logInvRate numVariables : ℕ) :=
  nodeEntries.find? fun e => e.1.logInvRate == logInvRate && e.1.numVariables == numVariables

def nodeTable (logInvRate numVariables : ℕ) : Option WhirConfig :=
  (nodeEntry logInvRate numVariables).map (·.1)

/-- The decoder must use the agreement of the very row selected by the verifier. -/
def nodeCert (cfg : WhirConfig) : List RoundCert :=
  ((nodeEntry cfg.logInvRate cfg.numVariables).map (·.2)).getD []

/-- A bound of the bytes counted for an opening of the table. -/
def nodeCW : ℕ := 36847541540

theorem nodeEntries_ok :
    nodeEntries.all (fun e => cfgOk e.1 e.2 nodeBits nodeList 3 batchingPowBits) = true := by
  decide +kernel

theorem node_termOk : termOk nodeBits nodeList = true := by decide +kernel

theorem nodeEntries_cost :
    nodeEntries.all (fun e => decide (kwhirCost e.1 ≤ nodeCW)) = true := by decide +kernel

theorem nodeTable_mem {a b : ℕ} {cfg : WhirConfig} (h : nodeTable a b = some cfg) :
    ∃ e ∈ nodeEntries, e.1 = cfg := by
  unfold nodeTable at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold nodeEntry at he
  exact ⟨e, List.mem_of_find?_eq_some he, rfl⟩

theorem nodeCert_ok (cfg : WhirConfig) (present : ∃ a b, nodeTable a b = some cfg) :
    cfgOk cfg (nodeCert cfg) nodeBits nodeList 3 batchingPowBits = true := by
  obtain ⟨a, b, h⟩ := present
  unfold nodeTable at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold nodeEntry at he
  have key : e.1.logInvRate = a ∧ e.1.numVariables = b := by
    simpa only [Bool.and_eq_true, beq_iff_eq] using List.find?_some he
  rw [nodeCert, key.1, key.2, show nodeEntry a b = some e from he]
  exact List.all_eq_true.mp nodeEntries_ok e (List.mem_of_find?_eq_some he)

noncomputable def nodeParams (cfg : WhirConfig) (h : ∃ a b, nodeTable a b = some cfg) :
    MParams cfg (1 / 2 ^ nodeBits) 3 batchingPowBits :=
  MParams.ofOk (nodeCert_ok cfg h)

/-- The checked table discharges the numerical hypotheses for node evidence at
`ε = 1 / 2 ^ nodeBits`. This bound concerns the terminal verifier in the random-oracle
model. The failure probability for recursive coverage is separate. -/
theorem terminal_chain_node (profile : Profile) (bytecodeLog : ℕ)
    {N : ℕ} (hN : bytecodeLog + 6 ≤ N)
    (C : Programs BClaim) (cap : List F)
    (hS : C.Spec)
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
    {cfg : WhirConfig} (hcfg : nodeTable profile.logInvRate N = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = N)
    (A : List F → HComp {b : TInput // b.Small})
    (hroot : ∀ root E₀ b E₁, HRuns (A root) E₀ b E₁ → b.1.fixed.root = root)
    (Q : ℕ) (hQ : (treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0)
        (fixedTable C.pair C.lift C.node N) (lh cfg 0)) (lh cfg 0) 0
      >>= fun D => A (encode240 D)).QueryCostAtMost hashCost Q) :
    Pr (hrun (kexperiment (treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0)
          (fixedTable C.pair C.lift C.node N) (lh cfg 0)) (lh cfg 0) 0
          >>= fun D => A (encode240 D))
          (tVerify nodeTable profile bytecodeLog)))
        (fun o => o.2.2 = true ∧ (∃ spark lift, NodeInput N bytecodeLog cap o.1.1 spark lift)
          ∧ ¬ ∃ e, NodeWitness C N bytecodeLog cap o.1.1 e ∧
            TraceFrom nodeTable profile bytecodeLog nodeParams o.1.1 o.2.1 e)
      ≤ ((Q + nodeQV N bytecodeLog cap.length nodeCW : ℕ) : ℚ)
        * (kfsDelta (1 / 2 ^ nodeBits) (Q + nodeQV N bytecodeLog cap.length nodeCW)
          + nodeT N bytecodeLog cap.length nodeCW / 256 ^ 30) := by
  obtain ⟨h1, h2, h3, h4⟩ := termOk_spec node_termOk
  exact terminal_chain (ε := 1 / 2 ^ nodeBits) (by positivity)
    (by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by decide))
    nodeTable profile bytecodeLog nodeParams
    (fun cfg h => MParams.ofOk_list _) (fun cfg h => MParams.ofOk_agr _)
    (fun cfg h => cfgOk_height (nodeCert_ok cfg h)) h1 h2 h3 h4 nodeCW
    (fun a b cfg h => by
      obtain ⟨e, he, rfl⟩ := nodeTable_mem h
      exact of_decide_eq_true (List.all_eq_true.mp nodeEntries_cost e he))
    hN C cap hS hwf hcode hT hp hl hn hreg hcfg hnv A hroot Q hQ

end ZkLeanVM.Chain
