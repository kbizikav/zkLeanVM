module

public import ZkLeanVM.Chain.TableData
public import ZkLeanVM.Chain.Size

@[expose] public section

/-!
# The chains from the terminal verifier's acceptance, on the node's parameter table

`terminal_chain` asks the parameters of the opening's configurations (`MParams`), four
conditions on their first lists, and a bound of an opening's count. For the table of
`Chain/TableData.lean` they are checked by the kernel (`nodeEntries_ok`, `node_termOk`,
`nodeEntries_cost`), at `ε = 1 / 2 ^ nodeBits`; so `terminal_chain_node`, of that table, asks
none of them.
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Verifier ZkLeanVM.Whir ZkLeanVM.Terminal ZkLeanVM.Fs
open ZkStatement.Rpm

/-- **The node's table**, as the verifier looks a configuration up. -/
def nodeTable (logInvRate numVariables : ℕ) : Option WhirConfig :=
  (nodeEntries.find? fun e =>
    e.1.logInvRate == logInvRate && e.1.numVariables == numVariables).map (·.1)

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
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e, List.mem_of_find?_eq_some he, rfl⟩

/-- **The terminal verifier's acceptance gives the chains, on the node's table.** As
`terminal_chain`, with the parameters, the conditions on the first lists and the cost of an
opening checked on the table: `ε = 1 / 2 ^ nodeBits`. What is left assumed is of the programs
(`Programs.Spec`, `Programs.Ideal`, their tables' sizes, the node's region) and of the hash (a
random oracle). -/
theorem terminal_chain_node (profile : Profile) (bytecodeLog : ℕ)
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
          ∧ ¬ ∀ i, Derivable (C.rule i) (C.maxChildren i) o.1.1.publicInput)
      ≤ ((Q + nodeQV N bytecodeLog cap.length nodeCW : ℕ) : ℚ)
        * (kfsDelta (1 / 2 ^ nodeBits) (Q + nodeQV N bytecodeLog cap.length nodeCW)
          + nodeT N bytecodeLog cap.length nodeCW / 256 ^ 30) := by
  have hok : ∀ cfg, (∃ a b, nodeTable a b = some cfg) →
      ∃ cs, cfgOk cfg cs nodeBits nodeList 3 batchingPowBits = true := by
    rintro cfg ⟨a, b, h⟩
    obtain ⟨e, he, rfl⟩ := nodeTable_mem h
    exact ⟨e.2, List.all_eq_true.mp nodeEntries_ok e he⟩
  obtain ⟨h1, h2, h3, h4⟩ := termOk_spec node_termOk
  exact terminal_chain (ε := 1 / 2 ^ nodeBits) (by positivity)
    (by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by decide))
    nodeTable profile bytecodeLog (fun cfg h => MParams.ofOk (Classical.choose_spec (hok cfg h)))
    (fun cfg h => MParams.ofOk_list _) (fun cfg h => MParams.ofOk_agr _)
    (fun cfg h => cfgOk_height (Classical.choose_spec (hok cfg h))) h1 h2 h3 h4 nodeCW
    (fun a b cfg h => by
      obtain ⟨e, he, rfl⟩ := nodeTable_mem h
      exact of_decide_eq_true (List.all_eq_true.mp nodeEntries_cost e he))
    hN C cap hS hI hE hwf hcode hT hp hl hn hreg hcfg hnv A hroot Q hQ

end ZkLeanVM.Chain
