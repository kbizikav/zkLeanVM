module

public import ZkLeanVM.Chain.Commit

@[expose] public section

/-!
# The fixed polynomial is the programs' tables

`terminal_chain_sound` is of a given fixed polynomial, with hypotheses on three of its blocks.
Here the polynomial is the three programs' tables one after another (`fixedTable`: the two
step programs as one, the lift, the node, then zeros: `terminal_c1_fixed_programs`), and a
claim of a program is true when its value is the table's multilinear extension at its point
(`trueOf`). The hypotheses on the blocks hold (`blockAt_fixedTable_pair`, `_lift`, `_node`),
and the leaves of its code are of the base field (`baseLeaf`, `baseLeaf_map`), so the theorem
is of the tree computed over them (`terminal_chain_tables`). And a true claim of two programs as one (`pairProgram`:
`pair_bytecode`) is, at a half, a true claim of that one (`half_true`), which is what
`Programs.Spec.half` asks.
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Verifier ZkLeanVM.Whir ZkLeanVM.Terminal ZkLeanVM.Fs
open ZkStatement.Rpm

/-- A program's table, in the extension. -/
def progTable (P : Program) : List EF := P.bytecode.map EF.ofBase

theorem length_progTable (P : Program) : (progTable P).length = P.bytecode.length := by
  simp [progTable]

/-- **A claim of a program is true**: its point is of the table's size, and its value is the
table's multilinear extension there. -/
def trueOf (P : Program) (c : BClaim) : Prop :=
  P.bytecode.length = 2 ^ c.1.length ∧ evalMultilinearByEvals (progTable P) c.1 = c.2

/-- A claim of a step program as one of the two as one: at 0 or 1, then its point. -/
def halfClaim (i : Fin 2) (c : BClaim) : BClaim := ((if i = 0 then 0 else 1) :: c.1, c.2)

/-- Two programs as one, the first in the lower half (`pair_bytecode`). -/
def pairProgram (a b : Program) : Program := ⟨a.code ++ b.code⟩

theorem bytecode_pairProgram (a b : Program) :
    (pairProgram a b).bytecode = a.bytecode ++ b.bytecode := by
  simp [pairProgram, Program.bytecode]

/-- **A true claim of two programs of one size as one is, at a half, a true claim of that
one.** -/
theorem half_true {a b : Program} (hab : a.bytecode.length = b.bytecode.length) (i : Fin 2)
    {c : BClaim} (h : trueOf (pairProgram a b) (halfClaim i c)) :
    trueOf (if i = 0 then a else b) c := by
  obtain ⟨hlen, hval⟩ := h
  rw [bytecode_pairProgram, List.length_append] at hlen
  have hl : (halfClaim i c).1.length = c.1.length + 1 := by simp [halfClaim]
  rw [hl, pow_succ] at hlen
  have ha : (progTable a).length = 2 ^ c.1.length := by rw [length_progTable]; omega
  have hb : (progTable b).length = 2 ^ c.1.length := by rw [length_progTable]; omega
  have ht : progTable (pairProgram a b) = progTable a ++ progTable b := by
    simp [progTable, bytecode_pairProgram]
  rw [ht] at hval
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    refine ⟨by rw [← length_progTable]; exact ha, ?_⟩
    have : (halfClaim i c).1 = 0 :: c.1 := by simp [halfClaim, hi]
    rw [this, evalML_append_zero ha hb] at hval
    exact hval
  · rw [ite_eq_right hi]
    refine ⟨by rw [← length_progTable]; exact hb, ?_⟩
    have : (halfClaim i c).1 = 1 :: c.1 := by simp [halfClaim, hi]
    rw [this, evalML_append_one ha hb] at hval
    exact hval

/-- **The fixed polynomial**: the tables of the two step programs as one, of the lift and of
the node, then zeros to `2^N`. -/
def fixedTable (pair lift node : Program) (N : ℕ) : List EF :=
  progTable pair ++ (progTable lift ++ (progTable node ++
    List.replicate (2 ^ N - (pair.bytecode.length + lift.bytecode.length + node.bytecode.length))
      0))

section Blocks

variable {pair lift node : Program} {N lb : ℕ}

theorem length_fixedTable (hp : pair.bytecode.length = 2 ^ (lb + 5))
    (hl : lift.bytecode.length = 2 ^ (lb + 4)) (hn : node.bytecode.length = 2 ^ (lb + 4))
    (hN : lb + 6 ≤ N) : (fixedTable pair lift node N).length = 2 ^ N := by
  have h1 : 2 ^ (lb + 5) = 2 * 2 ^ (lb + 4) := by rw [pow_succ]; omega
  have h2 : 2 ^ (lb + 6) = 4 * 2 ^ (lb + 4) := by rw [pow_succ, pow_succ]; omega
  have h3 : 2 ^ (lb + 6) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  simp only [fixedTable, List.length_append, length_progTable, List.length_replicate, hp, hl, hn]
  omega

theorem blockAt_fixedTable_pair (hp : pair.bytecode.length = 2 ^ (lb + 5))
    (hl : lift.bytecode.length = 2 ^ (lb + 4)) (hn : node.bytecode.length = 2 ^ (lb + 4))
    (hN : lb + 6 ≤ N) : blockAt (fixedTable pair lift node N) (lb + 5) 0 = progTable pair := by
  have hlen := length_fixedTable hp hl hn hN
  have h3 : 2 ^ (lb + 5) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← take_drop_eq_blockAt (by rw [hlen]; omega), Nat.zero_mul, List.drop_zero]
  exact List.take_left' (by rw [length_progTable, hp])

theorem blockAt_fixedTable_lift (hp : pair.bytecode.length = 2 ^ (lb + 5))
    (hl : lift.bytecode.length = 2 ^ (lb + 4)) (hn : node.bytecode.length = 2 ^ (lb + 4))
    (hN : lb + 6 ≤ N) : blockAt (fixedTable pair lift node N) (lb + 4) 2 = progTable lift := by
  have hlen := length_fixedTable hp hl hn hN
  have h2 : 2 ^ (lb + 6) = 4 * 2 ^ (lb + 4) := by rw [pow_succ, pow_succ]; omega
  have h3 : 2 ^ (lb + 6) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  rw [← take_drop_eq_blockAt (by rw [hlen]; omega)]
  have hd : (fixedTable pair lift node N).drop (2 * 2 ^ (lb + 4)) = _ :=
    List.drop_left' (by rw [length_progTable, hp, pow_succ]; omega)
  rw [hd]
  exact List.take_left' (by rw [length_progTable, hl])

theorem blockAt_fixedTable_node (hp : pair.bytecode.length = 2 ^ (lb + 5))
    (hl : lift.bytecode.length = 2 ^ (lb + 4)) (hn : node.bytecode.length = 2 ^ (lb + 4))
    (hN : lb + 6 ≤ N) : blockAt (fixedTable pair lift node N) (lb + 4) 3 = progTable node := by
  have hlen := length_fixedTable hp hl hn hN
  have h2 : 2 ^ (lb + 6) = 4 * 2 ^ (lb + 4) := by rw [pow_succ, pow_succ]; omega
  have h3 : 2 ^ (lb + 6) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  rw [← take_drop_eq_blockAt (by rw [hlen]; omega)]
  have e : fixedTable pair lift node N = (progTable pair ++ progTable lift) ++ (progTable node ++
      List.replicate (2 ^ N - (pair.bytecode.length + lift.bytecode.length
        + node.bytecode.length)) 0) := by
    simp [fixedTable]
  rw [e, List.drop_left' (by
    rw [List.length_append, length_progTable, length_progTable, hp, hl, pow_succ]; omega)]
  exact List.take_left' (by rw [length_progTable, hn])

end Blocks

/-! ## The leaves, in the base field -/

/-- The leaf of a polynomial's code at an index, each cell's base-field coordinate. -/
def baseLeaf (m s : ℕ) (Q : List EF) (lh j : ℕ) : List F :=
  (encLeaf m s Q (domPt lh j)).map (·.c0)

/-- **The leaves of a polynomial of the base field are of the base field.** -/
theorem baseLeaf_map {m s : ℕ} {Q : List EF} (hQ : Q.map frob = Q) (lh j : ℕ) :
    (baseLeaf m s Q lh j).map EF.ofBase = encLeaf m s Q (domPt lh j) := by
  have hl : (encLeaf m s Q (domPt lh j)).map frob = encLeaf m s Q (domPt lh j) := by
    rw [← encLeaf_map, hQ, domPt, frob_ofBase]
  have hfix : ∀ y ∈ encLeaf m s Q (domPt lh j), EF.ofBase y.c0 = y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have e := congrArg (fun t => t[i]?) hl
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.some.injEq] at e
    exact (isBase_of_frob e).symm
  rw [baseLeaf, List.map_map]
  conv_rhs => rw [← List.map_id (encLeaf m s Q (domPt lh j))]
  exact List.map_congr_left fun y hy => hfix y hy

theorem fixedTable_base (pair lift node : Program) (N : ℕ) :
    (fixedTable pair lift node N).map frob = fixedTable pair lift node N := by
  have h : ∀ P : Program, (progTable P).map frob = progTable P := fun P => by
    rw [progTable, List.map_map]
    exact List.map_congr_left fun a _ => frob_ofBase a
  simp only [fixedTable, List.map_append, h, List.map_replicate, map_zero]

/-- **The terminal verifier's acceptance gives the chains, the fixed commitment computed from
the programs.** As `terminal_chain_committed`, the fixed polynomial being the three programs'
tables and a claim true by its value (`trueOf`): an adversary given the root of the tree
computed over the leaves of that polynomial's code and returning inputs with that root is
accepted on an input that is the node's for some claims, while what it states is not derived by
steps of each of the two step programs' rules, with probability at most
`N (ε + 4N/256^30 + T/256^30)`. -/
theorem terminal_chain_tables {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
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
    (QV T : ℕ)
    {N : ℕ} (hN : bytecodeLog + 6 ≤ N)
    (C : Programs BClaim) (cap : List F) {E : Execution → Prop} {rank : Execution → ℕ}
    (hsize : ∀ (b : {b : TInput // b.Small}) (E₁ E : HLog),
      (∃ spark lift, NodeInput N bytecodeLog cap b.1 spark lift) →
      (∀ e ∈ E₁, e.2.length = 32) → HRuns (tVerify whirConfig profile bytecodeLog b) E₁ true E →
      logSize E ≤ logSize E₁ + QV ∧ b.1.proof.transcript.size ≤ 8 * T)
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
      ≤ ((Q + QV : ℕ) : ℚ) * (kfsDelta ε (Q + QV) + T / 256 ^ 30) := by
  have hlen := length_fixedTable hp hl hn hN
  refine terminal_chain_committed hε0 hε1 whirConfig profile bytecodeLog p hL hagr hlh hε₁ hε₂ hε₃
    hε₄ QV T hN hlen C cap hsize hS hI hE hwf hcode ?_ (fun c hc hv => ?_) (fun c hc hv => ?_)
    hreg hcfg (by rw [hlen, hnv]) _ (fun j _ => baseLeaf_map (fixedTable_base _ _ _ N) _ j) A
    hroot Q hQ
  · exact blockAt_fixedTable_node hp hl hn hN
  · rw [blockAt_fixedTable_lift hp hl hn hN] at hv
    exact hT _ _ ⟨by rw [hl, hc], hv⟩
  · rw [blockAt_fixedTable_pair hp hl hn hN] at hv
    exact hT _ _ ⟨by rw [hp, hc], hv⟩

end ZkLeanVM.Chain
