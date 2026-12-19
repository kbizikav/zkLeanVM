module

public import ZkLeanVM.Terminal.Final
public import ZkLeanVM.Chain.Tree
public import ZkLeanVM.Chain.Input

@[expose] public section

/-!
# The terminal node and its two claims

The terminal verifier is run on an input built from two claims and what the node states
(`rec_aggregation/src/binary_recursion.rs`: `verify_terminal_binary_node_fixed_programs_inner`;
`verifier/src/leanvm/LeanVmGroupedTerminalVerifier.sol`). The fixed polynomial holds three
tables: the two step programs as one, then the lift, then the node, the last two of the same
size and the first of twice it, after zeros. The two claims, of the first and of the second,
are the statements on the fixed commitment (`nodeStatements`), and they are in the public region
with what the node states (`nodeRegion`).

Here: the statements, holding of the fixed polynomial, are evaluations of its two tables
(`nodeStatements_hold`); and the terminal verifier's soundness for a fixed polynomial
(`Terminal.terminal_sound_fixed`) with the chain's (`chain_sound`): an accepted input so built
gives a valid execution with true claims. A bound on failure to cover that execution by
an ideal family gives the bound for the two derivations (`pr_not_derived`).
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Verifier ZkLeanVM.Whir ZkLeanVM.Terminal
open ZkStatement.Rpm (Pr)

/-! ## A table at a point that starts with bits -/

/-- The index bits name, the first the highest. -/
def bitsIndex : List EF → ℕ
  | [] => 0
  | b :: l => (if b = 1 then 2 ^ l.length else 0) + bitsIndex l

theorem bitsIndex_lt : ∀ pre : List EF, bitsIndex pre < 2 ^ pre.length
  | [] => by simp [bitsIndex]
  | b :: l => by
    have := bitsIndex_lt l
    simp only [bitsIndex, List.length_cons, pow_succ]
    split_ifs <;> omega

theorem bitsIndex_replicate_zero (l : List EF) : ∀ k, bitsIndex (List.replicate k 0 ++ l)
    = bitsIndex l
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, bitsIndex, ite_eq_right zero_ne_one, zero_add,
      bitsIndex_replicate_zero l k]

/-- **A table's value at a point that starts with bits**: the value, at the rest of the point,
of the block the bits name. -/
theorem evalML_bits (pt : List EF) : ∀ pre : List EF, (∀ b ∈ pre, b = 0 ∨ b = 1) →
    ∀ T : List EF, T.length = 2 ^ (pre.length + pt.length) →
    evalMultilinearByEvals T (pre ++ pt)
      = evalMultilinearByEvals (blockAt T pt.length (bitsIndex pre)) pt
  | [], _, T, hT => by
    rw [List.nil_append, bitsIndex, blockAt_zero (by simpa using hT)]
  | b :: pre, hb, T, hT => by
    have hn : (pre ++ pt).length = pre.length + pt.length := List.length_append
    have hT2 : T.length = 2 ^ (pre.length + pt.length) + 2 ^ (pre.length + pt.length) := by
      rw [hT, List.length_cons, Nat.add_right_comm, pow_succ]
      omega
    have hlo : (T.take (2 ^ (pre.length + pt.length))).length = 2 ^ (pre ++ pt).length := by
      rw [List.length_take, hn]
      omega
    have hhi : (T.drop (2 ^ (pre.length + pt.length))).length = 2 ^ (pre ++ pt).length := by
      rw [List.length_drop, hn]
      omega
    have key : ∀ r < 2 ^ pt.length,
        bitsIndex pre * 2 ^ pt.length + r < 2 ^ (pre.length + pt.length) := fun r hr =>
      calc bitsIndex pre * 2 ^ pt.length + r < (bitsIndex pre + 1) * 2 ^ pt.length := by
            rw [Nat.add_mul, one_mul]
            omega
        _ ≤ 2 ^ pre.length * 2 ^ pt.length := Nat.mul_le_mul_right _ (bitsIndex_lt pre)
        _ = 2 ^ (pre.length + pt.length) := (pow_add 2 _ _).symm
    have ih := fun T hT => evalML_bits pt pre (fun b h => hb b (List.mem_cons_of_mem _ h)) T hT
    rw [List.cons_append]
    conv_lhs => rw [← List.take_append_drop (2 ^ (pre.length + pt.length)) T]
    rcases hb b List.mem_cons_self with rfl | rfl
    · rw [evalML_append_zero hlo hhi, ih _ (by rw [hlo, hn])]
      congr 1
      have e : bitsIndex ((0 : EF) :: pre) = bitsIndex pre := by
        rw [bitsIndex, ite_eq_right zero_ne_one, zero_add]
      rw [e]
      unfold blockAt
      refine List.map_congr_left fun r hr => ?_
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (key r (List.mem_range.mp hr))]
    · rw [evalML_append_one hlo hhi, ih _ (by rw [hhi, hn])]
      congr 1
      have e : bitsIndex ((1 : EF) :: pre) = 2 ^ pre.length + bitsIndex pre := by
        rw [bitsIndex, ite_eq_left rfl]
      rw [e]
      unfold blockAt
      refine List.map_congr_left fun r _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2
      rw [Nat.add_mul, ← pow_add]
      omega

/-! ## The node's input -/

/-- **The statements are evaluations of the two tables**: of the first block of twice the
lift's size, and of the third block of the lift's size. -/
theorem nodeStatements_hold {N : ℕ} {Q₀ : List EF} (hQ : Q₀.length = 2 ^ N) {spark lift : BClaim}
    (hs : spark.1.length + 1 ≤ N) (hl : lift.1.length + 2 ≤ N)
    (h : ∀ st ∈ nodeStatements N spark lift, st.Holds Q₀) :
    evalMultilinearByEvals (blockAt Q₀ spark.1.length 0) spark.1 = spark.2
      ∧ evalMultilinearByEvals (blockAt Q₀ lift.1.length 2) lift.1 = lift.2 := by
  have hbits : ∀ (k : ℕ) (l : List EF), (∀ b ∈ l, b = 0 ∨ b = 1) →
      ∀ b ∈ List.replicate k (0 : EF) ++ l, b = 0 ∨ b = 1 := fun k l hl b hb => by
    rcases List.mem_append.mp hb with hb | hb
    · exact Or.inl (List.eq_of_mem_replicate hb)
    · exact hl b hb
  constructor
  · have h0 := h _ List.mem_cons_self (0, spark.2) List.mem_cons_self
    have hlen : (List.replicate (N - spark.1.length - 1) (0 : EF) ++ 0 :: spark.1).length = N := by
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    simp only [denseStatement, hlen, Bool.false_eq_true, ↓reduceIte] at h0
    rw [blockAt_zero hQ, show List.replicate (N - spark.1.length - 1) (0 : EF) ++ 0 :: spark.1
        = (List.replicate (N - spark.1.length - 1) 0 ++ [0]) ++ spark.1 by simp,
      evalML_bits _ _ (hbits _ _ (by simp)) _ (by
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        rw [hQ]
        congr 1
        omega), bitsIndex_replicate_zero] at h0
    exact h0.symm
  · have h1 := h _ (List.mem_cons_of_mem _ List.mem_cons_self) (0, lift.2) List.mem_cons_self
    have hlen : (List.replicate (N - lift.1.length - 2) (0 : EF) ++ 1 :: 0 :: lift.1).length
        = N := by
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    simp only [denseStatement, hlen, Bool.false_eq_true, ↓reduceIte] at h1
    rw [blockAt_zero hQ, show List.replicate (N - lift.1.length - 2) (0 : EF) ++ 1 :: 0 :: lift.1
        = (List.replicate (N - lift.1.length - 2) 0 ++ [1, 0]) ++ lift.1 by simp,
      evalML_bits _ _ (hbits _ _ (by simp)) _ (by
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        rw [hQ]
        congr 1
        omega), bitsIndex_replicate_zero] at h1
    have e : bitsIndex [(1 : EF), 0] = 2 := by
      simp [bitsIndex]
    rw [e] at h1
    exact h1.symm

/-- **The input is the node's**, for two claims: the statements on the fixed commitment, the
selector of the node's instructions (the last of four tables of its size, after zeros), and
the region. -/
def NodeInput (N bytecodeLog : ℕ) (cap : List F) (b : TInput) (spark lift : BClaim) : Prop :=
  b.fixed.numVariables = N ∧ spark.1.length = bytecodeLog + 5 ∧ lift.1.length = bytecodeLog + 4
    ∧ b.fixed.statements = nodeStatements N spark lift
    ∧ b.fixed.programPrefix = List.replicate (N - bytecodeLog - 6) 0 ++ [1, 1]
    ∧ b.region = nodeRegion lift spark cap b.publicInput

theorem foldl_bits_replicate (l : List EF) : ∀ k : ℕ,
    (List.replicate k (0 : EF) ++ l).foldl (fun acc b => 2 * acc + if b == 1 then 1 else 0) 0
      = l.foldl (fun acc b => 2 * acc + if b == 1 then 1 else 0) 0
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, List.foldl_cons]
    have : (2 * 0 + if (0 : EF) == 1 then 1 else 0) = 0 := by
      rw [ite_eq_right (by simp)]
    rw [this, foldl_bits_replicate l k]

/-- The node's instructions are the fourth table. -/
theorem node_offset {N bytecodeLog fo : ℕ}
    (h : fixedProgramOffset N bytecodeLog (List.replicate (N - bytecodeLog - 6) 0 ++ [1, 1])
      = some fo) : fo >>> (bytecodeLog + 4) = 3 := by
  unfold fixedProgramOffset at h
  split at h
  · rw [foldl_bits_replicate] at h
    have e : ([(1 : EF), 1]).foldl (fun acc b => 2 * acc + if b == 1 then 1 else 0) 0 = 3 := by
      simp
    rw [e] at h
    rw [← Option.some.inj h, Nat.shiftRight_eq_div_pow,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · cases h

/-! ## From the acceptance to the chains -/

/-- The two table claims hold for the same execution. This information survives even
when no ideal family contains the execution. -/
structure NodeEvidence {Claim : Type} (C : Programs Claim) (e : Execution) (st : List F) : Prop where
  valid : e.Valid Poseidon.permute C.node st
  lift : C.TrueOf C.lift (C.nodeLift e)
  pair : C.TrueOf C.pair (C.nodePair e)
  chained : Chained C e st

/-- Several terminal inputs may share a public statement. Keep both
claims and every cell of the public region tied to this particular input. -/
structure NodeWitness (C : Programs BClaim) (N bytecodeLog : ℕ) (cap : List F)
    (b : TInput) (e : Execution) : Prop extends NodeEvidence C e b.publicInput where
  input : NodeInput N bytecodeLog cap b (C.nodePair e) (C.nodeLift e)
  region : ∀ i, (hi : i < b.region.values.length) →
    e.memory.cell (b.region.start + i) = b.region.values[i]

/-- Deriving both trees requires a family containing the very execution that has the
two true claims. A separate existential for each fact would lose this connection. -/
def Covered {Claim : Type} (C : Programs Claim) (st : List F) : Prop :=
  ∃ e, NodeEvidence C e st ∧ ∃ E rank, C.Ideal E rank ∧ E e

theorem derived_of_covered {Claim : Type} {C : Programs Claim} {st : List F}
    (h : Covered C st) : ∀ i, Derivable (C.rule i) (C.maxChildren i) st := by
  obtain ⟨e, he, E, rank, hI, hm⟩ := h
  exact he.chained E rank hI hm

/-- The terminal error covers missing evidence. The separate recursion error covers
accepted statements with evidence but no witness in an ideal family. No independence
between these events is required. -/
theorem pr_not_derived {α Claim : Type} (C : Programs Claim) (coins : Rpm.Coins α)
    (accepted : α → Prop) (st : α → List F) {ε δ : ℚ}
    (terminal : Pr coins (fun o => accepted o ∧ ¬ ∃ e, NodeEvidence C e (st o)) ≤ ε)
    (recursion : Pr coins (fun o => accepted o ∧ (∃ e, NodeEvidence C e (st o))
      ∧ ¬ Covered C (st o)) ≤ δ) :
    Pr coins (fun o => accepted o ∧ ¬ ∀ i, Derivable (C.rule i) (C.maxChildren i) (st o))
      ≤ ε + δ := by
  classical
  refine le_trans ?_ (add_le_add terminal recursion)
  rw [Fs.pr_eq_ex, Fs.pr_eq_ex, Fs.pr_eq_ex, ← Fs.ex_add]
  refine Fs.ex_mono coins fun o => ?_
  by_cases h : accepted o ∧ ¬ ∀ i, Derivable (C.rule i) (C.maxChildren i) (st o)
  · have hn : ¬ Covered C (st o) := fun hc => h.2 (derived_of_covered hc)
    rw [ite_eq_left h]
    by_cases he : ∃ e, NodeEvidence C e (st o) <;> simp [h.1, hn, he]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

/-- A fixed polynomial binds the node's instructions and both table claims. The bound
counts accepted node inputs whose fixed commitment opens to that polynomial but for which
no valid execution matches the region and has both supplied claims true. -/
theorem terminal_chain_sound {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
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
    {N : ℕ} (hN : bytecodeLog + 6 ≤ N) {Q₀ : List EF} (hQ₀ : Q₀.length = 2 ^ N)
    (C : Programs BClaim) (cap : List F)
    (hsize : ∀ (b : {b : TInput // b.Small}) (E₁ E : HLog),
      (∃ spark lift, NodeInput N bytecodeLog cap b.1 spark lift) →
      (∀ e ∈ E₁, e.2.length = 32) → HRuns (tVerify whirConfig profile bytecodeLog b) E₁ true E →
      logSize E ≤ logSize E₁ + QV ∧ b.1.proof.transcript.size ≤ 8 * T)
    (hS : C.Spec)
    (hwf : C.node.WellFormed) (hcode : C.node.code.size = 2 ^ bytecodeLog)
    (hnode : blockAt Q₀ (bytecodeLog + 4) 3 = C.node.bytecode.map EF.ofBase)
    (hlift : ∀ c : BClaim, c.1.length = bytecodeLog + 4 →
      evalMultilinearByEvals (blockAt Q₀ (bytecodeLog + 4) 2) c.1 = c.2 → C.TrueOf C.lift c)
    (hpair : ∀ c : BClaim, c.1.length = bytecodeLog + 5 →
      evalMultilinearByEvals (blockAt Q₀ (bytecodeLog + 5) 0) c.1 = c.2 → C.TrueOf C.pair c)
    (hreg : ∀ (e : Execution) (st : List F) (lift spark : BClaim),
      Execution.Valid Poseidon.permute C.node st e →
      lift.1.length = bytecodeLog + 4 → spark.1.length = bytecodeLog + 5 →
      (∀ i, (hi : i < (nodeRegion lift spark cap st).values.length) →
        e.memory.cell ((nodeRegion lift spark cap st).start + i)
          = (nodeRegion lift spark cap st).values[i]) →
      C.nodeLift e = lift ∧ C.nodePair e = spark)
    (A : HComp {b : TInput // b.Small}) (Q : ℕ) (hQ : A.QueryCostAtMost hashCost Q) :
    Pr (hrun (kexperiment A (tVerify whirConfig profile bytecodeLog)))
        (fun o => o.2.2 = true ∧ FixedIn whirConfig profile o.1.1 o.2.1 Q₀
          ∧ (∃ spark lift, NodeInput N bytecodeLog cap o.1.1 spark lift)
          ∧ ¬ ∃ e, NodeWitness C N bytecodeLog cap o.1.1 e ∧
            TraceFrom whirConfig profile bytecodeLog p o.1.1 o.2.1 e)
      ≤ ((Q + QV : ℕ) : ℚ) * (kfsDelta ε (Q + QV) + T / 256 ^ 30) := by
  refine le_trans (pr_mono _ fun o ho => ?_)
    (terminal_extract_fixed hε0 hε1 whirConfig profile bytecodeLog p hL hagr hlh hε₁ hε₂ hε₃ hε₄
      QV T (fun b => ∃ spark lift, NodeInput N bytecodeLog cap b spark lift) hsize Q₀ A Q hQ)
  obtain ⟨hok, hfix, ⟨spark, lift, hNv, hsl, hll, hst, hpre, hregion⟩, hno⟩ := ho
  refine ⟨hok, ⟨spark, lift, hNv, hsl, hll, hst, hpre, hregion⟩, ?_, hfix,
    fun hg => hno ?_⟩
  · rw [hst]
    simp [nodeStatements, denseStatement, rhsVals]
  obtain ⟨fo, hfo, e, source, hstm, hprog⟩ := hg
  rw [hNv, hpre] at hfo
  obtain ⟨hval, hcells⟩ := hprog C.node hwf hcode (by rw [node_offset hfo]; exact hnode)
  obtain ⟨hnl, hnp⟩ := hreg e _ lift spark hval hll hsl (hregion ▸ hcells)
  rw [hst] at hstm
  obtain ⟨hsv, hlv⟩ := nodeStatements_hold hQ₀ (by omega) (by omega) hstm
  have hl : C.TrueOf C.lift (C.nodeLift e) := hnl ▸ hlift lift hll (by rw [← hll]; exact hlv)
  have hp : C.TrueOf C.pair (C.nodePair e) := hnp ▸ hpair spark hsl (by rw [← hsl]; exact hsv)
  refine ⟨e, ⟨⟨hval, hl, hp, fun _ _ hI hE => chain_sound C hS hI hE hval hl hp⟩, ?_, hcells⟩,
    source⟩
  rw [hnl, hnp]
  exact ⟨hNv, hsl, hll, hst, hpre, hregion⟩

end ZkLeanVM.Chain
