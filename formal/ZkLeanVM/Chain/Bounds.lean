module

public import ZkLeanVM.Chain.Probability
public import ZkLeanVM.Chain.Table

@[expose] public section

/-!
# Quantifying the fixed-hash obstruction

The two budgets below count different queries. The terminal budget
includes the computation of the fixed tree. These are upper bounds for
the error terms in the preceding theorems, not measurements of a prover.
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier ZkLeanVM.Whir ZkLeanVM.Fs ZkLeanVM.Terminal

/-- Each hash costs the tag and one call in addition to its payload.
An internal node hashes two 32-byte encodings, even for arbitrary answers. -/
def treeCost (width : ℕ) : ℕ → ℕ
  | 0 => 4 * width + 2
  | h + 1 => treeCost width h + (treeCost width h + 66)

private theorem treeDigest_cost (data : ℕ → List F) {width : ℕ}
    (len : ∀ i, (data i).length = width) (h off : ℕ) :
    (treeDigest data h off).QueryCostAtMost hashCost (treeCost width h) := by
  induction h generalizing off with
  | zero =>
    rw [treeDigest, treeCost]
    refine hqc_mono ?_ (hqc_queryHash _)
    rw [List.length_cons, length_flatMap_beBytes, len]
  | succ h ih =>
    rw [treeDigest, treeCost]
    refine hqc_bind _ _ (ih _) (fun a => hqc_bind _ _ (ih _) (fun b => ?_))
    refine hqc_mono ?_ (hqc_queryHash _)
    rw [List.length_append, List.length_cons, length_of_decode240 (decode240_encode240 a),
      length_of_decode240 (decode240_encode240 b)]

def setupCost (cfg : WhirConfig) : ℕ := treeCost (2 ^ cfg.factorAt 0) (lh cfg 0)

theorem setupCost_node {cfg : WhirConfig} (hcfg : nodeTable 6 23 = some cfg) :
    setupCost cfg = 3288334270 := by
  have h : (nodeTable 6 23).map setupCost = some 3288334270 := by decide +kernel
  rw [hcfg] at h
  exact Option.some.inj h

/-- A bound on the proposal alone suffices after reserving the setup charge. -/
theorem setup_budget {α : Type} (cfg : WhirConfig) (table : List EF)
    (A : List F → HComp α) {q Q : ℕ} (ha : ∀ r, (A r).QueryCostAtMost hashCost q)
    (hle : setupCost cfg + q ≤ Q) :
    (treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0) table (lh cfg 0)) (lh cfg 0) 0
      >>= fun d => A (encode240 d)).QueryCostAtMost hashCost Q := by
  refine hqc_mono hle (hqc_bind _ _ (treeDigest_cost _ ?_ _ _) (fun _ => ha _))
  intro i
  rw [baseLeaf, List.length_map, length_encLeaf]

noncomputable def nodeError (N bytecodeLog capLength Q : ℕ) : ℚ :=
  let n := Q + nodeQV N bytecodeLog capLength nodeCW
  (n : ℚ) * (kfsDelta (1 / 2 ^ nodeBits) n + nodeT N bytecodeLog capLength nodeCW / 256 ^ 30)

/-- Only the terminal term of the bound. This interval is for the formula,
not for the success probability of any particular prover. -/
theorem nodeError_40 :
    1 / 2 ^ 62 < nodeError 23 17 8 (2 ^ 40) ∧ nodeError 23 17 8 (2 ^ 40) < 1 / 2 ^ 61 := by
  decide +kernel

namespace Protocol

theorem leaf_match_40 : (2 ^ 40 : ℚ) * fsDelta InfoHash.matchError (2 ^ 40) < 1 / 2 ^ 163 := by
  rw [InfoHash.matchError, show Fintype.card Rate = P ^ 8 from card_half]
  decide +kernel

theorem fixed_replay_40 {α β : Type} (D : Protocol) (game : Comp α)
    (finish : α × Edges → Coins β) (C : Programs BClaim)
    (hc : game.QueryCostAtMost permutationCallCost (2 ^ 40)) (st : β → List F) :
    Pr (joint game finish) (fun o => D.Replayed C o.1 (st o.2)) < 1 / 2 ^ 163 := by
  refine lt_of_le_of_lt (D.pr_fixed_replay game finish C (by decide +kernel) hc st) ?_
  push_cast
  exact leaf_match_40

private theorem fsDelta_mono_error {ε ε' : ℚ} (h : ε ≤ ε') (N : ℕ) :
    fsDelta ε N ≤ fsDelta ε' N := by unfold fsDelta; gcongr

theorem logError_le (D : Protocol) {q m : ℕ} (hq : q < stateCount)
    {l s : ℚ} (hl : D.lift.ε ≤ l) (hs : D.step.ε ≤ s) (hk : D.keys.length ≤ m) :
    D.logError q ≤ q * fsDelta l q + q * fsDelta s q + m * (q * fsDelta Reduction.error q) := by
  have hn := fsDelta_nonneg (ε := Reduction.error) (by unfold Reduction.error; positivity) hq
  unfold logError
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (fsDelta_mono_error hl _) (by positivity))
    (mul_le_mul_of_nonneg_left (fsDelta_mono_error hs _) (by positivity)))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (mul_nonneg (by positivity) hn))

/-- Four program tables and six reduction seeds, including both Step domains. -/
def keyBudget : ℕ := 24

theorem error_40 (D : Protocol)
    (hl : D.lift.ε ≤ 1 / 2 ^ 100) (hs : D.step.ε ≤ 1 / 2 ^ 99) (hk : D.keys.length ≤ keyBudget) :
    nodeError 23 17 8 (2 ^ 40) + D.logError (2 ^ 40) +
      ((2 ^ 40 : ℕ) : ℚ) * fsDelta InfoHash.matchError (2 ^ 40) < 1 / 2 ^ 58 := by
  have bound := D.logError_le (q := 2 ^ 40) (by decide +kernel) hl hs hk
  refine lt_of_le_of_lt (add_le_add_left (add_le_add_right bound _) _) ?_
  rw [Reduction.error, card_EF, InfoHash.matchError, show Fintype.card Rate = P ^ 8 from card_half]
  decide +kernel

/-- With these example parameters the missing-replay probability is at
least the acceptance probability minus less than 2⁻⁵⁸. The two layer
errors and the number of keys are explicit hypotheses. -/
theorem missing_40 {α β : Type} (D : Protocol) (game : Comp α)
    (finish : α × Edges → Coins β) (C : Programs BClaim)
    (hc : game.QueryCostAtMost permutationCallCost (2 ^ 40))
    (accepted : β → Prop) (st : β → List F)
    (ht : ∀ a, Pr (finish a) (fun b => accepted b ∧ ¬ ∃ e, NodeEvidence C e (st b)) ≤
      nodeError 23 17 8 (2 ^ 40))
    (hl : D.lift.ε ≤ 1 / 2 ^ 100) (hs : D.step.ε ≤ 1 / 2 ^ 99) (hk : D.keys.length ≤ keyBudget) :
    Pr (joint game finish) (fun o => accepted o.2) - 1 / 2 ^ 58 <
      Pr (joint game finish) (fun o => accepted o.2 ∧ D.Missing C o.1 (st o.2)) := by
  exact lt_of_lt_of_le (sub_lt_sub_left (D.error_40 hl hs hk) _)
    (D.pr_missing_lower game finish C (by decide +kernel) hc accepted st ht)

end Protocol

end ZkLeanVM.Chain
