module

public import ZkGuest.Selection
public import ZkGuest.Delta

@[expose] public section

/-!
# Error of actual tree extraction for the sample

The original δ includes obstructions on unselected alternative runs.
Only failures of existence of a tree are charged here. The fixed and
ideal probability spaces are kept separate.
-/

namespace ZkGuest.Fixture

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Whir
open ZkLeanVM.Chain ZkLeanVM.Fs ZkGuest.Recursion

variable {α : Type} {q N Q : ℕ} {cfg : WhirConfig}

theorem log_error : Reader.liftLayer.checkError keys liftCalls < 1 / 2 ^ 81 := by
  rw [Layer.checkError, lift_size, show Reader.liftLayer.ε = 1 / 2 ^ 100 from rfl,
    show keys.length = 6 from rfl, Reduction.error, card_EF]
  decide +kernel

/-- A single permutation experiment allows both directions, adaptive
queries and arbitrary selection from the resulting log. -/
theorem ideal (game : Comp α) (budget : game.QueryCostAtMost permutationCallCost liftCalls) :
    Pr ((game.interp lazyPermutation).run [])
      (fun a => ¬ Reader.liftLayer.Checks keys a.2) < 1 / 2 ^ 81 :=
  lt_of_le_of_lt (Reader.liftLayer.pr_checks keys game (by decide +kernel) budget) log_error

/-- The evidence must cover some eligible node on *every* input that
has one, including inputs that have perfectly good execution trees. -/
structure Ledger (N q : ℕ) where
  log : Node.Outcome → Edges
  fixed : ∀ o, Fixed (log o)
  distinct : ∀ o, (log o).Nodup
  budget : ∀ o, (log o).length ≤ q
  covers : ∀ o, (∃ e, Node.Witness N (Node.input o) e ∧ ¬ MissingLift e) →
    ∃ e, Node.Witness N (Node.input o) e ∧ Examined e (log o)

/-- The size is the cost to display the checks. Selection, including
any postselection of an execution, remains charged to the drift. -/
theorem ledger_exists (N : ℕ) (lo : liftCalls ≤ q) : Nonempty (Ledger N q) := by
  have one (o : Node.Outcome) : ∃ E : Edges, Fixed E ∧ E.Nodup ∧ E.length ≤ q ∧
      ((∃ e, Node.Witness N (Node.input o) e ∧ ¬ MissingLift e) →
        ∃ e, Node.Witness N (Node.input o) e ∧ Examined e E) := by
    by_cases possible : ∃ e, Node.Witness N (Node.input o) e ∧ ¬ MissingLift e
    · obtain ⟨e, he, h⟩ := possible
      obtain ⟨E, fixed, size, cover⟩ := examine he h
      exact ⟨E.dedup, fun p hp => fixed p (List.mem_dedup.mp hp), List.nodup_dedup _,
        (List.dedup_sublist _).length_le.trans (size.trans lo),
        fun _ => ⟨e, he, cover _ (fun _ m => List.mem_dedup.mpr m)⟩⟩
    · exact ⟨[], by simp [Fixed], by simp, Nat.zero_le _, fun h => (possible h).elim⟩
  choose log h using one
  exact ⟨⟨log, fun o => (h o).1, fun o => (h o).2.1, fun o => (h o).2.2.1,
    fun o => (h o).2.2.2⟩⟩

variable (profile : Profile) (A : Node.Prover cfg N Q) (t : Ledger N q)

/-- The part of tree extraction error left after the terminal theorem.
It is deliberately distinct from `Node.delta`. -/
noncomputable def extractionError : ℚ :=
  Pr (Node.experiment profile A) (fun o => Node.accepted N o ∧
    (∃ e, Node.Witness N (Node.input o) e) ∧ ¬ ExecutionTree N (Node.input o))

theorem extraction_le_delta : extractionError profile A ≤ Node.delta profile A := by
  refine Terminal.pr_mono _ ?_
  rintro o ⟨ha, witness, bad⟩
  exact ⟨ha, witness, fun _ he => (tree_or_obstruction he).resolve_left bad⟩

noncomputable def residual : ℚ :=
  Reader.liftLayer.drift keys (Node.experiment profile A) t.log q +
    Pr (Node.experiment profile A) (Node.unresolved N)

theorem residual_eq_drift (cap : Reader.capacityFor Reader.liftProfile Lift.program =
    some Node.liftCap) : residual profile A t =
      Reader.liftLayer.drift keys (Node.experiment profile A) t.log q := by
  rw [residual, Node.pr_unresolved profile A cap, add_zero]

theorem extraction_le (hi : q < stateCount) :
    extractionError profile A ≤ Reader.liftLayer.checkError keys q + residual profile A t := by
  unfold extractionError residual
  rw [← add_assoc]
  refine (Protocol.pr_cover _ ?_).trans
    (add_le_add (Reader.liftLayer.pr_checks_concrete keys _ t.log hi t.budget) le_rfl)
  rintro o ⟨ha, witness, bad⟩
  refine Classical.or_iff_not_imp_left.mpr fun h => ⟨ha, witness, fun e he => ?_⟩
  by_contra covered
  obtain ⟨_, he', check⟩ := t.covers o ⟨e, he, covered⟩
  exact bad (check.tree (not_not.mp h) he')

theorem tree_error (hN : 23 ≤ N) (hcfg : nodeTable profile.logInvRate N = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = N) :
    Pr (Node.experiment profile A) (fun o => Node.accepted N o ∧ ¬ ExecutionTree N (Node.input o)) ≤
      nodeError N 17 8 Q + extractionError profile A := by
  unfold extractionError
  refine (Protocol.pr_cover _ ?_).trans
    (add_le_add (Node.terminal_error profile hN hcfg hnv A) le_rfl)
  rintro o ⟨ha, bad⟩
  by_cases he : ∃ e, Node.Witness N (Node.input o) e
  · exact .inr ⟨ha, he, bad⟩
  · exact .inl ⟨ha, he⟩

open Node in
/-- Only the terminal budget is a cost bound on this prover. The
additional hypothesis is on the fixed-log bias and missing lifts. -/
theorem tree_40 (B : Prover vectorConfig 23 (2 ^ 40)) (u : Ledger 23 liftCalls)
    (small : residual vectorProfile B u ≤ 1 / 2 ^ 63) :
    extractionError vectorProfile B < 1 / 2 ^ 81 + 1 / 2 ^ 63 ∧
      Pr (experiment vectorProfile B) (fun o => accepted 23 o ∧ ¬ ExecutionTree 23 (input o)) <
        1 / 2 ^ 61 := by
  have h := Classical.choose_spec node_config
  have ex := lt_of_le_of_lt (extraction_le vectorProfile B u (by decide +kernel))
    (add_lt_add_of_lt_of_le log_error small)
  refine ⟨ex, ?_⟩
  exact lt_of_le_of_lt (tree_error vectorProfile B le_rfl h.1 h.2)
    (lt_trans (add_lt_add_right ex _) (by decide +kernel))

/-- This is precisely the excess paid by the old δ, even on successful
extractions. No disjointness or independence hypothesis is needed. -/
def chargedSuccess (N : ℕ) (o : Node.Outcome) : Prop :=
  Node.accepted N o ∧ Obstructed N (Node.input o) ∧ ExecutionTree N (Node.input o)

theorem delta_split :
    Node.delta profile A = extractionError profile A +
      Pr (Node.experiment profile A) (chargedSuccess N) := by
  classical
  unfold Node.delta extractionError chargedSuccess
  rw [pr_eq_ex, pr_eq_ex, pr_eq_ex, ← ex_add]
  apply congrArg (Ex (Node.experiment profile A))
  funext o
  by_cases ht : ExecutionTree N (Node.input o)
  · simp [ht]
  have eq : Obstructed N (Node.input o) ↔ ∃ e, Node.Witness N (Node.input o) e :=
    ⟨And.left, fun hw => ⟨hw, fun _ he => (tree_or_obstruction he).resolve_left ht⟩⟩
  simp [ht, eq]

theorem unresolved_le :
    Pr (Node.experiment profile A) (Node.unresolved N) ≤ extractionError profile A := by
  refine Terminal.pr_mono _ ?_
  rintro o ⟨ha, w, missing⟩
  refine ⟨ha, w, ?_⟩
  rintro ⟨e, he, branches⟩
  obtain ⟨j, _, invalid, _⟩ := missing e he
  obtain ⟨_, _, l, v, _⟩ := branches j
  exact invalid ⟨l, v⟩

/-- Charging a successful tree cannot be explained by a missing lift.
The original recording's one-step bias must pay for it. -/
theorem success_bias (u : Node.Recording N q) (lo : liftCalls ≤ q) (hi : q < stateCount) :
    Pr (Node.experiment profile A) (chargedSuccess N) ≤
      Node.auditError q + Node.bias profile A u := by
  have h := Node.delta_le profile A u lo hi
  rw [delta_split, Node.remainder] at h
  linarith only [h, unresolved_le profile A]

end ZkGuest.Fixture
