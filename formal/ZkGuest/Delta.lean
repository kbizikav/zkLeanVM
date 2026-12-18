module

public import ZkGuest.Composition
public import ZkGuest.Fault
public import ZkLeanVM.Chain.SelectionBound

@[expose] public section

/-!
# Bounding the original terminal obstruction probability

All probabilities concerning the fixed guest are on the original
terminal coins. The number q of distinct logged permutation calls is
separate from the terminal hash budget Q.
-/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkGuest.Recursion

variable {cfg : WhirConfig} {N Q q : ℕ} (profile : Profile) (A : Prover cfg N Q)

noncomputable def delta : ℚ :=
  Pr (experiment profile A) (fun o => accepted N o ∧ Obstructed N (input o))

/-- Choose one witness with a finite fault when one is available. The
log may contain other calls and need not be empty on successful runs. -/
structure Recording (N q : ℕ) where
  log : Outcome → Edges
  fixed : ∀ o, Fixed (log o)
  distinct : ∀ o, (log o).Nodup
  budget : ∀ o, (log o).length ≤ q
  covers : ∀ o, accepted N o →
    (∃ e, Witness N (input o) e ∧ Located q e) →
    ∃ e, Witness N (input o) e ∧ Fault e (log o)

/-- Existence is classical. It provides neither an efficient selection
algorithm nor a bound on the bias of that selection. -/
theorem recording_exists (N q : ℕ) : Nonempty (Recording N q) := by
  have choose (o : Outcome) : ∃ E : Edges, Fixed E ∧ E.Nodup ∧ E.length ≤ q ∧
      (accepted N o → (∃ e, Witness N (input o) e ∧ Located q e) →
        ∃ e, Witness N (input o) e ∧ Fault e E) := by
    by_cases h : ∃ e, Witness N (input o) e ∧ Located q e
    · obtain ⟨e, he, E, hf, nd, hl, ev⟩ := h
      exact ⟨E, hf, nd, hl, fun _ _ => ⟨e, he, ev⟩⟩
    · exact ⟨[], by simp [Fixed], by simp, Nat.zero_le _, fun _ he => (h he).elim⟩
  choose log h using choose
  exact ⟨⟨log, fun o => (h o).1, fun o => (h o).2.1, fun o => (h o).2.2.1,
    fun o => (h o).2.2.2⟩⟩

/-- The structural exception requires a true call with neither a lift
execution nor an accepting proof, at every matching terminal witness. -/
def unresolved (N : ℕ) (o : Outcome) : Prop :=
  accepted N o ∧ (∃ e, Witness N (input o) e) ∧
    ∀ e, Witness N (input o) e → MissingLift e

theorem unresolved_impossible (cap : Reader.capacityFor Reader.liftProfile Lift.program =
    some Node.liftCap) (o : Outcome) : ¬ unresolved N o := by
  rintro ⟨_, ⟨e, he⟩, bad⟩
  exact MissingLift.impossible cap he (bad e he)

theorem pr_unresolved (cap : Reader.capacityFor Reader.liftProfile Lift.program =
    some Node.liftCap) : Pr (experiment profile A) (unresolved N) = 0 := by
  rw [Fs.pr_eq_ex]
  simp only [unresolved_impossible cap, ↓reduceIte, Fs.ex_const]

noncomputable def auditError (n : ℕ) : ℚ :=
  Reader.liftLayer.checkError audit.keys n + n * Reduction.predictionCost n

variable (t : Recording N q)

noncomputable def bias : ℚ :=
  Reader.liftLayer.drift audit.keys (experiment profile A) t.log q +
    Trace.excess (experiment profile A) t.log Reduction.loss q

noncomputable def remainder : ℚ :=
  bias profile A t + Pr (experiment profile A) (unresolved N)

theorem remainder_eq_bias (cap : Reader.capacityFor Reader.liftProfile Lift.program =
    some Node.liftCap) : remainder profile A t = bias profile A t := by
  rw [remainder, pr_unresolved profile A cap, add_zero]

theorem pr_checks (hi : q < stateCount) :
    Pr (experiment profile A) (fun o => ¬ Checks (t.log o)) ≤ auditError q + bias profile A t := by
  have h := Protocol.pr_not_and (experiment profile A)
    (fun o => Reader.liftLayer.Checks audit.keys (t.log o)) (fun o => Reduction.Timely (t.log o))
  refine (h.trans (add_le_add
    (Reader.liftLayer.pr_checks_concrete audit.keys _ _ hi t.budget)
    (Trace.pr_not_timely _ _ hi t.budget))).trans ?_
  unfold auditError bias
  exact le_of_eq (by ring)

theorem Recording.display (lo : liftCalls ≤ q) {o : Outcome}
    (bad : accepted N o ∧ Obstructed N (input o)) (h : ¬ unresolved N o) :
    ∃ e, Witness N (input o) e ∧ Fault e (t.log o) := by
  obtain ⟨ha, hex, obs⟩ := bad
  by_contra none
  refine h ⟨ha, hex, fun e he => ?_⟩
  have node : RunsProgram e Node.program := ⟨_, he.valid⟩
  exact ((obs e he).isolate lo node).resolve_left fun ev => none (t.covers o ha ⟨e, he, ev⟩)

/-- No distributional assumptions on the recorded permutation calls.
Their deviation from fresh draws is included in the remainder. -/
theorem delta_le (lo : liftCalls ≤ q) (hi : q < stateCount) :
    delta profile A ≤ auditError q + remainder profile A t := by
  unfold delta remainder
  rw [← add_assoc]
  refine (Protocol.pr_cover _ ?_).trans (add_le_add (pr_checks profile A t hi) le_rfl)
  intro o bad
  refine Classical.or_iff_not_imp_right.mpr fun h => ?_
  obtain ⟨_, _, fault⟩ := t.display lo bad h
  exact fault.breaks

private theorem audit_formula (b : ℕ) :
    auditError b =
      b * Fs.fsDelta (1 / 2 ^ 100) b +
        24 * (b * Fs.fsDelta (3 / (↑(P ^ 5) : ℚ)) b) + b * Reduction.predictionCost b := by
  rw [auditError, Layer.checkError, Reduction.error, card_EF]
  rfl

theorem delta_le_bias (cap : Reader.capacityFor Reader.liftProfile Lift.program =
    some Node.liftCap) (lo : liftCalls ≤ q) (hi : q < stateCount) :
    delta profile A ≤ auditError q + bias profile A t := by
  rw [← remainder_eq_bias profile A t cap]
  exact delta_le profile A t lo hi

theorem audit_40 :
    1 / 2 ^ 60 < auditError (2 ^ 40) ∧
    auditError (2 ^ 40) < 10001 / (10000 * 2 ^ 60) := by
  rw [audit_formula]
  decide +kernel

/-- Both log tests can be selected adaptively in one ideal experiment. -/
theorem ideal_40 {α : Type} (game : Comp α)
    (hc : game.QueryCostAtMost permutationCallCost (2 ^ 40)) :
    Pr ((game.interp lazyPermutation).run []) (fun a => ¬ Checks a.2) <
      10001 / (10000 * 2 ^ 60) := by
  have hi : 2 ^ 40 < stateCount := by decide +kernel
  have h := Protocol.pr_not_and ((game.interp lazyPermutation).run [])
    (fun a => Reader.liftLayer.Checks audit.keys a.2) (fun a => Reduction.Timely a.2)
  exact lt_of_le_of_lt (h.trans (add_le_add (Reader.liftLayer.pr_checks audit.keys game hi hc)
    (Reduction.pr_not_timely game hi hc))) audit_40.2

theorem ideal_cycle_40 {α : Type} (game : Comp α)
    (hc : game.QueryCostAtMost permutationCallCost (2 ^ 40)) :
    Pr ((game.interp lazyPermutation).run [])
      (fun a => ∃ c, Relation.TransGen (audit.Depends a.2) c c) < 1 / 2 ^ 74 := by
  refine lt_of_le_of_lt (audit.pr_cycle game (by decide +kernel) hc) ?_
  rw [show audit.keys.length = 24 from rfl, Reduction.error, card_EF]
  decide +kernel

variable (B : Prover vectorConfig 23 (2 ^ 40))

/-- Select the record after seeing the full log. Only the full log is
compared to fresh outputs, and the two lengths play different roles. -/
theorem delta_recorded (u : Recording 23 liftCalls) (log : Outcome → Edges)
    (budget : ∀ o, (log o).length ≤ 2 ^ 36)
    (mean : Trace.average (experiment vectorProfile B) log audit.score (2 ^ 36) ≤ 1 / 2 ^ 101)
    (loss : Pr (experiment vectorProfile B) (fun o => unresolved 23 o ∨
      ¬ (u.log o).Sublist (log o)) ≤ 1 / 2 ^ 65) :
    delta vectorProfile B < 1 / 2 ^ 61 - nodeError 23 17 8 (2 ^ 40) ∧
      Pr (experiment vectorProfile B) (fun o => accepted 23 o ∧ ¬ ExecutionTree 23 (input o)) <
        1 / 2 ^ 61 := by
  have d : delta vectorProfile B < 1 / 2 ^ 61 - nodeError 23 17 8 (2 ^ 40) := by
    refine audit.pr_recorded_36 _ log u.log (gap := unresolved 23) ?_ budget le_rfl le_rfl
      le_rfl mean loss
    intro o bad h
    obtain ⟨_, _, fault⟩ := u.display le_rfl bad h
    exact fault.breach
  have h := Classical.choose_spec node_config
  exact ⟨d, lt_of_le_of_lt (fixed_bound vectorProfile le_rfl h.1 h.2 B)
    (by change nodeError 23 17 8 (2 ^ 40) + delta vectorProfile B < _; linarith only [d])⟩

private theorem vector_bound (u : Recording 23 q)
    (lo : liftCalls ≤ q) (hi : q < stateCount) {r d f : ℚ}
    (rem : remainder vectorProfile B u ≤ r)
    (hd : auditError q + r < d) (hf : nodeError 23 17 8 (2 ^ 40) + d ≤ f) :
    delta vectorProfile B < d ∧
      Pr (experiment vectorProfile B) (fun o => accepted 23 o ∧ ¬ ExecutionTree 23 (input o)) < f := by
  have h := Classical.choose_spec node_config
  have sub := lt_of_le_of_lt (delta_le vectorProfile B u lo hi)
    (lt_of_le_of_lt (add_le_add le_rfl rem) hd)
  exact ⟨sub, lt_of_le_of_lt (fixed_bound vectorProfile le_rfl h.1 h.2 B)
    (lt_of_lt_of_le (add_lt_add_right sub _) hf)⟩

/-- Equal numerical budgets, with distinct units. The last hypothesis
covers the concrete drift and the missing lifts together. -/
theorem delta_40 (u : Recording 23 (2 ^ 40))
    (rem : remainder vectorProfile B u ≤ 1 / 2 ^ 60) :
    delta vectorProfile B < 9 / 2 ^ 62 ∧
      Pr (experiment vectorProfile B) (fun o => accepted 23 o ∧ ¬ ExecutionTree 23 (input o)) <
        1 / 2 ^ 58 := by
  refine vector_bound B u (by decide +kernel) (by decide +kernel) rem ?_ ?_
  · rw [audit_formula]
    decide +kernel
  · decide +kernel

/-- Keep the terminal budget, but allow only 2^36 distinct permutation
calls and a correspondingly smaller remainder. -/
theorem delta_36 (u : Recording 23 (2 ^ 36))
    (rem : remainder vectorProfile B u ≤ 1 / 2 ^ 64) :
    delta vectorProfile B < 9 / 2 ^ 66 ∧
      Pr (experiment vectorProfile B) (fun o => accepted 23 o ∧ ¬ ExecutionTree 23 (input o)) <
        1 / 2 ^ 61 := by
  refine vector_bound B u (by decide +kernel) (by decide +kernel) rem ?_ ?_
  · rw [audit_formula]
    decide +kernel
  · decide +kernel

/-- At this budget every non-reader fault fits, regardless of cycle
length. A matching initial capacity suffices for the reader. -/
theorem compact_error : auditError liftCalls < 1 / 2 ^ 81 := by
  rw [audit_formula, lift_size]
  decide +kernel

theorem delta_compact (u : Recording 23 liftCalls)
    (rem : remainder vectorProfile B u ≤ 1 / 2 ^ 63) :
    delta vectorProfile B < 1 / 2 ^ 81 + 1 / 2 ^ 63 ∧
      Pr (experiment vectorProfile B) (fun o => accepted 23 o ∧ ¬ ExecutionTree 23 (input o)) <
        1 / 2 ^ 61 := by
  refine vector_bound B u le_rfl (by decide +kernel) rem ?_ ?_
  · exact add_lt_add_left compact_error _
  · decide +kernel

end ZkGuest.Node
