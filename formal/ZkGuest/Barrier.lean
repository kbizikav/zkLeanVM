module

public import ZkGuest.Extraction

@[expose] public section

/-!
# A counting obstruction to a small original δ

The sample admits every well-sized step record. Reachability quantifies
over all valid executions on a digest, including ones the prover never
computed. An unobstructed root therefore requires two globally unique
digests for its public input, one for each program capacity.
-/

namespace ZkGuest.Fixture

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Whir ZkLeanVM.Guest ZkLeanVM.Fs ZkGuest.Recursion Base

/-- No search for a preimage is required. The definition of `Reached`
already includes the alternative execution on the same digest. -/
theorem unique_of_clear {root l a c i} (clear : ¬ Obstruction root)
    (rl : Reached root l) (read : programs.Reads l a)
    (call : programs.Verified l (programs.capOf (programs.step i)) (programs.hashStep a) c)
    (trueClaim : programs.TrueOf (programs.step i) c)
    {b : Record} (size : Sized b) (eq : programs.hashStep b = programs.hashStep a) :
    b = a := by
  obtain ⟨e, v, hb, _⟩ := leaf i size
  rw [eq] at v
  have re := rl.child (.inr ⟨i, rfl⟩) call trueClaim v
  have rb := (step_calls i v).2.1
  rw [hb] at rb
  by_contra ne
  exact clear (.stepHash re rl rb read eq ne)

/-- Includes all public inputs with even one unobstructed witness,
over all sizes and terminal data. -/
noncomputable def clearInputs : Finset Half := by
  classical
  exact Finset.univ.filter fun s => ∃ N b e, b.publicInput = List.ofFn s ∧
    Node.Witness N b e ∧ ¬ Obstruction e

theorem mem_clear {s : Half} : s ∈ clearInputs ↔
    ∃ N b e, b.publicInput = List.ofFn s ∧ Node.Witness N b e ∧ ¬ Obstruction e := by
  classical
  rw [clearInputs, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

-- Keep unification from reducing the enumeration of all P^8 inputs.
attribute [irreducible] clearInputs

private theorem unique_record (s : Half) (mem : s ∈ clearInputs) (i : Fin 2) :
    ∃ a : Record, Sized a ∧ a.cap = Node.halfCap i ∧ a.statement = List.ofFn s ∧
      ∀ b, Sized b → programs.hashStep b = programs.hashStep a → b = a := by
  obtain ⟨N, b, root, hs, he, clear⟩ := (mem_clear (s := s)).mp mem
  obtain ⟨_, _, l, rl, v, same, _, hc⟩ := clear_lift he clear i
  obtain ⟨cap, st, _⟩ := node_calls he.valid i
  obtain ⟨_, _, read, hcap, hst, call⟩ := lift_calls v
  refine ⟨Lift.child l, sized_of_read read.1, by rw [hcap, same, cap, capOf_step],
    by rw [hst, same, st, hs], ?_⟩
  rw [same, cap] at call
  exact fun _ size eq => unique_of_clear clear rl read call hc size eq

private theorem as_half (xs : List F) (h : xs.length = 8) :
    ∃ f : Half, List.ofFn f = xs := by
  refine ⟨fun i => xs.getD i.val 0, List.ext_getElem (by simp [h]) ?_⟩
  intro i hi hj
  rw [List.getElem_ofFn]
  simp [List.getD_eq_getElem?_getD, hj]

/-- The two program capacities are distinct, and the two digests per
statement must remain distinct even across different statements. -/
theorem clear_card : clearInputs.card * 2 < P ^ 8 := by
  choose a h using fun s : ↥clearInputs => unique_record s.val (Finset.coe_mem s)
  have digest (p : ↥clearInputs × Fin 2) : ∃ f : Half, List.ofFn f = programs.hashStep (a p.1 p.2) :=
    as_half _ (by rw [← output 0 _ (h p.1 p.2).1, length_cells])
  choose f hf using digest
  have inj : Function.Injective f := by
    rintro ⟨s, i⟩ ⟨t, j⟩ eq
    have same : a s i = a t j := (h t j).2.2.2 _ (h s i).1
      ((hf (s, i)).symm.trans ((congrArg List.ofFn eq).trans (hf (t, j))))
    refine Prod.ext (Subtype.ext (List.ofFn_injective ?_)) ?_
    · exact (h s i).2.2.1.symm.trans (same ▸ (h t j).2.2.1)
    · have cap : Node.halfCap i = Node.halfCap j :=
        (h s i).2.1.symm.trans (same ▸ (h t j).2.1)
      exact (show ∀ u v : Fin 2, Node.halfCap u = Node.halfCap v → u = v by decide +kernel) i j cap
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, card_half] at bound
  have odd : P ^ 8 % 2 = 1 := by decide +kernel
  omega

/-- On more than half of the possible public inputs, every witness
is obstructed. The statement quantifies over *all* terminal data. -/
theorem majority :
    P ^ 8 < (P ^ 8 - clearInputs.card) * 2 ∧ ∀ s ∉ clearInputs, ∀ N b e,
      b.publicInput = List.ofFn s → Node.Witness N b e → Obstruction e := by
  refine ⟨by have := clear_card; omega, ?_⟩
  intro s hs N b e eq he
  by_contra h
  exact hs (mem_clear.mpr ⟨N, b, e, eq, he, h⟩)

variable {cfg : WhirConfig} {N Q : ℕ} (profile : Profile)
  (hN : 23 ≤ N) (hcfg : nodeTable profile.logInvRate N = some cfg)
  (hnv : cfg.factorAt 0 + nv cfg 1 = N) (A : Node.Prover cfg N Q)

include hN hcfg hnv in
/-- The total accepted mass outside the exceptional set is charged
to the *original* δ, up to the terminal error. -/
theorem forced_delta :
    Pr (Node.experiment profile A) (fun o => Node.accepted N o ∧
      ¬ ∃ s ∈ clearInputs, (Node.input o).publicInput = List.ofFn s) ≤
      nodeError N 17 8 Q + Node.delta profile A := by
  unfold Node.delta
  refine (Protocol.pr_cover _ ?_).trans
    (add_le_add (Node.terminal_error profile hN hcfg hnv A) le_rfl)
  rintro o ⟨ha, hn⟩
  by_cases hw : ∃ e, Node.Witness N (Node.input o) e
  · refine .inr ⟨ha, hw, fun e he => ?_⟩
    by_contra clear
    obtain ⟨s, eq⟩ := as_half _ he.valid.2.1
    exact hn ⟨s, mem_clear.mpr ⟨N, _, e, eq.symm, he, clear⟩, eq.symm⟩
  · exact .inl ⟨ha, hw⟩

private theorem mass (coins : Coins Node.Outcome) (p : Node.Outcome → Half → Prop)
    (bound : ∀ s, Pr coins (fun o => p o s) ≤ 1 / (↑(P ^ 8) : ℚ)) (S : Finset Half) :
    Pr coins (fun o => ∃ s ∈ S, p o s) ≤ S.card / (↑(P ^ 8) : ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pr_eq_ex, ex_const]
  | @insert a S new ih =>
    rw [Finset.card_insert_of_notMem new, Nat.cast_add, Nat.cast_one, add_comm, add_div]
    refine (Protocol.pr_cover _ ?_).trans (add_le_add (bound a) ih)
    rintro o ⟨s, hs, hp⟩
    rcases Finset.mem_insert.mp hs with rfl | h
    · exact .inl hp
    · exact .inr ⟨s, h, hp⟩

include hN hcfg hnv in
/-- Uniform public input suffices. The assumption only bounds the
joint mass of acceptance and any one input. -/
theorem uniform_delta (bound : ∀ s : Half,
    Pr (Node.experiment profile A)
      (fun o => Node.accepted N o ∧ (Node.input o).publicInput = List.ofFn s) ≤
        1 / (↑(P ^ 8) : ℚ)) :
    Pr (Node.experiment profile A) (Node.accepted N) - 1 / 2 - nodeError N 17 8 Q <
      Node.delta profile A := by
  let coins := Node.experiment profile A
  let p := fun o (s : Half) => Node.accepted N o ∧ (Node.input o).publicInput = List.ofFn s
  have half : Pr coins (fun o => ∃ s ∈ clearInputs, p o s) < 1 / 2 := by
    refine lt_of_le_of_lt (mass coins p bound clearInputs) ?_
    rw [div_lt_div_iff₀ (by unfold P; positivity) (by norm_num), one_mul]
    exact_mod_cast clear_card
  have cover : Pr coins (Node.accepted N) ≤
      Pr coins (fun o => ∃ s ∈ clearInputs, p o s) + (nodeError N 17 8 Q + Node.delta profile A) := by
    refine (Protocol.pr_cover _ ?_).trans (add_le_add le_rfl (forced_delta profile hN hcfg hnv A))
    intro o ha
    refine Classical.or_iff_not_imp_left.mpr fun hn => ⟨ha, ?_⟩
    rintro ⟨s, hs, eq⟩
    exact hn ⟨s, hs, ha, eq⟩
  change Pr coins _ - _ - _ < _
  linarith only [half, cover]

open Node

variable (B : Prover vectorConfig 23 (2 ^ 40))

/-- No uniform-input assumption. For each of the majority of inputs
separately, a successful proof is charged at its full joint mass. -/
theorem success_40 {s : Half} (hs : s ∉ clearInputs) (u : Recording 23 liftCalls) :
    Pr (experiment vectorProfile B) (fun o => accepted 23 o ∧
      (input o).publicInput = List.ofFn s ∧ ExecutionTree 23 (input o)) <
        1 / 2 ^ 81 + bias vectorProfile B u := by
  refine lt_of_le_of_lt ((Terminal.pr_mono _ ?_).trans
    (success_bias vectorProfile B u le_rfl (by decide +kernel))) (add_lt_add_left compact_error _)
  rintro o ⟨acc, eq, tree⟩
  refine ⟨acc, ⟨?_, fun _ v => majority.2 s hs _ _ _ eq v⟩, tree⟩
  obtain ⟨e, he, _⟩ := tree
  exact ⟨e, he⟩

theorem point_delta_40 {s : Half} (hs : s ∉ clearInputs) :
    Pr (experiment vectorProfile B)
        (fun o => accepted 23 o ∧ (input o).publicInput = List.ofFn s) - 1 / 2 ^ 61 <
      delta vectorProfile B := by
  have h := Classical.choose_spec node_config
  rw [sub_lt_iff_lt_add, add_comm (delta _ _)]
  refine lt_of_le_of_lt ((Terminal.pr_mono _ ?_).trans
    (forced_delta vectorProfile le_rfl h.1 h.2 B)) (add_lt_add_left nodeError_40.2 _)
  rintro o ⟨acc, eq⟩
  refine ⟨acc, ?_⟩
  rintro ⟨t, ht, eq'⟩
  exact hs (List.ofFn_injective (eq'.symm.trans eq) ▸ ht)

/-- A conditional incompatibility, not a completeness proof. Different
provers may be used for different inputs. -/
theorem completeness_barrier {r : ℚ} (complete : ∀ s : Half,
    ∃ C : Prover vectorConfig 23 (2 ^ 40), r ≤ Pr (experiment vectorProfile C)
      (fun o => accepted 23 o ∧ (input o).publicInput = List.ofFn s)) :
    ∃ C : Prover vectorConfig 23 (2 ^ 40), r - 1 / 2 ^ 61 < delta vectorProfile C := by
  have outside : ∃ s, s ∉ clearInputs := by
    by_contra! all
    have h := Finset.card_le_card (show Finset.univ ⊆ clearInputs from fun s _ => all s)
    rw [Finset.card_univ, card_half] at h
    have := clear_card
    omega
  obtain ⟨s, hs⟩ := outside
  obtain ⟨C, hc⟩ := complete s
  exact ⟨C, lt_of_le_of_lt (sub_le_sub hc le_rfl) (point_delta_40 C hs)⟩

end ZkGuest.Fixture
