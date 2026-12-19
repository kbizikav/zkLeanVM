module

public import ZkGuest.Node.Sponge

@[expose] public section

/-!
# Collisions between two 136-cell records

`collisionTest_fixed` identifies the check on fixed Poseidon.
`record_collision_bound` is an ideal-permutation estimate. Both final
hashes use the same permutation as the preceding adaptive queries.
-/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Fs ZkLeanVM.Guest Sponge

def recordIV : List F := [136, 0, 0, 0, 0, 0, 0, 0]

abbrev Messages := List F × List F

def recordCollision (v : Messages) : Bool :=
  let digest := sliceHash Poseidon.permute 16 recordIV
  decide (v.1.length = 136 ∧ v.2.length = 136 ∧ v.1 ≠ v.2 ∧ digest v.1 = digest v.2)

def collisionTest {m : Type → Type} [Monad m] (π : List F → m (List F)) : Option Messages → m Bool
  | none => pure false
  | some (x, y) =>
    if x.length = 136 ∧ y.length = 136 ∧ x ≠ y then do
      let a ← feed π 17 recordIV x
      let b ← feed π 17 recordIV y
      return a.drop 8 == b.drop 8
    else pure false

theorem collisionTest_fixed (v : Option Messages) :
    collisionTest (m := Id) Poseidon.permute v = v.any recordCollision := by
  rcases v with _ | ⟨x, y⟩
  · rfl
  rw [collisionTest]
  change _ = recordCollision (x, y)
  unfold recordCollision
  split
  · next h =>
    obtain ⟨hx, hy, ne⟩ := h
    rw [feed_fixed, feed_fixed]
    dsimp only [Bind.bind, Pure.pure]
    rw [slice_absorb (k := 16) hx, slice_absorb (k := 16) hy]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_iff, hx, hy, and_iff_right ne, true_and,
      show recordIV.take 8 = recordIV from rfl]
  · next h =>
    exact (decide_eq_false_iff_not.mpr (fun ⟨hx, hy, ne, _⟩ => h ⟨hx, hy, ne⟩)).symm

private theorem feed_chain {E : Edges} {xs out : List F} (ok : NoFail E)
    (size : xs.length = 136) (run : MayIn E (feed oraclePermutation 17 recordIV xs) out) :
    ∃ e, Fs.Chain E recordIV (xs.take 8) ((chunks8 (xs.drop 8)).reverse.map absStep) e ∧
      rateY e = out.drop 8 := by
  obtain ⟨log, eq⟩ := feed_logged (σ := Equiv.refl _) (by rwa [relabel_refl])
    (by decide) (show xs.length = 8 * 17 from size) run
  have hl : Logged (edgeValue E) E (16 + 1) recordIV (xs.take 8 ++ xs.drop 8) := by
    rwa [List.take_append_drop]
  obtain ⟨e, c, out⟩ := hl.seed rfl (by simp [size]) (by simp [size])
  rw [List.take_append_drop] at out
  exact ⟨e, c, congrArg (List.drop 8) (out.trans eq.symm)⟩

theorem collision_failure {E : Edges} {v : Option Messages}
    (run : MayIn E (collisionTest oraclePermutation v) true) (ok : NoFail E) : False := by
  rcases v with _ | ⟨x, y⟩
  · exact Bool.noConfusion (show true = false from run)
  rw [collisionTest] at run
  split at run
  swap
  · exact Bool.noConfusion (show true = false from run)
  next h =>
    obtain ⟨hx, hy, ne⟩ := h
    obtain ⟨a, left, rest⟩ := (mayIn_bind _ _ _ _).mp run
    obtain ⟨b, right, ret⟩ := (mayIn_bind _ _ _ _).mp rest
    change true = (a.drop 8 == b.drop 8) at ret
    obtain ⟨e, he, ha⟩ := feed_chain ok hx left
    obtain ⟨e', he', hb⟩ := feed_chain ok hy right
    have iv : IVform recordIV := ⟨_, rfl⟩
    obtain rfl : e = e' := sel_inj ok iv iv he he' (s₁ := .rateY) (s₂ := .rateY)
      (ha.trans ((beq_iff_eq.mp ret.symm).trans hb.symm))
    obtain ⟨_, head, steps⟩ := chain_det_shape ok iv iv he he' (shape_abs _ _)
    have tail := congrArg List.flatten (List.reverse_injective
      (List.map_injective_iff.mpr absStep_injective steps))
    rw [chunks8_flatten, chunks8_flatten] at tail
    exact ne (by rw [← List.take_append_drop 8 x, head, tail, List.take_append_drop])

theorem collisionTest_cost (v : Option Messages) :
    (collisionTest oraclePermutation v).QueryCostAtMost permutationCallCost 34 := by
  rcases v with _ | ⟨x, y⟩
  · trivial
  rw [collisionTest]
  split
  · refine qc_bind (n₁ := 17) (n₂ := 17) _ _ (feed_cost _ _ _) fun a => ?_
    exact qc_bind (n₁ := 17) (n₂ := 0) _ _ (feed_cost _ _ _) fun _ => trivial
  · trivial

-- With no interactive sessions the log bound only charges permutation accidents and bias.
private def noSessions : Family Empty where
  prog := Empty.elim
  ε := 0
  ε_nonneg := le_rfl
  B := Empty.elim
  root s := nomatch s
  opens s := nomatch s
  iv := Empty.elim
  c₀ := Empty.elim
  steps := Empty.elim
  iv_form s := nomatch s
  iv_ne s := nomatch s
  left s := nomatch s
  sep s := nomatch s

noncomputable def collisionBound (q : ℕ) : ℚ :=
  let n := q + 34
  if n < stateCount then n * fsDelta 0 n else 1

theorem record_collision_bound {q : ℕ} (A : Comp (Option Messages))
    (cost : A.QueryCostAtMost permutationCallCost q) :
    Pr (Rpm.run (A >>= collisionTest oraclePermutation)) (· = true) ≤ collisionBound q := by
  unfold collisionBound
  dsimp only
  split
  swap
  · exact pr_le_one _ _
  rename_i small
  refine fs_bound noSessions _ small _ _ ?_
  rintro a E run rfl
  have size := runs_length _ (qc_bind A _ cost collisionTest_cost) run
  obtain ⟨v, M, _, test⟩ := (runs_bind _ _ _ _ _).mp run
  exact ⟨by simpa using size, fun ok =>
    (collision_failure (runs_mayIn _ test (fun _ h => h)) ok).elim⟩

theorem collision_error_40 : collisionBound (2 ^ 40) < 1 / 2 ^ 163 := by
  decide +kernel

end ZkGuest.Node
