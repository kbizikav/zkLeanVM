module

public import ZkGuest.ReaderFactors

@[expose] public section

/-! One carry row drops the folding coordinates, then adds the weights for one commitment answer and the queried leaves. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {a : Arrays} {i : ℕ} {w : F} {entry : Batch}

def weightPoint (m : Memory) (w : F) (i : ℕ) :=
  efs m (cell m (w + 3 * natToF i + 1)) (varsAt i)

def weightValue (m : Memory) (w : F) (i : ℕ) := ef m (cell m (w + 3 * natToF i + 2))

def CarryStep (m : Memory) (w : F) (i : ℕ) (entry : Batch) : Prop :=
  (weightPoint m w i).drop (factorAt i) = weightPoint m w (i + 1) ∧
    weightValue m w i + roundWeights (weightPoint m w (i + 1)) entry.1 entry.2 =
      weightValue m w (i + 1)

theorem carry_step (lt : i < 4) (record : recorded m a i entry)
    (atRow : Carry.At m liftShape a.combs a.points a.stirs w i) : CarryStep m w i entry := by
  obtain ⟨coeff, root, ev, folds, stmt⟩ := record
  obtain ⟨ow, qw, _, advance, ood, queries, sum⟩ := atRow
  obtain ⟨f, q, _, _, one, _⟩ := turn_matches lt
  rw [f] at advance
  rw [one] at ood
  rw [q] at queries
  rw [one, q] at sum
  have front := ood 0 (by decide)
  rw [natToF_zero, mul_zero, add_zero, add_zero] at front
  have small : varsAt (i + 1) < P := by interval_cases i <;> decide
  have atOne : w + 3 * natToF (i + 1) + 1 = w + 3 * natToF i + 4 := by
    rw [natToF_add, show natToF 1 = 1 from rfl, mul_add, mul_one, ← add_assoc w _ (3 : F),
      add_assoc (w + _) 3]
    rfl
  have atTwo : w + 3 * natToF (i + 1) + 2 = w + 3 * natToF i + 5 := by
    rw [natToF_add, show natToF 1 = 1 from rfl, mul_add, mul_one, ← add_assoc w _ (3 : F),
      add_assoc (w + _) 3]
    rfl
  rw [CarryStep, weightPoint, weightPoint, atOne]
  constructor
  · have split : varsAt i = factorAt i + varsAt (i + 1) := by interval_cases i <;> decide
    rw [split, efs_add, List.drop_left' (length_efs _ _ _), advance, natToF_mul]
    rfl
  · rw [weightValue, weightValue, atTwo, sum, weights_eq, stmt, nextBatch, terms_append,
      commitment_terms small front, answer_terms small queries, coeff,
      Nat.add_comm _ 1, efs_add m (cell m (a.combs + natToF i)) 1, split_dot (by simp [length_efs]),
      dot_ext, dot_ext, natToF_mul, show natToF 5 = 5 from rfl]
    rw [Whir.dotProduct_comm (efs m ow 1), Whir.dotProduct_comm (efs m qw _)]
    abel

end ZkGuest.Reader
