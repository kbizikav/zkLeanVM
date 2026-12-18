module

public import ZkGuest.ReaderCarry

@[expose] public section

/-! The initial table contribution remains unchanged while the opening loop adds its four rounds of weights. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {a : Arrays} {w fp gw init : F} {i : ℕ} {history : History}

def WeightRows (m : Memory) (a : Arrays) (w : F) :=
  ∀ j < 4, Carry.At m liftShape a.combs a.points a.stirs w j

theorem weight_rows (a : Arrays)
    (h : Open.Weights m liftShape fp a.combs a.points a.stirs init w gw) :
    weightPoint m w 0 = efs m (cell m (fp + 10)) 24 ∧ weightValue m w 0 = ef m init ∧
    WeightRows m a w ∧ weightValue m w 4 = ef m (cell m (fp + 11)) := by
  obtain ⟨_, start, value, z, co, pt, st, address, count, ⟨k, hk, steps⟩, done⟩ := h
  rw [count, z, zero_add] at hk
  have len : 4 ≤ k := le_of_natToF (by decide) hk.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightPoint, natToF_zero, mul_zero, add_zero, start]; rfl
  · rw [weightValue, natToF_zero, mul_zero, add_zero, value]
  · intro j hj
    obtain ⟨r, hr, idx, row⟩ := steps j (lt_of_lt_of_le hj len)
    rw [z, zero_add] at idx
    change r < 4 at hr
    obtain rfl : j = r := natToF_inj (by unfold P; omega) (by unfold P; omega) idx
    rwa [co, pt, st, address] at row
  · rw [done]; rfl

theorem add_rows (rows : WeightRows m a w) (n : ℕ) (bound : i + n ≤ 4)
    (others : EF) (saved : List.Forall₂ (recorded m a) (List.range' i n) history) :
    forIn history (weightPoint m w i, others + weightValue m w i, i + 1) (addWeights liftConfig) =
      pure (weightPoint m w (i + n), others + weightValue m w (i + n), i + n + 1) := by
  induction n generalizing i history with
  | zero =>
    rw [List.range'_zero] at saved
    cases saved
    rw [List.forIn_nil]
    rfl
  | succ n ih =>
    rw [List.range'_succ] at saved
    cases saved with
    | cons head tail =>
      have before : i < 4 := by omega
      obtain ⟨drop, add⟩ := carry_step before head (rows _ before)
      rw [List.forIn_cons]
      simp only [addWeights, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, pure_bind,
        show liftConfig.factorAt i = factorAt i from rfl, drop, add_assoc others, add]
      rw [ih (i := i + 1) (by omega) tail, show i + 1 + n = i + (n + 1) by omega]

theorem weight_sum_eq (rows : WeightRows m a w) (first : Batch) (others : EF)
    (start : roundWeights (weightPoint m w 0) first.1 first.2 = others + weightValue m w 0)
    (saved : List.Forall₂ (recorded m a) (List.range 4) history) :
    weightSum liftConfig (first :: history) (weightPoint m w 0) =
      pure (weightPoint m w 4, others + weightValue m w 4, 5) := by
  rw [weightSum, List.forIn_cons]
  simp only [addWeights, lt_self_iff_false, ↓reduceIte, start, zero_add, pure_bind]
  exact add_rows (i := 0) rows 4 (by decide) others saved

end ZkGuest.Reader
