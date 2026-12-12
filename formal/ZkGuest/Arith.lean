module

public import ZkGuest.Chain

@[expose] public section

/-!
# The guest's arithmetic leaves

What the recursive verifier's small unrolled functions (utils.py) leave in the memory:
`powers_const` (`Powers`), `expand_from_univariate_base_const` (`Squares`) and
`expand_from_univariate_ext_const` (`SquaresE`). Each with the lemma a compiled member's facts
give it by: they are of the cells at `res + natToF k`, as the frame's addresses normalise.
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

variable (m : Memory)

/-- `powers_const(alpha, n)`: the first `n` powers of the extension element at `alpha`, at
`res`. -/
def Powers (n : ℕ) (alpha res : F) : Prop :=
  ∀ i < n, ef m (res + natToF (5 * i)) = ef m alpha ^ i

theorem powers_of {n : ℕ} {alpha res : F} (h32 : ef m 32 = 1)
    (h0 : ef m (res + natToF (5 * 0)) = ef m 32 * ef m 32)
    (h1 : 2 ≤ n → ef m (res + natToF (5 * 1)) = ef m alpha * ef m 32)
    (h : ∀ i, 1 ≤ i → i + 1 < n → ef m (res + natToF (5 * (i + 1)))
      = ef m (res + natToF (5 * i)) * ef m (res + natToF (5 * 1))) : Powers m n alpha res := by
  intro i
  induction i with
  | zero => intro _; rw [h0, h32, mul_one, pow_zero]
  | succ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [h1 (by omega), h32, mul_one, pow_one]
    · rw [h i hpos hi, ih (by omega), h1 (by omega), h32, mul_one, pow_succ]

/-- `expand_from_univariate_base_const(alpha, n)`: `alpha`, a base field element, squared
again and again, `n` cells at `res`. -/
def Squares (n : ℕ) (alpha res : F) : Prop :=
  ∀ i < n, cell m (res + natToF i) = alpha ^ 2 ^ i

theorem squares_of {n : ℕ} {alpha res : F} (h0 : cell m (res + natToF 0) = alpha)
    (h : ∀ i, i + 1 < n → cell m (res + natToF (i + 1))
      = cell m (res + natToF i) * cell m (res + natToF i)) : Squares m n alpha res := by
  intro i
  induction i with
  | zero => intro _; rw [h0, pow_zero, pow_one]
  | succ i ih => intro hi; rw [h i hi, ih (by omega), pow_succ 2 i, pow_mul, pow_two]

/-- `expand_from_univariate_ext_const(alpha, n)`: the extension element at `alpha` squared
again and again, `n` elements at `res`. -/
def SquaresE (n : ℕ) (alpha res : F) : Prop :=
  ∀ i < n, ef m (res + natToF (5 * i)) = ef m alpha ^ 2 ^ i

theorem squaresE_of {n : ℕ} {alpha res : F} (h32 : ef m 32 = 1)
    (h0 : ef m (res + natToF (5 * 0)) = ef m alpha * ef m 32)
    (h : ∀ i, i + 1 < n → ef m (res + natToF (5 * (i + 1)))
      = ef m (res + natToF (5 * i)) * ef m (res + natToF (5 * i))) : SquaresE m n alpha res := by
  intro i
  induction i with
  | zero => intro _; rw [h0, h32, mul_one, pow_zero, pow_one]
  | succ i ih => intro hi; rw [h i hi, ih (by omega), pow_succ 2 i, pow_mul, pow_two]

/-! ## The table of `eq(point, ·)` -/

/-- The table of `eq(point, ·)` as the guest builds it (`compute_eq_mle_extension`): from the
last coordinate, each one more halving the weight of the index it is the bit of. -/
def eqTable : List EF → List EF
  | [] => [1]
  | p :: ps => (eqTable ps).map (fun e => e * (1 - p)) ++ (eqTable ps).map (fun e => e * p)

/-- `compute_eq_mle_extension(point, n)`: the table of the `n` coordinates at `point`, at
`res`. -/
def EqTable (n : ℕ) (point res : F) : Prop := efs m res (2 ^ n) = eqTable (efs m point n)

theorem eq_level_zero {a : F} (h32 : ef m 32 = 1)
    (h : ef m (a + natToF (5 * 0)) = ef m 32 * ef m 32) : efs m a 1 = eqTable [] := by
  rw [h32, mul_one] at h
  show [ef m (a + natToF (5 * 0))] = [1]
  rw [h]

/-- One more coordinate: the table so far is at `old`, and at `new` each entry times `p` is
written above what it leaves of the entry. -/
theorem eq_level {old new : F} {k : ℕ} {ps : List EF} (p : EF) (h : efs m old k = eqTable ps)
    (hmul : ∀ i < k, ef m (new + natToF (5 * (k + i))) = p * ef m (old + natToF (5 * i)))
    (hadd : ∀ i < k, ef m (old + natToF (5 * i))
      = ef m (new + natToF (5 * (k + i))) + ef m (new + natToF (5 * i))) :
    efs m new (k + k) = eqTable (p :: ps) := by
  have lo : ∀ i < k, ef m (new + natToF (5 * i)) = ef m (old + natToF (5 * i)) * (1 - p) :=
    fun i hi => by linear_combination -(hadd i hi) - hmul i hi
  unfold efs at h ⊢
  rw [eqTable, ← h, List.range_add, List.map_append, List.map_map, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left fun i hi => lo i (List.mem_range.mp hi)
  · exact List.map_congr_left fun i hi => by
      show ef m (new + natToF (5 * (k + i))) = ef m (old + natToF (5 * i)) * p
      rw [hmul i (List.mem_range.mp hi), mul_comm]

end ZkGuest
