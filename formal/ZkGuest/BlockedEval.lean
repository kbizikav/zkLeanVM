module

public import ZkGuest.ReaderCoeff
public import ZkGuest.ReaderPrefix

@[expose] public section

/-! The two dot products evaluate a polynomial in blocks of 16. The last block can be shorter. Scales carry the initial base-field factor. -/

namespace ZkGuest.BlockedEval

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Reader Whir Air

variable {m : Memory} {a coeffs sums out pw t w base : F} {k n : ℕ}

def Value (m : Memory) (a coeffs sums : F) (n : ℕ) :=
  ef m sums = evalUnivariate (efs m coeffs n) (EF.ofBase a)

inductive Pieces (m : Memory) (a : F) : F → F → ℕ → ℕ → Prop
  | last {xs ys : F} {n : ℕ} : Value m a xs ys n → Pieces m a xs ys n 1
  | more {xs ys : F} {n k : ℕ} : Value m a xs ys 16 →
      Pieces m a (xs + 80) (ys + 5) n k → Pieces m a xs ys (16 + n) (k + 1)

def Scales (m : Memory) (start ratio base : F) (k : ℕ) : Prop :=
  cell m base = start ∧ ∀ j, j + 1 < k →
    cell m (base + natToF (j + 1)) = cell m (base + natToF j) * ratio

theorem value (powers : BasePowers m a pw 16) (pos : 0 < n) (width : n ≤ 16)
    (dot : ef m sums = extVal m .dotProduct true pw coeffs 0 n) :
    Value m a coeffs sums n := by
  have init : BasePowers m a pw n := ⟨powers.1, fun j hj => powers.2 j (lt_of_lt_of_le hj width)⟩
  rw [Value, dotSum_of m pos dot, base_dot, base_powers init, dotProduct_comm,
    dotProduct_powers _ _ _ (by simp [efs])]

theorem ratio (powers : BasePowers m a pw 16) (step : w = cell m (pw + 15) * a) :
    w = a ^ 16 := by
  have h (j : ℕ) (lt : j < 16) : cell m (pw + natToF j) = a ^ j := by
    induction j with
    | zero => rw [natToF_zero, add_zero, powers.1, pow_zero]
    | succ j ih => rw [powers.2 j lt, ih (by omega), pow_succ]
  rw [step, show cell m (pw + 15) = a ^ 15 from h 15 (by decide)]
  exact (pow_succ a 15).symm

theorem Scales.tail (s : Scales m t w base (k + 2)) :
    Scales m (t * w) w (base + 1) (k + 1) := by
  constructor
  · have h := s.2 0 (by omega)
    simpa only [natToF_zero, add_zero, s.1, show natToF (0 + 1) = 1 from rfl] using h
  intro j hj
  rw [add_assoc, add_assoc, show (1 : F) = natToF 1 from rfl, ← natToF_add, ← natToF_add,
    Nat.add_comm 1 j, Nat.add_comm 1 (j + 1)]
  exact s.2 (j + 1) (by omega)

theorem Pieces.eval (parts : Pieces m a coeffs sums n k) (s : Scales m t (a ^ 16) base k) :
    dotSum m true base sums k =
      EF.ofBase t * evalUnivariate (efs m coeffs n) (EF.ofBase a) := by
  rw [base_dot, dotProduct_comm]
  induction parts generalizing base t with
  | last val =>
    rw [first_cell, efs_cons, List.map_cons, dotProduct_cons, s.1, val, show cells m (base + 1) 0 = [] from rfl,
      List.map_nil, dotProduct_nil_left, add_zero]
  | @more xs ys n k val rest ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by cases rest <;> exact ⟨_, rfl⟩
    rw [first_cell, efs_cons, List.map_cons, dotProduct_cons, s.1, val, efs_add m xs 16 n,
      evalUnivariate_append, length_efs, ih s.tail]
    change _ + ofBaseHom (t * a ^ 16) * _ = _
    rw [map_mul, map_pow, mul_assoc, mul_add]
    rfl

def Post (m : Memory) (n : ℕ) (fp : F) :=
  ef m (cell m (fp + 5)) = EF.ofBase (cell m (fp + 4)) *
    evalUnivariate (efs m (cell m (fp + 2)) n) (EF.ofBase (cell m (fp + 3)))

theorem result (parts : Pieces m a coeffs sums n k) (s : Scales m t (a ^ 16) base k)
    (pos : 0 < k) (dot : ef m out = extVal m .dotProduct true base sums 0 k) :
    ef m out = EF.ofBase t * evalUnivariate (efs m coeffs n) (EF.ofBase a) :=
  (dotSum_of m pos dot).trans (parts.eval s)

theorem one {v : F} (dot : ef m out = EF.ofBase (cell m base) * ef m v) :
    ef m out = extVal m .dotProduct true base v 0 1 := by
  simp only [extVal, extA, ite_true, ExtensionOp.term, Nat.mul_zero, natToF_zero, add_zero, dot]

end ZkGuest.BlockedEval
