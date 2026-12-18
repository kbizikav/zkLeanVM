module

public import ZkGuest.BlockedEval
public import ZkGuest.FixedLoop
public import ZkGuest.ReaderFactors
public import ZkGuest.ReaderMaskedSwitchEffect

@[expose] public section

/-! The same authenticated base-field point is used for the row weight and for the switch mask. Mask evaluations start at the first coefficient after the message. -/

namespace ZkGuest.SwitchRows

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Reader Reader.Masked

variable (m : Memory)

def query (d : ℕ) (a : Fin 3 → F) (i : F) :=
  ef m (a 2 + 5 * i) = factor (EF.ofBase (cell m (a 1 + i))) d (efs m (a 0) d)

def mask (d n : ℕ) (a : Fin 3 → F) (i : F) :=
  ef m (a 1 + 5 * i) = maskValue d (efs m (a 0) n) (EF.ofBase (cell m (a 2 + i))) n

def fresh (a : Fin 5 → F) (i : F) :=
  evalUnivariate (efs m (a 0) 21) (EF.ofBase (cell m (a 4 + i))) =
    (ef m (cell m (a 2 + i)) + ef m (a 3) * ef m (a 1 + 5 * i)) * ef m 32

variable {src x sqFrame sq mul dst i pts out p : F}

theorem query_step (d : ℕ) (lo : 0 < d) (hi : d < 33)
    (ptr : src = pts + i) (pt : cell m src = x) (arg : cell m (sqFrame + 2) = x)
    (squares : Squares m d (cell m (sqFrame + 2)) (cell m (sqFrame + 3)))
    (result : cell m (sqFrame + 3) = sq) (stride : mul = 5 * i) (addr : dst = out + mul)
    (value : ef m dst = extVal m .eq true sq p 0 d) :
    ef m (out + 5 * i) = factor (EF.ofBase (cell m (pts + i))) d (efs m p d) := by
  rw [arg, result] at squares
  rw [← ptr, pt, ← stride, ← addr]
  exact base_factor (by unfold P; omega) ⟨d, sq, rfl, hi, squares, eqProd_of m lo value⟩

theorem mask_step (d n : ℕ) {scale call : F}
    (ptr : src = pts + i) (pt : cell m src = x) (arg : cell m (sqFrame + 2) = x)
    (squares : Squares m (d + 1) (cell m (sqFrame + 2)) (cell m (sqFrame + 3)))
    (result : cell m (sqFrame + 3) = sq) (last : cell m (sq + natToF d) = scale)
    (stride : mul = 5 * i) (addr : dst = out + mul)
    (coeffs : cell m (call + 2) = p) (point : cell m (call + 3) = x)
    (factor : cell m (call + 4) = scale) (whereTo : cell m (call + 5) = dst)
    (eval : BlockedEval.Post m n call) :
    ef m (out + 5 * i) = maskValue d (efs m p n) (EF.ofBase (cell m (pts + i))) n := by
  rw [arg, result] at squares
  rw [BlockedEval.Post, coeffs, point, factor, whereTo, ← last, squares d (Nat.lt_succ_self d)] at eval
  rw [← ptr, pt, ← stride, ← addr, eval, maskValue, List.take_of_length_le (length_efs m p n).le]
  exact congrArg (· * _) (map_pow ofBaseHom x _)

theorem fresh_step {v t call gamma u q a b z y leaves : F}
    (coeff : v = t) (ptr : src = pts + i) (pt : cell m src = x)
    (data : cell m (call + 2) = p) (point : cell m (call + 3) = x)
    (one : cell m (call + 4) = 1) (dstPtr : cell m (call + 5) = v)
    (eval : BlockedEval.Post m 21 call) (stride : mul = 5 * i) (addr : dst = out + mul)
    (fac : u = q) (scaled : ef m q = ef m gamma * ef m dst)
    (index : a = leaves + i) (leaf : cell m a = b) (combined : z = y)
    (total : ef m y = ef m b + ef m u) (eq : ef m t = ef m z * ef m 32) :
    evalUnivariate (efs m p 21) (EF.ofBase (cell m (pts + i))) =
      (ef m (cell m (leaves + i)) + ef m gamma * ef m (out + 5 * i)) * ef m 32 := by
  rw [BlockedEval.Post, data, point, one, dstPtr, coeff, eq, combined, total, fac, scaled,
    show EF.ofBase 1 = 1 from rfl, one_mul] at eval
  rw [← ptr, pt, ← index, leaf, ← stride, ← addr]
  exact eval.symm

end ZkGuest.SwitchRows
