module

public import ZkGuest.FixedLoop
public import ZkGuest.Arith
public import ZkGuest.Dot

@[expose] public section

/-! The salted leaf pointer is authenticated separately. The fold uses only its message coordinates. -/

namespace ZkGuest.SaltedFold

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable (m : Memory) (base : Bool) (k : ℕ)

def row (out table leaves i : F) :=
  ef m (out + 5 * i) = dotSum m base (cell m (leaves + i)) table (2 ^ k)

theorem step {out table leaves i a b d v : F} (ptr : a = leaves + i) (read : cell m a = b)
    (stride : d = 5 * i) (dst : v = out + d)
    (eval : ef m v = extVal m .dotProduct base b table 0 (2 ^ k)) :
    row m base k out table leaves i := by
  rw [row, ← ptr, read, ← stride, ← dst]
  exact dotSum_of m (Nat.two_pow_pos _) eval

variable (n : ℕ)

def turn (a : Fin 3 → F) := row m base k (a 0) (a 1) (a 2)

def Folded (m : Memory) (base : Bool) (k n : ℕ) (leaves point result : F) :=
  ∃ tab, EqTable m k point tab ∧ ∀ i < n, row m base k result tab leaves (natToF i)

def Spec (fp : F) :=
  Folded m base k n (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4))

theorem of {fp s eqFrame tab loopFrame : F} (_ : m.size ≤ 2 ^ 26 ∧ Ones m ∧ ef m 32 = 1 ∧ ef m 8 = 0)
    (_ : cell m (fp + 4) = fp + s)
    (arg : cell m (eqFrame + 2) = cell m (fp + 3))
    (eq : EqTable m k (cell m (eqFrame + 2)) (cell m (eqFrame + 3)))
    (ret : cell m (eqFrame + 3) = tab)
    (start : cell m (loopFrame + 2) = 0)
    (out : cell m (loopFrame + 3) = cell m (fp + 4))
    (table : cell m (loopFrame + 4) = tab)
    (data : cell m (loopFrame + 5) = cell m (fp + 2))
    (run : FixedLoop.Spec m n 15 3 (turn m base k) loopFrame) (small : n < P) :
    Spec m base k n fp := by
  rw [arg, ret] at eq
  have rows := run small start
  change ∀ i < n, row m base k (cell m (loopFrame + 3)) (cell m (loopFrame + 4))
    (cell m (loopFrame + 5)) (natToF i) at rows
  rw [out, table, data] at rows
  exact ⟨tab, eq, rows⟩

end ZkGuest.SaltedFold
