module

public import CompPoly.Fields.KoalaBear.Basic
public import LeanVMStatement.Field

@[expose] public section

/-!
# The statement's base field is KoalaBear

`LeanVMStatement.F` is `Fin P` with `Fin`'s modular operations, so that the statement needs no library.
Here: it is `ZMod P`, CompPoly's `KoalaBear.Field`, operations included, so that Mathlib's and
CompPoly's theorems about that field are theorems about the statement's.
-/

namespace LeanVM

open LeanVMStatement

/-- The statement's prime is CompPoly's. -/
theorem P_eq_fieldSize : P = KoalaBear.fieldSize := by
  simp [P, KoalaBear.fieldSize]

/-- The statement's field is CompPoly's KoalaBear field, as a type. -/
theorem F_eq_koalaBear : F = KoalaBear.Field := rfl

instance : Fact (Nat.Prime P) := ⟨P_eq_fieldSize ▸ KoalaBear.is_prime⟩

/-- The statement's field, with `ZMod P`'s field structure. -/
instance : Field F := inferInstanceAs (Field (ZMod P))

/-- `Fin`'s sum, which the statement uses, is the field's. -/
theorem add_eq (a b : F) : HAdd.hAdd (self := @instHAdd (Fin P) Fin.instAdd) a b = a + b := rfl

/-- `Fin`'s product, which the statement uses, is the field's. -/
theorem mul_eq (a b : F) : HMul.hMul (self := @instHMul (Fin P) Fin.instMul) a b = a * b := rfl

/-- `Fin`'s difference, which the statement uses, is the field's. -/
theorem sub_eq (a b : F) : HSub.hSub (self := @instHSub (Fin P) Fin.instSub) a b = a - b := rfl

/-- The statement's `natToF` is the cast of a natural number. -/
theorem natToF_eq (n : Nat) : natToF n = (n : F) := by
  apply Fin.ext
  show n % P = ZMod.val (n : ZMod P)
  rw [ZMod.val_natCast]

end LeanVM
