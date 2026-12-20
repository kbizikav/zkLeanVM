module

public import CompPoly.Fields.KoalaBear.Ext5
public import LeanVM.Field

@[expose] public section

/-!
# The statement's extension field is a field

`LeanVMStatement.EF` is five coefficients with a product written out by hand. Here: the map to
CompPoly's `KoalaBear.Ext5 = KoalaBear[X]/(X^5 + X^2 - 1)` that keeps the coefficients is a
bijection preserving `0`, `1`, `+`, `-` and `*`, so `EF` is a field of `P^5` elements, with the
statement's own operations (`instance : Field EF`), and the statement's `EF.pow` and `EF.inv` are
the field's power and inverse. The irreducibility of `X^5 + X^2 - 1` is CompPoly's
(`KoalaBear.quinticPoly_irreducible`).
-/

namespace LeanVM

open LeanVMStatement CompPoly.Extension Polynomial

/-! ## The base field's operations -/

theorem neg_eq (a : F) : Neg.neg (self := Fin.neg P) a = -a := rfl

/-- The statement's `F.pow` is the field's power. -/
theorem F_pow_eq (a : F) (n : Nat) : a.pow n = a ^ n := by
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    unfold F.pow
    split
    · next h => subst h; exact (pow_zero a).symm
    · next h =>
      have hlt : n / 2 < n := by omega
      simp only [ih _ hlt]
      split
      · next hodd =>
        rw [← pow_two, ← pow_mul, ← pow_succ']
        congr 1; omega
      · next heven =>
        rw [← pow_two, ← pow_mul]
        congr 1; omega

/-- The statement's `F.inv` is the field's inverse. -/
theorem F_inv_eq (a : F) : a.inv = a⁻¹ := by
  unfold F.inv
  rw [F_pow_eq]
  by_cases h : a = 0
  · subst h; simp [P]
  · have hcard : (a : ZMod P) ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one h
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ]
    exact hcard

/-! ## The extension -/

/-- The element of CompPoly's `Ext5` with the same coefficients. -/
def toExt5 (a : EF) : KoalaBear.Ext5 :=
  Ext.ofVector #v[a.c0, a.c1, a.c2, a.c3, a.c4]

/-- The element of the statement's field with the same coefficients. -/
def ofExt5 (x : KoalaBear.Ext5) : EF :=
  ⟨x.coeffs[0], x.coeffs[1], x.coeffs[2], x.coeffs[3], x.coeffs[4]⟩

theorem ofExt5_toExt5 (a : EF) : ofExt5 (toExt5 a) = a := rfl

theorem toExt5_ofExt5 (x : KoalaBear.Ext5) : toExt5 (ofExt5 x) = x := by
  apply Ext.coeffs_injective
  apply Vector.ext
  intro i hi
  have hi5 : i < 5 := hi
  interval_cases i <;> rfl

/-- The coefficients kept: a bijection. -/
def equivExt5 : EF ≃ KoalaBear.Ext5 where
  toFun := toExt5
  invFun := ofExt5
  left_inv := ofExt5_toExt5
  right_inv := toExt5_ofExt5

theorem toExt5_injective : Function.Injective toExt5 := equivExt5.injective

/-- The quotient ring `KoalaBear[X]/(X^5 + X^2 - 1)`. -/
abbrev Quot5 : Type := AdjoinRoot KoalaBear.ext5Params.poly

/-- A base-field element in the quotient ring. -/
noncomputable def toQuot5 : F →+* Quot5 := (algebraMap KoalaBear.Field Quot5 :)

/-- `toExt5 a` in the quotient ring, by its coefficients. -/
theorem toQuot_toExt5 (a : EF) :
    Ext.toQuot (toExt5 a)
      = toQuot5 a.c0 + toQuot5 a.c1 * Ext.rt KoalaBear.ext5Params
        + toQuot5 a.c2 * Ext.rt KoalaBear.ext5Params ^ 2
        + toQuot5 a.c3 * Ext.rt KoalaBear.ext5Params ^ 3
        + toQuot5 a.c4 * Ext.rt KoalaBear.ext5Params ^ 4 := by
  rw [Ext.toQuot]
  show ∑ i : Fin 5, _ = _
  rw [Fin.sum_univ_five]
  show toQuot5 a.c0 * _ ^ 0 + toQuot5 a.c1 * _ ^ 1 + toQuot5 a.c2 * _ ^ 2
    + toQuot5 a.c3 * _ ^ 3 + toQuot5 a.c4 * _ ^ 4 = _
  ring

/-- The adjoined root satisfies `r^5 + r^2 - 1 = 0`. -/
theorem rt_quintic :
    Ext.rt KoalaBear.ext5Params ^ 5 + Ext.rt KoalaBear.ext5Params ^ 2 - 1 = 0 := by
  have h := congrArg Ext.toQuot KoalaBear.ext5Gen_pow_five
  simp only [Ext.toQuot_pow, KoalaBear.toQuot_ext5Gen, Ext.toQuot_sub, Ext.ofBase_one,
    Ext.toQuot_one] at h
  linear_combination h

theorem toExt5_zero : toExt5 0 = 0 := by
  apply Ext.ext; intro i; fin_cases i <;> rfl

theorem toExt5_one : toExt5 1 = 1 := by
  apply Ext.ext; intro i; fin_cases i <;> rfl

theorem toExt5_add (a b : EF) : toExt5 (a + b) = toExt5 a + toExt5 b := by
  apply Ext.ext; intro i; fin_cases i <;> rfl

theorem toExt5_sub (a b : EF) : toExt5 (a - b) = toExt5 a - toExt5 b := by
  apply Ext.ext; intro i; fin_cases i <;> rfl

theorem toExt5_neg (a : EF) : toExt5 (-a) = -toExt5 a := by
  show toExt5 (0 - a) = _
  rw [toExt5_sub, toExt5_zero, zero_sub]

/-- The statement's product is the product modulo `X^5 + X^2 - 1`. -/
theorem toExt5_mul (a b : EF) : toExt5 (a * b) = toExt5 a * toExt5 b := by
  apply Ext.toQuot_injective
  rw [Ext.toQuot_mul, toQuot_toExt5, toQuot_toExt5, toQuot_toExt5]
  have h := rt_quintic
  generalize Ext.rt KoalaBear.ext5Params = r at h ⊢
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  obtain ⟨b0, b1, b2, b3, b4⟩ := b
  show toQuot5 (a0 * b0 + (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) - a4 * b4)
    + toQuot5 (a0 * b1 + a1 * b0 + (a2 * b4 + a3 * b3 + a4 * b2)) * r
    + toQuot5 (a0 * b2 + a1 * b1 + a2 * b0 - (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1)
        + (a3 * b4 + a4 * b3) + a4 * b4) * r ^ 2
    + toQuot5 (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 - (a2 * b4 + a3 * b3 + a4 * b2) + a4 * b4)
        * r ^ 3
    + toQuot5 (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 - (a3 * b4 + a4 * b3)) * r ^ 4
    = (toQuot5 a0 + toQuot5 a1 * r + toQuot5 a2 * r ^ 2 + toQuot5 a3 * r ^ 3 + toQuot5 a4 * r ^ 4)
      * (toQuot5 b0 + toQuot5 b1 * r + toQuot5 b2 * r ^ 2 + toQuot5 b3 * r ^ 3 + toQuot5 b4 * r ^ 4)
  simp only [map_add, map_sub, map_mul]
  generalize toQuot5 a0 = A0
  generalize toQuot5 a1 = A1
  generalize toQuot5 a2 = A2
  generalize toQuot5 a3 = A3
  generalize toQuot5 a4 = A4
  generalize toQuot5 b0 = B0
  generalize toQuot5 b1 = B1
  generalize toQuot5 b2 = B2
  generalize toQuot5 b3 = B3
  generalize toQuot5 b4 = B4
  linear_combination
    (-((A1 * B4 + A2 * B3 + A3 * B2 + A4 * B1 - A4 * B4) + (A2 * B4 + A3 * B3 + A4 * B2) * r
      + (A3 * B4 + A4 * B3) * r ^ 2 + A4 * B4 * r ^ 3)) * h

/-! ## The field structure, on the statement's operations -/

instance : NatCast EF := ⟨fun n => ofExt5 n⟩
instance : IntCast EF := ⟨fun n => ofExt5 n⟩
instance : SMul ℕ EF := ⟨fun n a => ofExt5 (n • toExt5 a)⟩
instance : SMul ℤ EF := ⟨fun n a => ofExt5 (n • toExt5 a)⟩
instance : Pow EF ℕ := ⟨fun a n => ofExt5 (toExt5 a ^ n)⟩
instance : Inv EF := ⟨fun a => ofExt5 (toExt5 a)⁻¹⟩

instance : CommRing EF :=
  toExt5_injective.commRing toExt5 toExt5_zero toExt5_one toExt5_add toExt5_mul toExt5_neg
    toExt5_sub (fun _ _ => toExt5_ofExt5 _) (fun _ _ => toExt5_ofExt5 _)
    (fun _ _ => toExt5_ofExt5 _) (fun _ => toExt5_ofExt5 _) (fun _ => toExt5_ofExt5 _)

/-- The coefficients kept: a ring isomorphism. -/
def ringEquivExt5 : EF ≃+* KoalaBear.Ext5 :=
  { equivExt5 with map_mul' := toExt5_mul, map_add' := toExt5_add }

theorem toExt5_inv (a : EF) : toExt5 a⁻¹ = (toExt5 a)⁻¹ := toExt5_ofExt5 _

instance : Nontrivial EF :=
  ⟨0, 1, fun h => zero_ne_one (α := KoalaBear.Ext5) (by rw [← toExt5_zero, ← toExt5_one, h])⟩

theorem EF_mul_inv_cancel (a : EF) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  apply toExt5_injective
  rw [toExt5_mul, toExt5_inv, toExt5_one]
  have h : toExt5 a ≠ 0 := fun h => ha (toExt5_injective (h.trans toExt5_zero.symm))
  exact Ext.mul_inv_cancel' h

theorem EF_inv_zero : (0 : EF)⁻¹ = 0 := by
  apply toExt5_injective
  rw [toExt5_inv, toExt5_zero]
  exact Ext.inv_zero'

instance : Field EF where
  mul_inv_cancel := EF_mul_inv_cancel
  inv_zero := EF_inv_zero
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance instFintypeEF : Fintype EF := Fintype.ofEquiv _ equivExt5.symm

/-- The extension has `P^5` elements. -/
theorem card_EF : Fintype.card EF = P ^ 5 := by
  rw [Fintype.card_congr equivExt5, KoalaBear.card_ext5, P_eq_fieldSize]

/- The enumeration of the `P^5` elements must never be unfolded. -/
attribute [irreducible] instFintypeEF

/-- The statement's `EF.pow` is the field's power. -/
theorem EF_pow_eq (a : EF) (n : Nat) : a.pow n = a ^ n := by
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    unfold EF.pow
    split
    · next h => subst h; exact (pow_zero a).symm
    · next h =>
      have hlt : n / 2 < n := by omega
      simp only [ih _ hlt]
      split
      · next hodd =>
        rw [← pow_two, ← pow_mul, ← pow_succ']
        congr 1; omega
      · next heven =>
        rw [← pow_two, ← pow_mul]
        congr 1; omega

/-- The statement's `EF.inv` is the field's inverse. -/
theorem EF_inv_eq (a : EF) : a.inv = a⁻¹ := by
  unfold EF.inv
  rw [EF_pow_eq]
  by_cases h : a = 0
  · subst h; simp [P]
  · have hcard : a ^ (P ^ 5 - 1) = 1 := by
      rw [← card_EF]; exact FiniteField.pow_card_sub_one_eq_one a h
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ]
    exact hcard

/-! ## The base field in the extension -/

theorem ofBase_zero : EF.ofBase 0 = 0 := rfl
theorem ofBase_one : EF.ofBase 1 = 1 := rfl

theorem toExt5_ofBase (a : F) : toExt5 (EF.ofBase a) = Ext.ofBase a := by
  apply Ext.ext; intro i; fin_cases i <;> rfl

/-- A base-field element in the extension: a ring homomorphism. -/
def ofBaseHom : F →+* EF where
  toFun := EF.ofBase
  map_one' := rfl
  map_zero' := rfl
  map_mul' a b := toExt5_injective (by
    rw [toExt5_mul, toExt5_ofBase, toExt5_ofBase, toExt5_ofBase]
    exact (Ext.ofBaseRingHom KoalaBear.ext5Params).map_mul a b)
  map_add' a b := toExt5_injective (by
    rw [toExt5_add, toExt5_ofBase, toExt5_ofBase, toExt5_ofBase]
    exact (Ext.ofBaseRingHom KoalaBear.ext5Params).map_add a b)

theorem ofBaseHom_apply (a : F) : ofBaseHom a = EF.ofBase a := rfl

end LeanVM
