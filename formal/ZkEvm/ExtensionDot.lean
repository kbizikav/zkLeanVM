module

public import ZkEvm.Dot
public import ZkEvm.DotLanes
public import ZkLeanVM.ExtField

@[expose] public section

/-! The optimized verifier's extension row is an inner product in the field. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

/-- Five digits of 51 bits. -/
def row51 (a0 a1 a2 a3 a4 : ℕ) : ℕ :=
  a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204

theorem or_add' (a b k : ℕ) (ha : a < 2 ^ k) (hb : 2 ^ k ∣ b) : a ||| b = a + b := by
  obtain ⟨c, rfl⟩ := hb
  rw [Nat.mul_comm]
  exact or_add a c k ha

theorem or4 {a b c d e : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hd : d < 2 ^ 32) :
    a ||| (b * 2 ^ 51 ||| (c * 2 ^ 102 ||| (d * 2 ^ 153 ||| e * 2 ^ 204))) = row51 a b c d e := by
  rw [or_add' (d * 2 ^ 153) (e * 2 ^ 204) 204 (by omega) (by omega),
    or_add' (c * 2 ^ 102) _ 153 (by omega) (by omega),
    or_add' (b * 2 ^ 51) _ 102 (by omega) (by omega), or_add' a _ 51 (by omega) (by omega)]
  unfold row51
  omega

/-- A word's coefficients moved from 32 bits each at its top to 51 bits each. -/
theorem rowU_toNat (v : Word) : (rowU v).toNat =
    row51 (v.toNat / 2 ^ 224) (v.toNat / 2 ^ 192 % 2 ^ 32) (v.toNat / 2 ^ 160 % 2 ^ 32)
      (v.toNat / 2 ^ 128 % 2 ^ 32) (v.toNat / 2 ^ 96 % 2 ^ 32) := by
  have hv := v.isLt
  have e1 : (9671406554665233583964160#256 : Word).toNat = (2 ^ 32 - 1) * 2 ^ 51 := by decide
  have e2 : (21778071477869459260743057269646352711680#256 : Word).toNat =
      (2 ^ 32 - 1) * 2 ^ 102 := by decide
  have e3 : (49039857296290461925819425820343606120203690818813296640#256 : Word).toNat =
      (2 ^ 32 - 1) * 2 ^ 153 := by decide
  have e4 : (110427941522938011890812249387761013761759141914370936982075702215966720#256 :
      Word).toNat = (2 ^ 32 - 1) * 2 ^ 204 := by decide
  have d1 : v.toNat / 2 ^ 141 / 2 ^ 51 % 2 ^ 32 = v.toNat / 2 ^ 192 % 2 ^ 32 := by omega
  have d2 : v.toNat / 2 ^ 58 / 2 ^ 102 % 2 ^ 32 = v.toNat / 2 ^ 160 % 2 ^ 32 := by omega
  have d3 : v.toNat * 2 ^ 25 % 2 ^ 256 / 2 ^ 153 % 2 ^ 32 = v.toNat / 2 ^ 128 % 2 ^ 32 := by
    omega
  have d4 : v.toNat * 2 ^ 108 % 2 ^ 256 / 2 ^ 204 % 2 ^ 32 = v.toNat / 2 ^ 96 % 2 ^ 32 := by
    rw [show (2 : ℕ) ^ 256 = 2 ^ 148 * 2 ^ 108 from by norm_num, Nat.mul_mod_mul_right,
      show (2 : ℕ) ^ 204 = 2 ^ 108 * 2 ^ 96 from by norm_num, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by norm_num)]
    omega
  unfold rowU
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_and,
    BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and, e1, e2, e3, e4, and_field,
    and_field, and_field, and_field, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, d1, d2, d3, d4]
  exact or4 (by omega) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num))

theorem row51_nest (a b c d e : ℕ) :
    row51 a b c d e = a + 2 ^ 51 * (b + 2 ^ 51 * (c + 2 ^ 51 * (d + 2 ^ 51 * e))) := by
  unfold row51; ring

theorem mask_nest : 1684970955688207591599700103426228201667193062345075404698130907135 =
    65535 + 2 ^ 51 * (65535 + 2 ^ 51 * (65535 + 2 ^ 51 * (65535 + 2 ^ 51 * 65535))) := by
  norm_num

/-- The low sixteen bits of a digit of 51, and the rest. -/
theorem and51 (a r m : ℕ) (ha : a < 2 ^ 51) :
    (a + 2 ^ 51 * r) &&& (65535 + 2 ^ 51 * m) = a % 2 ^ 16 + 2 ^ 51 * (r &&& m) := by
  rw [and_split 51, show (a + 2 ^ 51 * r) % 2 ^ 51 = a from by omega,
    show (65535 + 2 ^ 51 * m) % 2 ^ 51 = 65535 from by omega,
    show (a + 2 ^ 51 * r) / 2 ^ 51 = r from by omega,
    show (65535 + 2 ^ 51 * m) / 2 ^ 51 = m from by omega,
    show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The same of a digit's high half. -/
theorem and51' (a r m : ℕ) (ha : a < 2 ^ 32) :
    (a + 2 ^ 51 * r) / 2 ^ 16 &&& (65535 + 2 ^ 51 * m) = a / 2 ^ 16 + 2 ^ 51 * (r / 2 ^ 16 &&& m) := by
  rw [and_split 51, show (65535 + 2 ^ 51 * m) % 2 ^ 51 = 65535 from by omega,
    show (65535 + 2 ^ 51 * m) / 2 ^ 51 = m from by omega,
    show (a + 2 ^ 51 * r) / 2 ^ 16 / 2 ^ 51 = r / 2 ^ 16 from by omega,
    show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (a + 2 ^ 51 * r) / 2 ^ 16 % 2 ^ 51 % 2 ^ 16 = a / 2 ^ 16 from by omega]

theorem mask51_lo {a b c d e : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hd : d < 2 ^ 32) :
    row51 a b c d e &&& 1684970955688207591599700103426228201667193062345075404698130907135 =
      row51 (a % 2 ^ 16) (b % 2 ^ 16) (c % 2 ^ 16) (d % 2 ^ 16) (e % 2 ^ 16) := by
  rw [row51_nest, row51_nest, mask_nest, and51 _ _ _ (by omega), and51 _ _ _ (by omega),
    and51 _ _ _ (by omega), and51 _ _ _ (by omega), show (65535 : ℕ) = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem mask51_hi {a b c d e : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hd : d < 2 ^ 32) (he : e < 2 ^ 32) :
    row51 a b c d e / 2 ^ 16 &&&
        1684970955688207591599700103426228201667193062345075404698130907135 =
      row51 (a / 2 ^ 16) (b / 2 ^ 16) (c / 2 ^ 16) (d / 2 ^ 16) (e / 2 ^ 16) := by
  rw [row51_nest, row51_nest, mask_nest, and51' _ _ _ ha, and51' _ _ _ hb, and51' _ _ _ hc,
    and51' _ _ _ hd, show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega)]

/-- A word's `i`-th coefficient: 32 bits, from its top. -/
def ln (v : Word) (i : ℕ) : ℕ := v.toNat / 2 ^ (224 - 32 * i) % 2 ^ 32

theorem ln_lt (v : Word) (i : ℕ) : ln v i < 2 ^ 32 := Nat.mod_lt _ (by norm_num)

theorem rowU_ln (v : Word) :
    (rowU v).toNat = row51 (ln v 0) (ln v 1) (ln v 2) (ln v 3) (ln v 4) := by
  have hv := v.isLt
  rw [rowU_toNat, ← Nat.mod_eq_of_lt (show v.toNat / 2 ^ 224 < 2 ^ 32 by omega)]
  rfl

/-- The low halves of a word's coefficients, 51 bits apart. -/
theorem rowLo_toNat (v : Word) : (rowLo v).toNat =
    row51 (ln v 0 % 2 ^ 16) (ln v 1 % 2 ^ 16) (ln v 2 % 2 ^ 16) (ln v 3 % 2 ^ 16)
      (ln v 4 % 2 ^ 16) := by
  unfold rowLo
  rw [BitVec.toNat_and, rowU_ln]
  exact mask51_lo (ln_lt v 0) (ln_lt v 1) (ln_lt v 2) (ln_lt v 3)

/-- The high halves of a word's coefficients, 51 bits apart. -/
theorem rowHi_toNat (v : Word) : (rowHi v).toNat =
    row51 (ln v 0 / 2 ^ 16) (ln v 1 / 2 ^ 16) (ln v 2 / 2 ^ 16) (ln v 3 / 2 ^ 16)
      (ln v 4 / 2 ^ 16) := by
  unfold rowHi
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rowU_ln]
  exact mask51_hi (ln_lt v 0) (ln_lt v 1) (ln_lt v 2) (ln_lt v 3) (ln_lt v 4)

/-! ### The sums by the modulus -/

/-- The modulus `2^255 + 2^102 - 1`: with `X = 2^51`, it is `X^5 + X^2 - 1`. -/
abbrev NN : ℕ := 57896044618658097711785492504343953926634992337890884420641709609943377641471

theorem amN_toNat (c x y : Word) :
    (amN c x y).toNat = (c.toNat + x.toNat * y.toNat % NN) % NN := by
  show (BitVec.ofNat 256 ((c.toNat + (BitVec.ofNat 256 (x.toNat * y.toNat % NN)).toNat) % NN)).toNat
    = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt (x.toNat * y.toNat) (by norm_num : 0 < NN))
      (by norm_num)),
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num : 0 < NN)) (by norm_num))]

theorem accN_toNat (x y : ℕ → Word) (n : ℕ) :
    (accN x y n).toNat = (∑ j ∈ Finset.range n, (x j).toNat * (y j).toNat) % NN := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (amN (accN x y n) (x n) (y n)).toNat = _
    rw [amN_toNat, ih, Finset.sum_range_succ, Nat.add_mod _ ((x n).toNat * (y n).toNat) NN]

theorem addB_toNat (a : Word) : (addB a).toNat = (a.toNat + 113078212145816647310144923141015196444472885694415998171182047553749254144) % NN := by
  show (BitVec.ofNat 256 ((a.toNat + 113078212145816647310144923141015196444472885694415998171182047553749254144) % NN)).toNat = _
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num : 0 < NN)) (by norm_num))]

/-! ### The product of two elements, by coefficients -/

section quintic
variable {A : Type} [CommRing A]

/-- The product of two polynomials of degree four modulo `X^5 + X^2 - 1`, by coefficients. -/
def quin (x y : ℕ → A) : ℕ → A
  | 0 => x 0 * y 0 + (x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1) - x 4 * y 4
  | 1 => x 0 * y 1 + x 1 * y 0 + (x 2 * y 4 + x 3 * y 3 + x 4 * y 2)
  | 2 => x 0 * y 2 + x 1 * y 1 + x 2 * y 0 - (x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1) +
      (x 3 * y 4 + x 4 * y 3) + x 4 * y 4
  | 3 => x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 - (x 2 * y 4 + x 3 * y 3 + x 4 * y 2) +
      x 4 * y 4
  | 4 => x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0 - (x 3 * y 4 + x 4 * y 3)
  | _ => 0

/-- A polynomial of degree four at a point. -/
def ev (X : A) (x : ℕ → A) : A := x 0 + x 1 * X + x 2 * X ^ 2 + x 3 * X ^ 3 + x 4 * X ^ 4

/-- What the product leaves over `X^5 + X^2 - 1`. -/
def quo (X : A) (x y : ℕ → A) : A :=
  (x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1) + (x 2 * y 4 + x 3 * y 3 + x 4 * y 2) * X +
    (x 3 * y 4 + x 4 * y 3) * X ^ 2 + x 4 * y 4 * (X ^ 3 - 1)

theorem quin_ev (X : A) (x y : ℕ → A) :
    ev X x * ev X y = ev X (quin x y) + quo X x y * (X ^ 5 + X ^ 2 - 1) := by
  simp only [ev, quin, quo]; ring

/-- The product from the products of the low halves, of the high halves, and of their sums. -/
theorem quin_split (c : A) (xl xh yl yh : ℕ → A) (k : ℕ) :
    quin (fun i => xl i + c * xh i) (fun i => yl i + c * yh i) k =
      quin xl yl k + c * (quin (fun i => xl i + xh i) (fun i => yl i + yh i) k - quin xl yl k -
        quin xh yh k) + c ^ 2 * quin xh yh k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp only [quin]; ring
  | k + 5 => simp only [quin]; ring

end quintic

theorem quin_cast (x y : ℕ → ℤ) (k : ℕ) :
    ((quin x y k : ℤ) : F) = quin (fun i => (x i : F)) (fun i => (y i : F)) k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp only [quin]; push_cast; ring
  | k + 5 => simp only [quin]; push_cast

/-- Digits of seventeen bits: a coefficient of the product is within `2^38`. -/
theorem quin_bd {x y : ℕ → ℤ} (hx : ∀ i, i < 5 → 0 ≤ x i ∧ x i < 2 ^ 17)
    (hy : ∀ i, i < 5 → 0 ≤ y i ∧ y i < 2 ^ 17) (k : ℕ) :
    -(2 ^ 38) ≤ quin x y k ∧ quin x y k ≤ 2 ^ 38 := by
  have p : ∀ i j, i < 5 → j < 5 → 0 ≤ x i * y j ∧ x i * y j ≤ 2 ^ 34 := fun i j hi hj =>
    ⟨mul_nonneg (hx i hi).1 (hy j hj).1,
      (mul_le_mul (hx i hi).2.le (hy j hj).2.le (hy j hj).1 (by norm_num)).trans (by norm_num)⟩
  have h00 := p 0 0 (by norm_num) (by norm_num)
  have h01 := p 0 1 (by norm_num) (by norm_num)
  have h02 := p 0 2 (by norm_num) (by norm_num)
  have h03 := p 0 3 (by norm_num) (by norm_num)
  have h04 := p 0 4 (by norm_num) (by norm_num)
  have h10 := p 1 0 (by norm_num) (by norm_num)
  have h11 := p 1 1 (by norm_num) (by norm_num)
  have h12 := p 1 2 (by norm_num) (by norm_num)
  have h13 := p 1 3 (by norm_num) (by norm_num)
  have h14 := p 1 4 (by norm_num) (by norm_num)
  have h20 := p 2 0 (by norm_num) (by norm_num)
  have h21 := p 2 1 (by norm_num) (by norm_num)
  have h22 := p 2 2 (by norm_num) (by norm_num)
  have h23 := p 2 3 (by norm_num) (by norm_num)
  have h24 := p 2 4 (by norm_num) (by norm_num)
  have h30 := p 3 0 (by norm_num) (by norm_num)
  have h31 := p 3 1 (by norm_num) (by norm_num)
  have h32 := p 3 2 (by norm_num) (by norm_num)
  have h33 := p 3 3 (by norm_num) (by norm_num)
  have h34 := p 3 4 (by norm_num) (by norm_num)
  have h40 := p 4 0 (by norm_num) (by norm_num)
  have h41 := p 4 1 (by norm_num) (by norm_num)
  have h42 := p 4 2 (by norm_num) (by norm_num)
  have h43 := p 4 3 (by norm_num) (by norm_num)
  have h44 := p 4 4 (by norm_num) (by norm_num)
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp only [quin]; constructor <;> omega
  | k + 5 => simp only [quin]; constructor <;> norm_num

/-! ### The digits of a sum of sixteen products -/

/-- Five digits of 51 bits, by a function of the place. -/
def rowOf (a : ℕ → ℕ) : ℕ := row51 (a 0) (a 1) (a 2) (a 3) (a 4)

theorem rowOf_cast (a : ℕ → ℕ) : ((rowOf a : ℕ) : ℤ) = ev (2 ^ 51) (fun i => (a i : ℤ)) := by
  unfold rowOf row51 ev; push_cast; ring

theorem sum_bd (f : ℕ → ℤ) (B : ℤ) (h : ∀ j, j < 16 → -B ≤ f j ∧ f j ≤ B) :
    -(16 * B) ≤ ∑ j ∈ Finset.range 16, f j ∧ ∑ j ∈ Finset.range 16, f j ≤ 16 * B := by
  have h1 : ∑ j ∈ Finset.range 16, f j ≤ ∑ _j ∈ Finset.range 16, B :=
    Finset.sum_le_sum fun j hj => (h j (Finset.mem_range.mp hj)).2
  have h2 : ∑ _j ∈ Finset.range 16, (-B) ≤ ∑ j ∈ Finset.range 16, f j :=
    Finset.sum_le_sum fun j hj => (h j (Finset.mem_range.mp hj)).1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith

/-- Sixteen products of numbers with digits of seventeen bits, summed by the modulus with the
constant: the digits of the result are the coefficients of the sum of the products modulo
`X^5 + X^2 - 1`, each with `2^42` added, and they do not carry. -/
theorem acc_digits {x y : ℕ → ℕ → ℕ} (hx : ∀ j i, j < 16 → i < 5 → x j i < 2 ^ 17)
    (hy : ∀ j i, j < 16 → i < 5 → y j i < 2 ^ 17) :
    ∃ L : ℕ → ℕ, (∑ j ∈ Finset.range 16, rowOf (x j) * rowOf (y j) + 113078212145816647310144923141015196444472885694415998171182047553749254144) % NN = rowOf L ∧
      ∀ k, L k < 2 ^ 51 ∧ (L k : ℤ) = ∑ j ∈ Finset.range 16,
        quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k + 2 ^ 42 := by
  have hRb : ∀ k, -(2 ^ 42) ≤ ∑ j ∈ Finset.range 16,
      quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k ∧ ∑ j ∈ Finset.range 16,
      quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k ≤ 2 ^ 42 := fun k => by
    have h := sum_bd (fun j => quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k) (2 ^ 38)
      (fun j hj => quin_bd (fun i hi => ⟨Int.natCast_nonneg _, by exact_mod_cast hx j i hj hi⟩)
        (fun i hi => ⟨Int.natCast_nonneg _, by exact_mod_cast hy j i hj hi⟩) k)
    norm_num at h ⊢
    exact h
  have e1 : ∀ k, (((∑ j ∈ Finset.range 16,
      quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k + 2 ^ 42).toNat : ℕ) : ℤ) =
      ∑ j ∈ Finset.range 16, quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k + 2 ^ 42 :=
    fun k => Int.toNat_of_nonneg (by linarith [(hRb k).1])
  refine ⟨fun k => (∑ j ∈ Finset.range 16,
    quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k + 2 ^ 42).toNat, ?_, fun k => ⟨?_, e1 k⟩⟩
  · apply Int.natCast_inj.mp
    rw [Int.natCast_mod, rowOf_cast, Nat.cast_add, Nat.cast_sum]
    simp only [Nat.cast_mul, rowOf_cast, quin_ev, e1]
    have e2 : ∑ j ∈ Finset.range 16, (ev (2 ^ 51) (quin (fun i => (x j i : ℤ))
        (fun i => (y j i : ℤ))) + quo (2 ^ 51) (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) *
        ((2 ^ 51) ^ 5 + (2 ^ 51) ^ 2 - 1)) + ((113078212145816647310144923141015196444472885694415998171182047553749254144 : ℕ) : ℤ) =
        ev (2 ^ 51) (fun k => ∑ j ∈ Finset.range 16,
          quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k + 2 ^ 42) +
        (∑ j ∈ Finset.range 16, quo (2 ^ 51) (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ))) *
          ((NN : ℕ) : ℤ) := by
      simp only [ev, Finset.sum_add_distrib, ← Finset.sum_mul]
      norm_num
      ring
    rw [e2, Int.add_mul_emod_self_right]
    have b0 := hRb 0
    have b1 := hRb 1
    have b2 := hRb 2
    have b3 := hRb 3
    have b4 := hRb 4
    refine Int.emod_eq_of_lt ?_ ?_
    · simp only [ev]; norm_num; omega
    · simp only [ev]; norm_num; omega
  · have b := hRb k
    have e := e1 k
    beta_reduce
    omega

/-! ### The word returned, from the digits -/

theorem dig0 (w : Word) : (w &&& 2251799813685247#256).toNat = w.toNat / 2 ^ 0 % 2 ^ 51 := by
  rw [BitVec.toNat_and, pow_zero, Nat.div_one]
  exact Nat.and_two_pow_sub_one_eq_mod _ 51

theorem digK (w : Word) (n : ℕ) : (w >>> n &&& 2251799813685247#256).toNat = w.toNat / 2 ^ n % 2 ^ 51 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 51

theorem digS (w : Word) (n : ℕ) :
    (w >>> n &&& 147573952589676347392#256).toNat = w.toNat / 2 ^ (n + 16) % 2 ^ 51 * 2 ^ 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (147573952589676347392#256 : Word).toNat = (2 ^ 51 - 1) * 2 ^ 16 from by decide, and_field,
    Nat.div_div_eq_div_mul, ← pow_add]

theorem digH (w : Word) (n : ℕ) :
    (w >>> n &&& 9671406556917029102682112#256).toNat = w.toNat / 2 ^ (n + 32) % 2 ^ 51 * 2 ^ 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (9671406556917029102682112#256 : Word).toNat = (2 ^ 51 - 1) * 2 ^ 32 from by decide, and_field,
    Nat.div_div_eq_div_mul, ← pow_add]

theorem digS0 (w : Word) : (w <<< 16 &&& 147573952589676347392#256).toNat = w.toNat / 2 ^ 0 % 2 ^ 51 * 2 ^ 16 := by
  rw [BitVec.toNat_and, show (147573952589676347392#256 : Word).toNat = (2 ^ 51 - 1) * 2 ^ 16 from by decide,
    and_field, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (2 : ℕ) ^ 256 = 2 ^ 240 * 2 ^ 16 from by norm_num, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by norm_num), pow_zero, Nat.div_one]
  congr 1
  omega

theorem digH0 (w : Word) : (w <<< 32 &&& 9671406556917029102682112#256).toNat = w.toNat / 2 ^ 0 % 2 ^ 51 * 2 ^ 32 := by
  rw [BitVec.toNat_and, show (9671406556917029102682112#256 : Word).toNat = (2 ^ 51 - 1) * 2 ^ 32 from by decide,
    and_field, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (2 : ℕ) ^ 256 = 2 ^ 224 * 2 ^ 32 from by norm_num, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by norm_num), pow_zero, Nat.div_one]
  congr 1
  omega

/-- One coefficient: the low product, the middle one less the two others, and the high one, with
the constant that keeps the difference above zero. -/
theorem coefW {lk st ht hd : Word} {L S H : ℕ} (e1 : lk.toNat = L) (e2 : st.toNat = S * 2 ^ 16)
    (e3 : ht.toNat = H * 2 ^ 32) (e4 : hd.toNat = H) (hL : L < 2 ^ 51) (hS : S < 2 ^ 51)
    (hH : H < 2 ^ 51) :
    ((lk + st + ht - (lk + hd) <<< 16 + 39304577376579862301281091584#256) % 2130706433#256).toNat =
      (L + S * 2 ^ 16 + H * 2 ^ 32 + 39304577376579862301281091584 - (L + H) * 2 ^ 16) % 2130706433 := by
  have ey : ((lk + hd) <<< 16).toNat = (L + H) * 2 ^ 16 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, add_toNat e1 e4 (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have ex : (lk + st + ht + 39304577376579862301281091584#256).toNat =
      L + S * 2 ^ 16 + H * 2 ^ 32 + 39304577376579862301281091584 :=
    add_toNat (add_toNat (add_toNat e1 e2 (by omega)) e3 (by omega)) (by decide) (by omega)
  rw [toNat_modP, sub_add_swap, sub_toNat (D := L + S * 2 ^ 16 + H * 2 ^ 32 +
    39304577376579862301281091584 - (L + H) * 2 ^ 16) ex ey (by omega)]

theorem rowOf_digits {n : ℕ} {L : ℕ → ℕ} (h : n = rowOf L) (hL : ∀ k, L k < 2 ^ 51) :
    n / 2 ^ 0 % 2 ^ 51 = L 0 ∧ n / 2 ^ 51 % 2 ^ 51 = L 1 ∧ n / 2 ^ 102 % 2 ^ 51 = L 2 ∧
      n / 2 ^ 153 % 2 ^ 51 = L 3 ∧ n / 2 ^ 204 % 2 ^ 51 = L 4 := by
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have h3 := hL 3
  have h4 := hL 4
  have s1 : ∀ a r : ℕ, a < 2 ^ 51 → (a + 2 ^ 51 * r) % 2 ^ 51 = a ∧ (a + 2 ^ 51 * r) / 2 ^ 51 = r :=
    fun a r ha => by omega
  subst h
  unfold rowOf
  rw [row51_nest]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_zero, Nat.div_one]; exact (s1 _ _ h0).1
  · rw [(s1 _ _ h0).2]; exact (s1 _ _ h1).1
  · rw [show (2 : ℕ) ^ 102 = 2 ^ 51 * 2 ^ 51 from by norm_num, ← Nat.div_div_eq_div_mul,
      (s1 _ _ h0).2, (s1 _ _ h1).2]
    exact (s1 _ _ h2).1
  · rw [show (2 : ℕ) ^ 153 = 2 ^ 51 * 2 ^ 51 * 2 ^ 51 from by norm_num,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, (s1 _ _ h0).2, (s1 _ _ h1).2,
      (s1 _ _ h2).2]
    exact (s1 _ _ h3).1
  · rw [show (2 : ℕ) ^ 204 = 2 ^ 51 * 2 ^ 51 * 2 ^ 51 * 2 ^ 51 from by norm_num,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      (s1 _ _ h0).2, (s1 _ _ h1).2, (s1 _ _ h2).2, (s1 _ _ h3).2]
    exact Nat.mod_eq_of_lt h4

theorem or_regroup' (a b c d e : Word) :
    a ||| (b ||| (c ||| (d ||| e))) = a ||| b ||| (c ||| d) ||| e := by
  simp only [BitVec.or_assoc]

/-- The word returned, from the digits of the three sums. -/
theorem extOut_toNat {l h s : Word} {L H S : ℕ → ℕ} (hl : l.toNat = rowOf L)
    (hh : h.toNat = rowOf H) (hs : s.toNat = rowOf S) (hL : ∀ k, L k < 2 ^ 51)
    (hH : ∀ k, H k < 2 ^ 51) (hS : ∀ k, S k < 2 ^ 51) :
    (extOut l h s).toNat = lanes5
      ((L 0 + S 0 * 2 ^ 16 + H 0 * 2 ^ 32 + 39304577376579862301281091584 - (L 0 + H 0) * 2 ^ 16) % 2130706433)
      ((L 1 + S 1 * 2 ^ 16 + H 1 * 2 ^ 32 + 39304577376579862301281091584 - (L 1 + H 1) * 2 ^ 16) % 2130706433)
      ((L 2 + S 2 * 2 ^ 16 + H 2 * 2 ^ 32 + 39304577376579862301281091584 - (L 2 + H 2) * 2 ^ 16) % 2130706433)
      ((L 3 + S 3 * 2 ^ 16 + H 3 * 2 ^ 32 + 39304577376579862301281091584 - (L 3 + H 3) * 2 ^ 16) % 2130706433)
      ((L 4 + S 4 * 2 ^ 16 + H 4 * 2 ^ 32 + 39304577376579862301281091584 - (L 4 + H 4) * 2 ^ 16) % 2130706433) := by
  obtain ⟨l0, l1, l2, l3, l4⟩ := rowOf_digits hl hL
  obtain ⟨h0, h1, h2, h3, h4⟩ := rowOf_digits hh hH
  obtain ⟨s0, s1, s2, s3, s4⟩ := rowOf_digits hs hS
  unfold extOut
  rw [or_regroup']
  refine assemble ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact coefW ((dig0 l).trans l0) ((digS0 s).trans (congrArg (· * 2 ^ 16) s0))
      ((digH0 h).trans (congrArg (· * 2 ^ 32) h0)) ((dig0 h).trans h0) (hL 0) (hS 0) (hH 0)
  · exact coefW ((digK l 51).trans l1) ((digS s 35).trans (congrArg (· * 2 ^ 16) s1))
      ((digH h 19).trans (congrArg (· * 2 ^ 32) h1)) ((digK h 51).trans h1) (hL 1) (hS 1) (hH 1)
  · exact coefW ((digK l 102).trans l2) ((digS s 86).trans (congrArg (· * 2 ^ 16) s2))
      ((digH h 70).trans (congrArg (· * 2 ^ 32) h2)) ((digK h 102).trans h2) (hL 2) (hS 2) (hH 2)
  · exact coefW ((digK l 153).trans l3) ((digS s 137).trans (congrArg (· * 2 ^ 16) s3))
      ((digH h 121).trans (congrArg (· * 2 ^ 32) h3)) ((digK h 153).trans h3) (hL 3) (hS 3) (hH 3)
  · exact coefW ((digK l 204).trans l4) ((digS s 188).trans (congrArg (· * 2 ^ 16) s4))
      ((digH h 172).trans (congrArg (· * 2 ^ 32) h4)) ((digK h 204).trans h4) (hL 4) (hS 4) (hH 4)

/-! ### The word returned is the row's inner product with the weights -/

/-- A word's coefficients as an extension element, each taken modulo the prime. -/
def laneEF (v : Word) : EF :=
  ⟨((ln v 0 : ℕ) : F), ((ln v 1 : ℕ) : F), ((ln v 2 : ℕ) : F), ((ln v 3 : ℕ) : F),
    ((ln v 4 : ℕ) : F)⟩

/-- An extension element's coefficients, by place. -/
def cf (a : EF) : ℕ → F
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3
  | 4 => a.c4
  | _ => 0

theorem cf_mul (a b : EF) (k : ℕ) : cf (a * b) k = quin (cf a) (cf b) k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k + 5 => rfl

theorem cf_sum (f : ℕ → EF) (n k : ℕ) :
    cf (∑ j ∈ Finset.range n, f j) k = ∑ j ∈ Finset.range n, cf (f j) k := by
  match k with
  | 0 => exact sum_c0 f n
  | 1 => exact sum_c1 f n
  | 2 => exact sum_c2 f n
  | 3 => exact sum_c3 f n
  | 4 => exact sum_c4 f n
  | k + 5 => exact Finset.sum_const_zero.symm

theorem quin_congr {A : Type} [CommRing A] {x x' y y' : ℕ → A} (hx : ∀ i, i < 5 → x i = x' i)
    (hy : ∀ i, i < 5 → y i = y' i) (k : ℕ) : quin x y k = quin x' y' k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp only [quin, hx 0 (by norm_num), hx 1 (by norm_num), hx 2 (by norm_num), hx 3 (by norm_num), hx 4 (by norm_num), hy 0 (by norm_num), hy 1 (by norm_num), hy 2 (by norm_num), hy 3 (by norm_num), hy 4 (by norm_num)]
  | k + 5 => rfl

theorem ln_packed (e : EF) (i : ℕ) (hi : i < 5) : ((ln (packed e) i : ℕ) : F) = cf e i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := lanes_read (packed_lanes e) (lt32 _) (lt32 _) (lt32 _) (lt32 _)
  have hv := (packed e).isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h0
  rw [toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1 h2 h3 h4
  match i with
  | 0 =>
    show (((packed e).toNat / 2 ^ 224 % 2 ^ 32 : ℕ) : F) = e.c0
    rw [Nat.mod_eq_of_lt (by omega), h0, cast_val]
  | 1 => show (((packed e).toNat / 2 ^ 192 % 2 ^ 32 : ℕ) : F) = e.c1; rw [h1, cast_val]
  | 2 => show (((packed e).toNat / 2 ^ 160 % 2 ^ 32 : ℕ) : F) = e.c2; rw [h2, cast_val]
  | 3 => show (((packed e).toNat / 2 ^ 128 % 2 ^ 32 : ℕ) : F) = e.c3; rw [h3, cast_val]
  | 4 => show (((packed e).toNat / 2 ^ 96 % 2 ^ 32 : ℕ) : F) = e.c4; rw [h4, cast_val]

theorem cf_lane (v : Word) (i : ℕ) (hi : i < 5) : cf (laneEF v) i = ((ln v i : ℕ) : F) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

/-- The constants cancel: `2^42 (1 - 2^16 + 2^32)` and the last one sum to a multiple of the
prime. -/
theorem castBias : ((39304596265757567801756745728 : ℕ) : F) = 0 := by
  have h : (39304596265757567801756745728 : ℕ) = P * 18446744073709551616 := by norm_num [P]
  have hp : ((P : ℕ) : F) = 0 := ZMod.natCast_self P
  rw [h, Nat.cast_mul, hp, zero_mul]

theorem coef_final {L H S : ℕ} {lo hi mix : ℤ} (hL : (L : ℤ) = lo + 2 ^ 42)
    (hH : (H : ℤ) = hi + 2 ^ 42) (hS : (S : ℤ) = mix + 2 ^ 42) (bL : L < 2 ^ 51)
    (bH : H < 2 ^ 51) :
    ((L + S * 2 ^ 16 + H * 2 ^ 32 + 39304577376579862301281091584 - (L + H) * 2 ^ 16 : ℕ) : F) =
      (lo : F) + 2 ^ 16 * ((mix : F) - lo - hi) + (2 ^ 16) ^ 2 * (hi : F) := by
  have hZ : ((L + S * 2 ^ 16 + H * 2 ^ 32 + 39304577376579862301281091584 - (L + H) * 2 ^ 16 : ℕ) : ℤ) =
      lo + 2 ^ 16 * (mix - lo - hi) + (2 ^ 16) ^ 2 * hi +
        ((39304596265757567801756745728 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [hL, hH, hS]
    ring
  have hF := congrArg (Int.cast : ℤ → F) hZ
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast, castBias, add_zero] at hF
  exact hF

theorem rowMix_toNat (v : Word) : (rowLo v + rowHi v).toNat =
    rowOf (fun i => ln v i % 2 ^ 16 + ln v i / 2 ^ 16) := by
  have h0 := ln_lt v 0
  have h1 := ln_lt v 1
  have h2 := ln_lt v 2
  have h3 := ln_lt v 3
  have h4 := ln_lt v 4
  refine (add_toNat (rowLo_toNat v) (rowHi_toNat v) ?_).trans ?_
  · unfold row51; omega
  · unfold rowOf row51; ring

theorem cast_split (n : ℕ) :
    ((n : ℕ) : F) = ((n % 2 ^ 16 : ℕ) : F) + 2 ^ 16 * ((n / 2 ^ 16 : ℕ) : F) := by
  have h := congrArg (Nat.cast : ℕ → F) (Nat.mod_add_div n (2 ^ 16))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.symm

/-- A coefficient of the word returned is that of the sum of the sixteen products. -/
theorem ext_coef {v : ℕ → Word} {w : ℕ → EF} {L H S : ℕ → ℕ}
    (hL : ∀ k, L k < 2 ^ 51 ∧ (L k : ℤ) = ∑ j ∈ Finset.range 16,
      quin (fun i => ((ln (v j) i % 2 ^ 16 : ℕ) : ℤ)) (fun i => ((ln (packed (w j)) i % 2 ^ 16 : ℕ) : ℤ)) k + 2 ^ 42)
    (hH : ∀ k, H k < 2 ^ 51 ∧ (H k : ℤ) = ∑ j ∈ Finset.range 16,
      quin (fun i => ((ln (v j) i / 2 ^ 16 : ℕ) : ℤ)) (fun i => ((ln (packed (w j)) i / 2 ^ 16 : ℕ) : ℤ)) k + 2 ^ 42)
    (hS : ∀ k, S k < 2 ^ 51 ∧ (S k : ℤ) = ∑ j ∈ Finset.range 16,
      quin (fun i => ((ln (v j) i % 2 ^ 16 + ln (v j) i / 2 ^ 16 : ℕ) : ℤ))
        (fun i => ((ln (packed (w j)) i % 2 ^ 16 + ln (packed (w j)) i / 2 ^ 16 : ℕ) : ℤ)) k + 2 ^ 42)
    (k : ℕ) :
    ((L k + S k * 2 ^ 16 + H k * 2 ^ 32 + 39304577376579862301281091584 - (L k + H k) * 2 ^ 16 : ℕ) : F) =
      cf (∑ j ∈ Finset.range 16, laneEF (v j) * w j) k := by
  have e : ∀ j, cf (laneEF (v j) * w j) k =
      quin (fun i => ((ln (v j) i % 2 ^ 16 : ℕ) : F)) (fun i => ((ln (packed (w j)) i % 2 ^ 16 : ℕ) : F)) k +
      2 ^ 16 * (quin (fun i => ((ln (v j) i % 2 ^ 16 : ℕ) : F) + ((ln (v j) i / 2 ^ 16 : ℕ) : F))
        (fun i => ((ln (packed (w j)) i % 2 ^ 16 : ℕ) : F) +
          ((ln (packed (w j)) i / 2 ^ 16 : ℕ) : F)) k -
        quin (fun i => ((ln (v j) i % 2 ^ 16 : ℕ) : F)) (fun i => ((ln (packed (w j)) i % 2 ^ 16 : ℕ) : F)) k -
        quin (fun i => ((ln (v j) i / 2 ^ 16 : ℕ) : F)) (fun i => ((ln (packed (w j)) i / 2 ^ 16 : ℕ) : F)) k) +
      (2 ^ 16) ^ 2 * quin (fun i => ((ln (v j) i / 2 ^ 16 : ℕ) : F)) (fun i => ((ln (packed (w j)) i / 2 ^ 16 : ℕ) : F)) k := fun j => by
    rw [cf_mul, ← quin_split]
    refine quin_congr (fun i hi => ?_) (fun i hi => ?_) k
    · rw [cf_lane _ i hi]; exact cast_split _
    · rw [← ln_packed _ i hi]; exact cast_split _
  rw [coef_final (hL k).2 (hH k).2 (hS k).2 (hL k).1 (hH k).1, cf_sum,
    Finset.sum_congr rfl (fun j _ => e j)]
  simp only [Int.cast_sum, quin_cast, Int.cast_natCast, Nat.cast_add, Int.cast_add,
    Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The extension row's word is the row's inner product with the weights: of the sixteen elements
whose coefficients the row's words hold, each taken modulo the prime. -/
theorem extOut_packed {xlo xhi wl wh wm v : ℕ → Word} {w : ℕ → EF}
    (hxl : ∀ j, j < 16 → xlo j = rowLo (v j)) (hxh : ∀ j, j < 16 → xhi j = rowHi (v j))
    (hwl : ∀ j, j < 16 → wl j = rowLo (packed (w j)))
    (hwh : ∀ j, j < 16 → wh j = rowHi (packed (w j)))
    (hwm : ∀ j, j < 16 → wm j = rowLo (packed (w j)) + rowHi (packed (w j))) :
    extOut (addB (accN xlo wl 16)) (addB (accN xhi wh 16))
        (addB (accN (fun k => xlo k + xhi k) wm 16)) =
      packed (∑ j ∈ Finset.range 16, laneEF (v j) * w j) := by
  obtain ⟨L, hL, hLd⟩ := acc_digits (x := fun j i => ln (v j) i % 2 ^ 16)
    (y := fun j i => ln (packed (w j)) i % 2 ^ 16)
    (fun j i _ _ => lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))
    (fun j i _ _ => lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))
  obtain ⟨H, hH, hHd⟩ := acc_digits (x := fun j i => ln (v j) i / 2 ^ 16)
    (y := fun j i => ln (packed (w j)) i / 2 ^ 16)
    (fun j i _ _ => by have := ln_lt (v j) i; omega)
    (fun j i _ _ => by have := ln_lt (packed (w j)) i; omega)
  obtain ⟨S, hS, hSd⟩ := acc_digits (x := fun j i => ln (v j) i % 2 ^ 16 + ln (v j) i / 2 ^ 16)
    (y := fun j i => ln (packed (w j)) i % 2 ^ 16 + ln (packed (w j)) i / 2 ^ 16)
    (fun j i _ _ => by have := ln_lt (v j) i; omega)
    (fun j i _ _ => by have := ln_lt (packed (w j)) i; omega)
  have tl : (addB (accN xlo wl 16)).toNat = rowOf L := by
    rw [addB_toNat, accN_toNat, Nat.mod_add_mod, Finset.sum_congr rfl (fun j hj => by
      rw [hxl j (Finset.mem_range.mp hj), hwl j (Finset.mem_range.mp hj), rowLo_toNat,
        rowLo_toNat])]
    exact hL
  have th : (addB (accN xhi wh 16)).toNat = rowOf H := by
    rw [addB_toNat, accN_toNat, Nat.mod_add_mod, Finset.sum_congr rfl (fun j hj => by
      rw [hxh j (Finset.mem_range.mp hj), hwh j (Finset.mem_range.mp hj), rowHi_toNat,
        rowHi_toNat])]
    exact hH
  have ts : (addB (accN (fun k => xlo k + xhi k) wm 16)).toNat = rowOf S := by
    rw [addB_toNat, accN_toNat, Nat.mod_add_mod, Finset.sum_congr rfl (fun j hj => by
      rw [hxl j (Finset.mem_range.mp hj), hxh j (Finset.mem_range.mp hj),
        hwm j (Finset.mem_range.mp hj), rowMix_toNat, rowMix_toNat])]
    exact hS
  apply BitVec.eq_of_toNat_eq
  rw [extOut_toNat tl th ts (fun k => (hLd k).1) (fun k => (hHd k).1) (fun k => (hSd k).1),
    packed_lanes]
  exact lanes5_congr (val_of_cast (ext_coef hLd hHd hSd 0)) (val_of_cast (ext_coef hLd hHd hSd 1))
    (val_of_cast (ext_coef hLd hHd hSd 2)) (val_of_cast (ext_coef hLd hHd hSd 3))
    (val_of_cast (ext_coef hLd hHd hSd 4))

/-! ### The row in the call's data -/

/-- The sixteen words of the call's data at which a row's elements begin, twenty bytes apart. -/
def cdRow (cd : Array UInt8) (src : Word) : ℕ → Word
  | 0 => wordOfBytes (readBytes cd src.toNat 32)
  | 1 => wordOfBytes (readBytes cd (src + 20#256).toNat 32)
  | 2 => wordOfBytes (readBytes cd (src + 40#256).toNat 32)
  | 3 => wordOfBytes (readBytes cd (src + 60#256).toNat 32)
  | 4 => wordOfBytes (readBytes cd (src + 80#256).toNat 32)
  | 5 => wordOfBytes (readBytes cd (src + 100#256).toNat 32)
  | 6 => wordOfBytes (readBytes cd (src + 120#256).toNat 32)
  | 7 => wordOfBytes (readBytes cd (src + 140#256).toNat 32)
  | 8 => wordOfBytes (readBytes cd (src + 160#256).toNat 32)
  | 9 => wordOfBytes (readBytes cd (src + 180#256).toNat 32)
  | 10 => wordOfBytes (readBytes cd (src + 200#256).toNat 32)
  | 11 => wordOfBytes (readBytes cd (src + 220#256).toNat 32)
  | 12 => wordOfBytes (readBytes cd (src + 240#256).toNat 32)
  | 13 => wordOfBytes (readBytes cd (src + 260#256).toNat 32)
  | 14 => wordOfBytes (readBytes cd (src + 280#256).toNat 32)
  | 15 => wordOfBytes (readBytes cd (src + 300#256).toNat 32)
  | _ => 0

theorem ln_top (v : Word) (i : ℕ) (hi : i < 5) :
    ln (v &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256) i = ln v i := by
  have hv := v.isLt
  have e : (v &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256).toNat = v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 := by
    rw [BitVec.toNat_and, show (115792089237316195423570985008687907853269984665561335876943319670319585689600#256 : Word).toNat = (2 ^ 160 - 1) * 2 ^ 96 from by decide,
      and_field]
  unfold ln
  rw [e]
  match i with
  | 0 =>
    show v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 / 2 ^ 224 % 2 ^ 32 = v.toNat / 2 ^ 224 % 2 ^ 32
    rw [show (2 : ℕ) ^ 224 = 2 ^ 128 * 2 ^ 96 from by norm_num,
      Nat.mul_div_mul_right _ _ (by norm_num)]
    omega
  | 1 =>
    show v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 / 2 ^ 192 % 2 ^ 32 = v.toNat / 2 ^ 192 % 2 ^ 32
    rw [show (2 : ℕ) ^ 192 = 2 ^ 96 * 2 ^ 96 from by norm_num,
      Nat.mul_div_mul_right _ _ (by norm_num)]
    omega
  | 2 =>
    show v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 / 2 ^ 160 % 2 ^ 32 = v.toNat / 2 ^ 160 % 2 ^ 32
    rw [show (2 : ℕ) ^ 160 = 2 ^ 64 * 2 ^ 96 from by norm_num,
      Nat.mul_div_mul_right _ _ (by norm_num)]
    omega
  | 3 =>
    show v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 / 2 ^ 128 % 2 ^ 32 = v.toNat / 2 ^ 128 % 2 ^ 32
    rw [show (2 : ℕ) ^ 128 = 2 ^ 32 * 2 ^ 96 from by norm_num,
      Nat.mul_div_mul_right _ _ (by norm_num)]
    omega
  | 4 =>
    show v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 / 2 ^ 96 % 2 ^ 32 = v.toNat / 2 ^ 96 % 2 ^ 32
    rw [Nat.mul_div_cancel _ (by norm_num)]
    omega

/-- The bits below the five coefficients are not read. -/
theorem rowLo_top (v : Word) : rowLo (v &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256) = rowLo v := by
  apply BitVec.eq_of_toNat_eq
  rw [rowLo_toNat, rowLo_toNat, ln_top v 0 (by norm_num), ln_top v 1 (by norm_num),
    ln_top v 2 (by norm_num), ln_top v 3 (by norm_num), ln_top v 4 (by norm_num)]

theorem rowHi_top (v : Word) : rowHi (v &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256) = rowHi v := by
  apply BitVec.eq_of_toNat_eq
  rw [rowHi_toNat, rowHi_toNat, ln_top v 0 (by norm_num), ln_top v 1 (by norm_num),
    ln_top v 2 (by norm_num), ln_top v 3 (by norm_num), ln_top v 4 (by norm_num)]

theorem xLo_eq (cd : Array UInt8) (src : Word) :
    ∀ j, j < 16 → xLo cd src j = rowLo (cdRow cd src j)
  | 0, _ => rfl
  | 1, _ => rowLo_top _
  | 2, _ => rowLo_top _
  | 3, _ => rowLo_top _
  | 4, _ => rowLo_top _
  | 5, _ => rowLo_top _
  | 6, _ => rowLo_top _
  | 7, _ => rowLo_top _
  | 8, _ => rowLo_top _
  | 9, _ => rowLo_top _
  | 10, _ => rowLo_top _
  | 11, _ => rowLo_top _
  | 12, _ => rowLo_top _
  | 13, _ => rowLo_top _
  | 14, _ => rowLo_top _
  | 15, _ => rowLo_top _
  | j + 16, h => absurd h (by omega)

theorem xHi_eq (cd : Array UInt8) (src : Word) :
    ∀ j, j < 16 → xHi cd src j = rowHi (cdRow cd src j)
  | 0, _ => rfl
  | 1, _ => rowHi_top _
  | 2, _ => rowHi_top _
  | 3, _ => rowHi_top _
  | 4, _ => rowHi_top _
  | 5, _ => rowHi_top _
  | 6, _ => rowHi_top _
  | 7, _ => rowHi_top _
  | 8, _ => rowHi_top _
  | 9, _ => rowHi_top _
  | 10, _ => rowHi_top _
  | 11, _ => rowHi_top _
  | 12, _ => rowHi_top _
  | 13, _ => rowHi_top _
  | 14, _ => rowHi_top _
  | 15, _ => rowHi_top _
  | j + 16, h => absurd h (by omega)

/-- What `fold16` returns for a row of extension elements, when the memory holds the weights'
layout: the inner product of the row's sixteen elements with the weights. -/
theorem fold16_ext_packed (cd : Array UInt8) (src ptr : Word) (m : Machine) {w : ℕ → EF}
    (hwl : ∀ j, j < 16 → wLoAt m ptr j = rowLo (packed (w j)))
    (hwh : ∀ j, j < 16 → wHiAt m ptr j = rowHi (packed (w j)))
    (hwm : ∀ j, j < 16 → wMixAt m ptr j = rowLo (packed (w j)) + rowHi (packed (w j))) :
    extDot cd m src ptr = packed (∑ j ∈ Finset.range 16, laneEF (cdRow cd src j) * w j) :=
  extOut_packed (xLo_eq cd src) (xHi_eq cd src) hwl hwh hwm

end ZkEvm
