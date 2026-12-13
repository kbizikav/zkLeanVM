module

public import ZkEvm.Code
public import ZkLeanVM.Evm.Logic
public import ZkLeanVM.Field

@[expose] public section

/-!
# The contracts' field arithmetic

An extension element is held in a word: its five coefficients in 32 bits each, from the word's
top (`packed`). The contracts multiply two of them by three products of words whose lanes of 64
bits hold sums of coefficient products, which do not carry, and reduce each coefficient of the
result. Here: that word function (`mulW`) is what `mulPacked`'s code computes
(`fun_mulPacked_spec`), and it is the extension's product (`mulW_packed`); the same of the sum
(`addW`), of the difference (`subW`), of the product with a base-field scalar (`scalarW`) and of
the square (`squareW`), and of the versions of these that the compiler specialized to a constant
argument. `validW` is what the contracts ask of a word they read as an element, and a word that
passes holds one (`validW_packed`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM

/-! ## Lanes -/

theorem and_split (k a b : ℕ) :
    a &&& b = (a % 2 ^ k &&& b % 2 ^ k) + 2 ^ k * (a / 2 ^ k &&& b / 2 ^ k) := by
  rw [← Nat.and_mod_two_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_add_div _ _).symm

theorem and_low32 (x : ℕ) : x &&& 4294967295 = x % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod x 32

theorem and_low64 (x : ℕ) : x &&& 18446744073709551615 = x % 2 ^ 64 :=
  Nat.and_two_pow_sub_one_eq_mod x 64

/-- The lanes of 32 bits at 0, 64 and 128. -/
theorem and_lanes (n : ℕ) : n &&& 1461501636990620551361974531748726005748293697535 =
    n % 2 ^ 32 + 2 ^ 64 * (n / 2 ^ 64 % 2 ^ 32) + 2 ^ 128 * (n / 2 ^ 128 % 2 ^ 32) := by
  rw [and_split 64 n, show 1461501636990620551361974531748726005748293697535 % 2 ^ 64 = 4294967295
    from by norm_num, show 1461501636990620551361974531748726005748293697535 / 2 ^ 64 =
    79228162495817593524129366015 from by norm_num, and_split 64 (n / 2 ^ 64),
    show 79228162495817593524129366015 % 2 ^ 64 = 4294967295 from by norm_num,
    show 79228162495817593524129366015 / 2 ^ 64 = 4294967295 from by norm_num,
    and_low32, and_low32, and_low32]
  omega

theorem or_disj (k a b : ℕ) (hb : b < 2 ^ k) : 2 ^ k * a ||| b = 2 ^ k * a + b :=
  (Nat.two_pow_add_eq_or_of_lt hb a).symm

theorem or_lanes {l0 l1 l2 l3 l4 : ℕ} (h1 : l1 < 2 ^ 32) (h2 : l2 < 2 ^ 32) (h3 : l3 < 2 ^ 32)
    (h4 : l4 < 2 ^ 32) :
    l0 * 2 ^ 224 ||| l1 * 2 ^ 192 ||| (l2 * 2 ^ 160 ||| l3 * 2 ^ 128) ||| l4 * 2 ^ 96 =
      l0 * 2 ^ 224 + l1 * 2 ^ 192 + l2 * 2 ^ 160 + l3 * 2 ^ 128 + l4 * 2 ^ 96 := by
  have e1 : l0 * 2 ^ 224 ||| l1 * 2 ^ 192 = 2 ^ 192 * (l0 * 2 ^ 32 + l1) := by
    rw [show l0 * 2 ^ 224 = 2 ^ 224 * l0 from by ring, or_disj 224 l0 _ (by omega)]; ring
  have e2 : l2 * 2 ^ 160 ||| l3 * 2 ^ 128 = l2 * 2 ^ 160 + l3 * 2 ^ 128 := by
    rw [show l2 * 2 ^ 160 = 2 ^ 160 * l2 from by ring, or_disj 160 l2 _ (by omega)]
  rw [e1, e2, or_disj 192 _ _ (by omega),
    show 2 ^ 192 * (l0 * 2 ^ 32 + l1) + (l2 * 2 ^ 160 + l3 * 2 ^ 128) =
      2 ^ 128 * (l0 * 2 ^ 96 + l1 * 2 ^ 64 + l2 * 2 ^ 32 + l3) from by ring,
    or_disj 128 _ _ (by omega)]
  ring

theorem pb {x y : ℕ} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) : x * y < 2 ^ 62 :=
  lt_of_lt_of_eq (Nat.mul_lt_mul'' hx hy) (by norm_num)
theorem s2 {a b : ℕ} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) : a + b < 2 ^ 63 := by omega
theorem s3 {a b c : ℕ} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) (hc : c < 2 ^ 62) :
    a + b + c < 2 ^ 64 := by omega
theorem w0 {a : ℕ} (ha : a < 2 ^ 62) : a < 2 ^ 63 := by omega
theorem w1 {a : ℕ} (ha : a < 2 ^ 62) : a < 2 ^ 64 := by omega
theorem w2 {a : ℕ} (ha : a < 2 ^ 63) : a < 2 ^ 64 := by omega
theorem s22 {a b : ℕ} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : a + b < 2 ^ 64 := by omega

theorem lanes4_mod {e0 e1 e2 e3 : ℕ} (e4 : ℕ) (h0 : e0 < 2 ^ 64) (h1 : e1 < 2 ^ 64)
    (h2 : e2 < 2 ^ 64) (h3 : e3 < 2 ^ 64) :
    (e0 + 2 ^ 64 * e1 + 2 ^ 128 * e2 + 2 ^ 192 * e3 + 2 ^ 256 * e4) % 2 ^ 256 =
      e0 + 2 ^ 64 * e1 + 2 ^ 128 * e2 + 2 ^ 192 * e3 := by
  omega

theorem lanes4_add {u0 u1 u2 u3 v0 v1 v2 v3 : ℕ} (hu0 : u0 < 2 ^ 63) (hu1 : u1 < 2 ^ 63)
    (hu2 : u2 < 2 ^ 63) (hu3 : u3 < 2 ^ 63) (hv0 : v0 < 2 ^ 63) (hv1 : v1 < 2 ^ 63)
    (hv2 : v2 < 2 ^ 63) (hv3 : v3 < 2 ^ 63) :
    ((u0 + 2 ^ 64 * u1 + 2 ^ 128 * u2 + 2 ^ 192 * u3) % 2 ^ 256 +
      (v0 + 2 ^ 64 * v1 + 2 ^ 128 * v2 + 2 ^ 192 * v3) % 2 ^ 256) % 2 ^ 256 =
      (u0 + v0) + 2 ^ 64 * (u1 + v1) + 2 ^ 128 * (u2 + v2) + 2 ^ 192 * (u3 + v3) := by
  omega

/-! Words' values, the constants' taken: `simp` is not to meet a constant word's value. -/

theorem toNat_modP (x : Word) : (x % 2130706433#256).toNat = x.toNat % 2130706433 := by
  rw [BitVec.toNat_umod]; rfl

theorem toNat_subK (x : Word) : (73210515576894521344#256 - x).toNat =
    (2 ^ 256 - x.toNat + 73210515576894521344) % 2 ^ 256 := by
  rw [BitVec.toNat_sub]; rfl

theorem toNat_and64 (x : Word) : (x &&& 18446744073709551615#256).toNat = x.toNat % 2 ^ 64 := by
  rw [BitVec.toNat_and, ← and_low64]; rfl

theorem toNat_andLanes (x : Word) : (x &&& 1461501636990620551361974531748726005748293697535#256).toNat =
    x.toNat % 2 ^ 32 + 2 ^ 64 * (x.toNat / 2 ^ 64 % 2 ^ 32) +
      2 ^ 128 * (x.toNat / 2 ^ 128 % 2 ^ 32) := by
  rw [BitVec.toNat_and, ← and_lanes]; rfl

theorem lane0 {l0 : ℕ} (l1 l2 l3 : ℕ) (h0 : l0 < 2 ^ 64) : (l0 + 2 ^ 64 * l1 + 2 ^ 128 * l2 + 2 ^ 192 * l3) % 2 ^ 64 = l0 := by omega
theorem lane1 {l0 l1 : ℕ} (l2 l3 : ℕ) (h0 : l0 < 2 ^ 64) (h1 : l1 < 2 ^ 64) :
    (l0 + 2 ^ 64 * l1 + 2 ^ 128 * l2 + 2 ^ 192 * l3) / 2 ^ 64 % 2 ^ 64 = l1 := by omega
theorem lane2 {l0 l1 l2 : ℕ} (l3 : ℕ) (h0 : l0 < 2 ^ 64) (h1 : l1 < 2 ^ 64) (h2 : l2 < 2 ^ 64) :
    (l0 + 2 ^ 64 * l1 + 2 ^ 128 * l2 + 2 ^ 192 * l3) / 2 ^ 128 % 2 ^ 64 = l2 := by omega
theorem lane3 {l0 l1 l2 : ℕ} (l3 : ℕ) (h0 : l0 < 2 ^ 64) (h1 : l1 < 2 ^ 64) (h2 : l2 < 2 ^ 64) :
    (l0 + 2 ^ 64 * l1 + 2 ^ 128 * l2 + 2 ^ 192 * l3) / 2 ^ 192 = l3 := by omega
theorem lane2' {l0 l1 : ℕ} (l2 : ℕ) (h0 : l0 < 2 ^ 64) (h1 : l1 < 2 ^ 64) :
    (l0 + 2 ^ 64 * l1 + 2 ^ 128 * l2) / 2 ^ 128 = l2 := by omega

/-- A sum of words that does not pass the word's size. -/
theorem add_toNat {a b : Word} {A B : ℕ} (ha : a.toNat = A) (hb : b.toNat = B)
    (h : A + B < 2 ^ 256) : (a + b).toNat = A + B := by
  rw [BitVec.toNat_add, ha, hb, Nat.mod_eq_of_lt h]

theorem subK_toNat {c : Word} {C : ℕ} (hc : c.toNat = C) (h : C ≤ 73210515576894521344) :
    (73210515576894521344#256 - c).toNat = 73210515576894521344 - C := by
  rw [toNat_subK, hc]; omega

/-- An extension element as the contracts hold it: its coefficients in 32 bits each, from the
word's top. -/
def packedNat (x : EF) : ℕ :=
  x.c0.val * 2 ^ 224 + x.c1.val * 2 ^ 192 + x.c2.val * 2 ^ 160 + x.c3.val * 2 ^ 128 +
    x.c4.val * 2 ^ 96

def packed (x : EF) : Word := BitVec.ofNat 256 (packedNat x)

/-- The product's coefficients reduced, from the lanes of the three products of halves. -/
def mulOut (t even odd cross : Word) : Word :=
  let c5 := cross >>> 64 &&& 18446744073709551615#256
  let c6 := (even >>> 64 &&& 18446744073709551615#256) + (odd &&& 18446744073709551615#256)
  let c7 := cross &&& 18446744073709551615#256
  let c8 := even &&& 18446744073709551615#256
  ((t + c5 + (73210515576894521344#256 - c8)) % 2130706433#256) <<< 224 |||
      ((cross >>> 192 + c6) % 2130706433#256) <<< 192 |||
    (((even >>> 192 + odd >>> 128 + (73210515576894521344#256 - c5) + c7 + c8) %
        2130706433#256) <<< 160 |||
      (((cross >>> 128 &&& 18446744073709551615#256) + (73210515576894521344#256 - c6) + c8) %
        2130706433#256) <<< 128) |||
    (((even >>> 128 &&& 18446744073709551615#256) + (odd >>> 64 &&& 18446744073709551615#256) +
      (73210515576894521344#256 - c7)) % 2130706433#256) <<< 96

/-- `mulPacked`, as the contracts compute it. -/
def mulW (a b : Word) : Word :=
  let ae := a >>> 96 &&& 1461501636990620551361974531748726005748293697535#256
  let ao := a >>> 128 &&& 1461501636990620551361974531748726005748293697535#256
  let be := b >>> 96 &&& 1461501636990620551361974531748726005748293697535#256
  let bo := b >>> 128 &&& 1461501636990620551361974531748726005748293697535#256
  mulOut (a >>> 224 * b >>> 224) (ae * be) (ao * bo) (ae * bo + ao * be)

theorem mulOut_toNat {t even odd cross : Word} {T E0 E1 E2 E3 O0 O1 O2 C0 C1 C2 C3 : ℕ}
    (ht : t.toNat = T) (he : even.toNat = E0 + 2 ^ 64 * E1 + 2 ^ 128 * E2 + 2 ^ 192 * E3)
    (ho : odd.toNat = O0 + 2 ^ 64 * O1 + 2 ^ 128 * O2)
    (hc : cross.toNat = C0 + 2 ^ 64 * C1 + 2 ^ 128 * C2 + 2 ^ 192 * C3)
    (hT : T < 2 ^ 64) (hE0 : E0 < 2 ^ 64) (hE1 : E1 < 2 ^ 64) (hE2 : E2 < 2 ^ 64)
    (hE3 : E3 < 2 ^ 64) (hO0 : O0 < 2 ^ 64) (hO1 : O1 < 2 ^ 64) (hO2 : O2 < 2 ^ 64)
    (hC0 : C0 < 2 ^ 64) (hC1 : C1 < 2 ^ 64) (hC2 : C2 < 2 ^ 64) (hC3 : C3 < 2 ^ 64) :
    (mulOut t even odd cross).toNat =
      (T + C1 + (73210515576894521344 - E0)) % 2130706433 * 2 ^ 224 + (C3 + (E1 + O0)) % 2130706433 * 2 ^ 192 +
      (E3 + O2 + (73210515576894521344 - C1) + C0 + E0) % 2130706433 * 2 ^ 160 +
      (C2 + (73210515576894521344 - (E1 + O0)) + E0) % 2130706433 * 2 ^ 128 +
      (E2 + O1 + (73210515576894521344 - C0)) % 2130706433 * 2 ^ 96 := by
  unfold mulOut
  extract_lets c5 c6 c7 c8
  have e0 : (even &&& 18446744073709551615#256).toNat = E0 := by
    rw [toNat_and64, he]; exact lane0 _ _ _ hE0
  have e1 : (even >>> 64 &&& 18446744073709551615#256).toNat = E1 := by
    rw [toNat_and64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, he]; exact lane1 _ _ hE0 hE1
  have e2 : (even >>> 128 &&& 18446744073709551615#256).toNat = E2 := by
    rw [toNat_and64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, he]; exact lane2 _ hE0 hE1 hE2
  have e3 : (even >>> 192).toNat = E3 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, he]; exact lane3 _ hE0 hE1 hE2
  have ho' : odd.toNat = O0 + 2 ^ 64 * O1 + 2 ^ 128 * O2 + 2 ^ 192 * 0 := by rw [ho]; rfl
  have o0 : (odd &&& 18446744073709551615#256).toNat = O0 := by
    rw [toNat_and64, ho']; exact lane0 _ _ _ hO0
  have o1 : (odd >>> 64 &&& 18446744073709551615#256).toNat = O1 := by
    rw [toNat_and64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ho']; exact lane1 _ _ hO0 hO1
  have o2 : (odd >>> 128).toNat = O2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ho]; exact lane2' _ hO0 hO1
  have k0 : c7.toNat = C0 := by
    rw [toNat_and64, hc]; exact lane0 _ _ _ hC0
  have k1 : c5.toNat = C1 := by
    rw [toNat_and64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hc]; exact lane1 _ _ hC0 hC1
  have k2 : (cross >>> 128 &&& 18446744073709551615#256).toNat = C2 := by
    rw [toNat_and64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hc]; exact lane2 _ hC0 hC1 hC2
  have k3 : (cross >>> 192).toNat = C3 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hc]; exact lane3 _ hC0 hC1 hC2
  have hc6 : c6.toNat = E1 + O0 := add_toNat e1 o0 (by omega)
  have hc8 : c8.toNat = E0 := e0
  have hL0 : ((t + c5 + (73210515576894521344#256 - c8)) % 2130706433#256).toNat = (T + C1 + (73210515576894521344 - E0)) % 2130706433 := by
    rw [toNat_modP, add_toNat (add_toNat ht k1 (by omega)) (subK_toNat hc8 (by omega))
      (by omega)]
  have hL1 : ((cross >>> 192 + c6) % 2130706433#256).toNat = (C3 + (E1 + O0)) % 2130706433 := by
    rw [toNat_modP, add_toNat k3 hc6 (by omega)]
  have hL2 : ((even >>> 192 + odd >>> 128 + (73210515576894521344#256 - c5) + c7 + c8) % 2130706433#256).toNat =
      (E3 + O2 + (73210515576894521344 - C1) + C0 + E0) % 2130706433 := by
    rw [toNat_modP, add_toNat (add_toNat (add_toNat (add_toNat e3 o2 (by omega))
      (subK_toNat k1 (by omega)) (by omega)) k0 (by omega)) hc8 (by omega)]
  have hL3 : (((cross >>> 128 &&& 18446744073709551615#256) + (73210515576894521344#256 - c6) + c8) % 2130706433#256).toNat =
      (C2 + (73210515576894521344 - (E1 + O0)) + E0) % 2130706433 := by
    rw [toNat_modP, add_toNat (add_toNat k2 (subK_toNat hc6 (by omega)) (by omega)) hc8
      (by omega)]
  have hL4 : (((even >>> 128 &&& 18446744073709551615#256) + (odd >>> 64 &&& 18446744073709551615#256) + (73210515576894521344#256 - c7)) %
      2130706433#256).toNat = (E2 + O1 + (73210515576894521344 - C0)) % 2130706433 := by
    rw [toNat_modP, add_toNat (add_toNat e2 o1 (by omega)) (subK_toNat k0 (by omega))
      (by omega)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hL0, hL1, hL2, hL3, hL4]
  generalize hl0 : (T + C1 + (73210515576894521344 - E0)) % 2130706433 = l0
  generalize hl1 : (C3 + (E1 + O0)) % 2130706433 = l1
  generalize hl2 : (E3 + O2 + (73210515576894521344 - C1) + C0 + E0) % 2130706433 = l2
  generalize hl3 : (C2 + (73210515576894521344 - (E1 + O0)) + E0) % 2130706433 = l3
  generalize hl4 : (E2 + O1 + (73210515576894521344 - C0)) % 2130706433 = l4
  clear * - hl0 hl1 hl2 hl3 hl4
  have b0 : l0 < 2 ^ 32 := by omega
  have b1 : l1 < 2 ^ 32 := by omega
  have b2 : l2 < 2 ^ 32 := by omega
  have b3 : l3 < 2 ^ 32 := by omega
  have b4 : l4 < 2 ^ 32 := by omega
  clear hl0 hl1 hl2 hl3 hl4
  rw [Nat.mod_eq_of_lt (show l0 * 2 ^ 224 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show l1 * 2 ^ 192 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show l2 * 2 ^ 160 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show l3 * 2 ^ 128 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show l4 * 2 ^ 96 < 2 ^ 256 by omega)]
  exact or_lanes b1 b2 b3 b4

/-- The multiplication on words whose lanes are small: the product's coefficients, reduced. -/
theorem mulW_toNat {a b : Word} {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : ℕ}
    (ha : a.toNat = x0 * 2 ^ 224 + x1 * 2 ^ 192 + x2 * 2 ^ 160 + x3 * 2 ^ 128 + x4 * 2 ^ 96)
    (hb : b.toNat = y0 * 2 ^ 224 + y1 * 2 ^ 192 + y2 * 2 ^ 160 + y3 * 2 ^ 128 + y4 * 2 ^ 96)
    (hx0 : x0 < 2 ^ 31) (hx1 : x1 < 2 ^ 31) (hx2 : x2 < 2 ^ 31) (hx3 : x3 < 2 ^ 31)
    (hx4 : x4 < 2 ^ 31) (hy0 : y0 < 2 ^ 31) (hy1 : y1 < 2 ^ 31) (hy2 : y2 < 2 ^ 31)
    (hy3 : y3 < 2 ^ 31) (hy4 : y4 < 2 ^ 31) :
    (mulW a b).toNat =
      (x0 * y0 + ((x4 * y1 + x2 * y3) + (x3 * y2 + x1 * y4)) + (73210515576894521344 - x4 * y4)) % 2130706433 * 2 ^ 224 +
      ((x0 * y1 + x1 * y0) + ((x4 * y2 + x2 * y4) + x3 * y3)) % 2130706433 * 2 ^ 192 +
      ((x2 * y0 + x0 * y2) + x1 * y1 + (73210515576894521344 - ((x4 * y1 + x2 * y3) + (x3 * y2 + x1 * y4))) + (x4 * y3 + x3 * y4) + x4 * y4) % 2130706433 * 2 ^ 160 +
      (((x2 * y1 + x0 * y3) + (x3 * y0 + x1 * y2)) + (73210515576894521344 - ((x4 * y2 + x2 * y4) + x3 * y3)) + x4 * y4) % 2130706433 * 2 ^ 128 +
      ((x4 * y0 + x2 * y2 + x0 * y4) + (x3 * y1 + x1 * y3) + (73210515576894521344 - (x4 * y3 + x3 * y4))) % 2130706433 * 2 ^ 96 := by
  unfold mulW
  extract_lets ae ao be bo
  have hae : ae.toNat = x4 + 2 ^ 64 * x2 + 2 ^ 128 * x0 := by
    rw [toNat_andLanes, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha]; omega
  have hao : ao.toNat = x3 + 2 ^ 64 * x1 := by
    rw [toNat_andLanes, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha]; omega
  have hbe : be.toNat = y4 + 2 ^ 64 * y2 + 2 ^ 128 * y0 := by
    rw [toNat_andLanes, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hb]; omega
  have hbo : bo.toNat = y3 + 2 ^ 64 * y1 := by
    rw [toNat_andLanes, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hb]; omega
  have ha224 : (a >>> 224).toNat = x0 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha]; omega
  have hb224 : (b >>> 224).toNat = y0 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hb]; omega
  have ht : (a >>> 224 * b >>> 224).toNat = x0 * y0 := by
    rw [BitVec.toNat_mul, ha224, hb224]
    exact Nat.mod_eq_of_lt (lt_trans (pb hx0 hy0) (by norm_num))
  have heven : (ae * be).toNat = x4 * y4 + 2 ^ 64 * (x4 * y2 + x2 * y4) +
      2 ^ 128 * (x4 * y0 + x2 * y2 + x0 * y4) + 2 ^ 192 * (x2 * y0 + x0 * y2) := by
    rw [BitVec.toNat_mul, hae, hbe,
      show (x4 + 2 ^ 64 * x2 + 2 ^ 128 * x0) * (y4 + 2 ^ 64 * y2 + 2 ^ 128 * y0) =
        x4 * y4 + 2 ^ 64 * (x4 * y2 + x2 * y4) + 2 ^ 128 * (x4 * y0 + x2 * y2 + x0 * y4) +
          2 ^ 192 * (x2 * y0 + x0 * y2) + 2 ^ 256 * (x0 * y0) from by ring]
    exact lanes4_mod _ (w1 (pb hx4 hy4)) (w2 (s2 (pb hx4 hy2) (pb hx2 hy4)))
      (s3 (pb hx4 hy0) (pb hx2 hy2) (pb hx0 hy4)) (w2 (s2 (pb hx2 hy0) (pb hx0 hy2)))
  have hodd : (ao * bo).toNat = x3 * y3 + 2 ^ 64 * (x3 * y1 + x1 * y3) + 2 ^ 128 * (x1 * y1) := by
    rw [BitVec.toNat_mul, hao, hbo,
      show (x3 + 2 ^ 64 * x1) * (y3 + 2 ^ 64 * y1) =
        x3 * y3 + 2 ^ 64 * (x3 * y1 + x1 * y3) + 2 ^ 128 * (x1 * y1) + 2 ^ 192 * 0 + 2 ^ 256 * 0
        from by ring]
    rw [lanes4_mod _ (w1 (pb hx3 hy3)) (w2 (s2 (pb hx3 hy1) (pb hx1 hy3))) (w1 (pb hx1 hy1))
      (by norm_num)]
    ring
  have hcross : (ae * bo + ao * be).toNat = x4 * y3 + x3 * y4 + 2 ^ 64 * ((x4 * y1 + x2 * y3) + (x3 * y2 + x1 * y4)) +
      2 ^ 128 * ((x2 * y1 + x0 * y3) + (x3 * y0 + x1 * y2)) + 2 ^ 192 * (x0 * y1 + x1 * y0) := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, hae, hbo, hao, hbe,
      show (x4 + 2 ^ 64 * x2 + 2 ^ 128 * x0) * (y3 + 2 ^ 64 * y1) = x4 * y3 +
        2 ^ 64 * (x4 * y1 + x2 * y3) + 2 ^ 128 * (x2 * y1 + x0 * y3) + 2 ^ 192 * (x0 * y1)
        from by ring,
      show (x3 + 2 ^ 64 * x1) * (y4 + 2 ^ 64 * y2 + 2 ^ 128 * y0) = x3 * y4 +
        2 ^ 64 * (x3 * y2 + x1 * y4) + 2 ^ 128 * (x3 * y0 + x1 * y2) + 2 ^ 192 * (x1 * y0)
        from by ring]
    exact lanes4_add (w0 (pb hx4 hy3)) (s2 (pb hx4 hy1) (pb hx2 hy3)) (s2 (pb hx2 hy1) (pb hx0 hy3))
      (w0 (pb hx0 hy1)) (w0 (pb hx3 hy4)) (s2 (pb hx3 hy2) (pb hx1 hy4))
      (s2 (pb hx3 hy0) (pb hx1 hy2)) (w0 (pb hx1 hy0))
  exact mulOut_toNat ht heven hodd hcross (w1 (pb hx0 hy0)) (w1 (pb hx4 hy4)) (w2 (s2 (pb hx4 hy2) (pb hx2 hy4)))
    (s3 (pb hx4 hy0) (pb hx2 hy2) (pb hx0 hy4)) (w2 (s2 (pb hx2 hy0) (pb hx0 hy2))) (w1 (pb hx3 hy3)) (w2 (s2 (pb hx3 hy1) (pb hx1 hy3)))
    (w1 (pb hx1 hy1)) (w2 (s2 (pb hx4 hy3) (pb hx3 hy4))) (s22 (s2 (pb hx4 hy1) (pb hx2 hy3)) (s2 (pb hx3 hy2) (pb hx1 hy4)))
    (s22 (s2 (pb hx2 hy1) (pb hx0 hy3)) (s2 (pb hx3 hy0) (pb hx1 hy2))) (w2 (s2 (pb hx0 hy1) (pb hx1 hy0)))

/-! ## The product is the extension's -/

theorem lt31 (z : F) : z.val < 2 ^ 31 := lt_of_lt_of_le z.isLt (by decide)

theorem cast_val (z : F) : ((z.val : ℕ) : F) = z := by
  apply Fin.ext
  show ZMod.val ((z.val : ℕ) : ZMod P) = z.val
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt z.isLt

theorem cast_K : ((73210515576894521344 : ℕ) : F) = 0 := by
  have h : (73210515576894521344 : ℕ) = P * 34359738368 := by norm_num [P]
  have hp : ((P : ℕ) : F) = 0 := ZMod.natCast_self P
  rw [h, Nat.cast_mul, hp, zero_mul]

/-- A multiple of the prime less a number: in the field, the number's opposite. -/
theorem castK_sub {b : ℕ} (h : b < 2 ^ 64 + 2 ^ 64) : ((73210515576894521344 - b : ℕ) : F) = -(b : F) := by
  rw [Nat.cast_sub (by omega), cast_K, zero_sub]

theorem val_of_cast {n : ℕ} {z : F} (h : (n : F) = z) : n % 2130706433 = z.val := by
  subst h
  exact (ZMod.val_natCast (n := P) n).symm

theorem coef0 (x y : EF) :
    (x.c0.val * y.c0.val + ((x.c4.val * y.c1.val + x.c2.val * y.c3.val) + (x.c3.val * y.c2.val + x.c1.val * y.c4.val)) + (73210515576894521344 - x.c4.val * y.c4.val)) % 2130706433 =
      (x * y).c0.val := by
  refine val_of_cast ?_
  have hb : x.c4.val * y.c4.val < 2 ^ 64 + 2 ^ 64 :=
    lt_trans (w1 (pb (lt31 x.c4) (lt31 y.c4))) (by norm_num)
  simp only [Nat.cast_add, Nat.cast_mul, castK_sub hb, cast_val]
  show _ = x.c0 * y.c0 + (x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1) - x.c4 * y.c4
  ring

theorem coef1 (x y : EF) :
    ((x.c0.val * y.c1.val + x.c1.val * y.c0.val) + ((x.c4.val * y.c2.val + x.c2.val * y.c4.val) + x.c3.val * y.c3.val)) % 2130706433 =
      (x * y).c1.val := by
  refine val_of_cast ?_
  simp only [Nat.cast_add, Nat.cast_mul, cast_val]
  show _ = x.c0 * y.c1 + x.c1 * y.c0 + (x.c2 * y.c4 + x.c3 * y.c3 + x.c4 * y.c2)
  ring

theorem coef2 (x y : EF) :
    ((x.c2.val * y.c0.val + x.c0.val * y.c2.val) + x.c1.val * y.c1.val + (73210515576894521344 - ((x.c4.val * y.c1.val + x.c2.val * y.c3.val) + (x.c3.val * y.c2.val + x.c1.val * y.c4.val))) + (x.c4.val * y.c3.val + x.c3.val * y.c4.val) + x.c4.val * y.c4.val) % 2130706433 =
      (x * y).c2.val := by
  refine val_of_cast ?_
  have hb : ((x.c4.val * y.c1.val + x.c2.val * y.c3.val) + (x.c3.val * y.c2.val + x.c1.val * y.c4.val)) < 2 ^ 64 + 2 ^ 64 :=
    lt_trans (s22 (s2 (pb (lt31 x.c4) (lt31 y.c1)) (pb (lt31 x.c2) (lt31 y.c3))) (s2 (pb (lt31 x.c3) (lt31 y.c2)) (pb (lt31 x.c1) (lt31 y.c4)))) (by norm_num)
  simp only [Nat.cast_add, Nat.cast_mul, castK_sub hb, cast_val]
  show _ = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - (x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1) + (x.c3 * y.c4 + x.c4 * y.c3) + x.c4 * y.c4
  ring

theorem coef3 (x y : EF) :
    (((x.c2.val * y.c1.val + x.c0.val * y.c3.val) + (x.c3.val * y.c0.val + x.c1.val * y.c2.val)) + (73210515576894521344 - ((x.c4.val * y.c2.val + x.c2.val * y.c4.val) + x.c3.val * y.c3.val)) + x.c4.val * y.c4.val) % 2130706433 =
      (x * y).c3.val := by
  refine val_of_cast ?_
  have hb : ((x.c4.val * y.c2.val + x.c2.val * y.c4.val) + x.c3.val * y.c3.val) < 2 ^ 64 + 2 ^ 64 :=
    Nat.add_lt_add (w2 (s2 (pb (lt31 x.c4) (lt31 y.c2)) (pb (lt31 x.c2) (lt31 y.c4)))) (w1 (pb (lt31 x.c3) (lt31 y.c3)))
  simp only [Nat.cast_add, Nat.cast_mul, castK_sub hb, cast_val]
  show _ = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 - (x.c2 * y.c4 + x.c3 * y.c3 + x.c4 * y.c2) + x.c4 * y.c4
  ring

theorem coef4 (x y : EF) :
    ((x.c4.val * y.c0.val + x.c2.val * y.c2.val + x.c0.val * y.c4.val) + (x.c3.val * y.c1.val + x.c1.val * y.c3.val) + (73210515576894521344 - (x.c4.val * y.c3.val + x.c3.val * y.c4.val))) % 2130706433 =
      (x * y).c4.val := by
  refine val_of_cast ?_
  have hb : (x.c4.val * y.c3.val + x.c3.val * y.c4.val) < 2 ^ 64 + 2 ^ 64 :=
    lt_trans (w2 (s2 (pb (lt31 x.c4) (lt31 y.c3)) (pb (lt31 x.c3) (lt31 y.c4)))) (by norm_num)
  simp only [Nat.cast_add, Nat.cast_mul, castK_sub hb, cast_val]
  show _ = x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0 - (x.c3 * y.c4 + x.c4 * y.c3)
  ring

theorem packedNat_lt (x : EF) : packedNat x < 2 ^ 256 := by
  have h0 := lt31 x.c0
  have h1 := lt31 x.c1
  have h2 := lt31 x.c2
  have h3 := lt31 x.c3
  have h4 := lt31 x.c4
  unfold packedNat
  omega

theorem packed_toNat (x : EF) : (packed x).toNat = packedNat x := by
  rw [packed, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (packedNat_lt x)

/-- The contracts' multiplication is the extension's, on elements as the contracts hold them. -/
theorem mulW_packed (x y : EF) : mulW (packed x) (packed y) = packed (x * y) := by
  apply BitVec.eq_of_toNat_eq
  rw [mulW_toNat (packed_toNat x) (packed_toNat y) (lt31 x.c0) (lt31 x.c1) (lt31 x.c2) (lt31 x.c3) (lt31 x.c4) (lt31 y.c0) (lt31 y.c1) (lt31 y.c2) (lt31 y.c3) (lt31 y.c4),
    packed_toNat, coef0, coef1, coef2, coef3, coef4]
  rfl

/-! ## Addition and subtraction

A sum's lanes may reach the prime, a difference's may borrow: the top bit of each lane, after a
constant is added, says which, and the prime is taken from those lanes all at once. -/

/-- Five lanes of 32 bits from a word's top: an extension element's place. -/
def lanes5 (a0 a1 a2 a3 a4 : ℕ) : ℕ :=
  a0 * 2 ^ 224 + a1 * 2 ^ 192 + a2 * 2 ^ 160 + a3 * 2 ^ 128 + a4 * 2 ^ 96

theorem lanes5_add (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ) :
    lanes5 a0 a1 a2 a3 a4 + lanes5 b0 b1 b2 b3 b4 =
      lanes5 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) := by
  unfold lanes5; ring

theorem lanes5_mul (a0 a1 a2 a3 a4 k : ℕ) :
    lanes5 a0 a1 a2 a3 a4 * k = lanes5 (a0 * k) (a1 * k) (a2 * k) (a3 * k) (a4 * k) := by
  unfold lanes5; ring

theorem lanes5_lt {a0 a1 a2 a3 a4 : ℕ} (h0 : a0 < 2 ^ 32) (h1 : a1 < 2 ^ 32) (h2 : a2 < 2 ^ 32)
    (h3 : a3 < 2 ^ 32) (h4 : a4 < 2 ^ 32) : lanes5 a0 a1 a2 a3 a4 < 2 ^ 256 := by
  unfold lanes5; omega

theorem lanes5_zero {a0 a1 a2 a3 a4 : ℕ} (h : lanes5 a0 a1 a2 a3 a4 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 := by
  unfold lanes5 at h; omega

theorem bit_step {b : ℕ} (m c : ℕ) (hb : b ≤ 1) :
    (b + 2 * m) &&& (1 + 2 ^ 32 * c) = b + 2 ^ 32 * (m / 2 ^ 31 &&& c) := by
  rw [and_split 32 (b + 2 * m), show (1 + 2 ^ 32 * c) % 2 ^ 32 = 1 from by omega,
    show (1 + 2 ^ 32 * c) / 2 ^ 32 = c from by omega, Nat.and_one_is_mod,
    show (b + 2 * m) % 2 ^ 32 % 2 = b from by omega,
    show (b + 2 * m) / 2 ^ 32 = m / 2 ^ 31 from by omega]

/-- Each lane's top bit, in the lane's place. -/
theorem lanes5_bits {a0 a1 a2 a3 a4 : ℕ} (h0 : a0 < 2 ^ 32) (h1 : a1 < 2 ^ 32) (h2 : a2 < 2 ^ 32)
    (h3 : a3 < 2 ^ 32) (h4 : a4 < 2 ^ 32) :
    lanes5 a0 a1 a2 a3 a4 / 2 ^ 31 &&& 26959946673427741531515197488526605382048662297336849890248889466880 =
      lanes5 (a0 / 2 ^ 31) (a1 / 2 ^ 31) (a2 / 2 ^ 31) (a3 / 2 ^ 31) (a4 / 2 ^ 31) := by
  have e : lanes5 a0 a1 a2 a3 a4 / 2 ^ 31 = 2 ^ 96 * 0 + 2 ^ 65 * (a4 + 2 ^ 32 * (a3 + 2 ^ 32 *
      (a2 + 2 ^ 32 * (a1 + 2 ^ 32 * a0)))) := by
    unfold lanes5; omega
  rw [e, and_split 96, show 26959946673427741531515197488526605382048662297336849890248889466880 % 2 ^ 96 = 0 from by norm_num,
    show 26959946673427741531515197488526605382048662297336849890248889466880 / 2 ^ 96 = 1 + 2 ^ 32 * (1 + 2 ^ 32 * (1 + 2 ^ 32 * (1 + 2 ^ 32 * (1 + 2 ^ 32 * 0))))
      from by norm_num, Nat.and_zero,
    show (2 ^ 96 * 0 + 2 ^ 65 * (a4 + 2 ^ 32 * (a3 + 2 ^ 32 * (a2 + 2 ^ 32 * (a1 + 2 ^ 32 * a0))))) /
      2 ^ 96 = a4 / 2 ^ 31 + 2 * (a3 + 2 ^ 32 * (a2 + 2 ^ 32 * (a1 + 2 ^ 32 * a0))) from by omega,
    bit_step _ _ (by omega),
    show (a3 + 2 ^ 32 * (a2 + 2 ^ 32 * (a1 + 2 ^ 32 * a0))) / 2 ^ 31 =
      a3 / 2 ^ 31 + 2 * (a2 + 2 ^ 32 * (a1 + 2 ^ 32 * a0)) from by omega,
    bit_step _ _ (by omega),
    show (a2 + 2 ^ 32 * (a1 + 2 ^ 32 * a0)) / 2 ^ 31 = a2 / 2 ^ 31 + 2 * (a1 + 2 ^ 32 * a0)
      from by omega,
    bit_step _ _ (by omega),
    show (a1 + 2 ^ 32 * a0) / 2 ^ 31 = a1 / 2 ^ 31 + 2 * a0 from by omega,
    bit_step _ _ (by omega),
    show a0 / 2 ^ 31 = a0 / 2 ^ 31 + 2 * 0 from by omega, bit_step _ _ (by omega)]
  unfold lanes5
  simp only [Nat.zero_div, Nat.and_zero]
  ring

theorem and_top {n : ℕ} (k : ℕ) (hn : n = 2 ^ 96 * k) (h : n < 2 ^ 256) : n &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600 = n := by
  subst hn
  rw [and_split 96, show 115792089237316195423570985008687907853269984665561335876943319670319585689600 % 2 ^ 96 = 0 from by norm_num,
    show 115792089237316195423570985008687907853269984665561335876943319670319585689600 / 2 ^ 96 = 2 ^ 160 - 1 from by norm_num, Nat.and_zero,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! Words whose values are lanes. -/

section words
variable {c : Word} {c0 c1 c2 c3 c4 : ℕ} (hc : c.toNat = lanes5 c0 c1 c2 c3 c4)
include hc

theorem bitsW (h0 : c0 < 2 ^ 32) (h1 : c1 < 2 ^ 32) (h2 : c2 < 2 ^ 32) (h3 : c3 < 2 ^ 32)
    (h4 : c4 < 2 ^ 32) : (c >>> 31 &&& 26959946673427741531515197488526605382048662297336849890248889466880#256).toNat =
      lanes5 (c0 / 2 ^ 31) (c1 / 2 ^ 31) (c2 / 2 ^ 31) (c3 / 2 ^ 31) (c4 / 2 ^ 31) := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hc,
    ← lanes5_bits h0 h1 h2 h3 h4]
  rfl

theorem signW (h0 : c0 < 2 ^ 32) (h1 : c1 < 2 ^ 32) (h2 : c2 < 2 ^ 32) (h3 : c3 < 2 ^ 32)
    (h4 : c4 < 2 ^ 32) (hz : c &&& 57896044632138071048499363270101552670898295023804999087140084780284237578240#256 = 0) :
    c0 / 2 ^ 31 = 0 ∧ c1 / 2 ^ 31 = 0 ∧ c2 / 2 ^ 31 = 0 ∧ c3 / 2 ^ 31 = 0 ∧ c4 / 2 ^ 31 = 0 := by
  refine lanes5_zero ?_
  have h := congrArg BitVec.toNat hz
  rw [BitVec.toNat_and, hc] at h
  have e : lanes5 c0 c1 c2 c3 c4 &&& 57896044632138071048499363270101552670898295023804999087140084780284237578240 = 0 := h
  rw [and_split 31, show 57896044632138071048499363270101552670898295023804999087140084780284237578240 % 2 ^ 31 = 0 from by norm_num,
    show 57896044632138071048499363270101552670898295023804999087140084780284237578240 / 2 ^ 31 = 26959946673427741531515197488526605382048662297336849890248889466880 from by norm_num, Nat.and_zero,
    lanes5_bits h0 h1 h2 h3 h4] at e
  omega

theorem mulPW (h0 : c0 ≤ 1) (h1 : c1 ≤ 1) (h2 : c2 ≤ 1) (h3 : c3 ≤ 1) (h4 : c4 ≤ 1) :
    (c * 2130706433#256).toNat = lanes5 (c0 * 2130706433) (c1 * 2130706433) (c2 * 2130706433) (c3 * 2130706433) (c4 * 2130706433) := by
  have e : (c * 2130706433#256).toNat = c.toNat * 2130706433 % 2 ^ 256 := by rw [BitVec.toNat_mul]; rfl
  rw [e, hc, lanes5_mul]
  exact Nat.mod_eq_of_lt (lanes5_lt (by omega) (by omega) (by omega) (by omega) (by omega))

theorem topW (h0 : c0 < 2 ^ 32) (h1 : c1 < 2 ^ 32) (h2 : c2 < 2 ^ 32) (h3 : c3 < 2 ^ 32)
    (h4 : c4 < 2 ^ 32) : (c &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256).toNat = lanes5 c0 c1 c2 c3 c4 := by
  have e : (c &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256).toNat = c.toNat &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600 := by rw [BitVec.toNat_and]; rfl
  rw [e, hc]
  exact and_top (c4 + 2 ^ 32 * c3 + 2 ^ 64 * c2 + 2 ^ 96 * c1 + 2 ^ 128 * c0)
    (by unfold lanes5; ring) (lanes5_lt h0 h1 h2 h3 h4)

end words

theorem sub_toNat {x y : Word} {X Y D : ℕ} (hx : x.toNat = X) (hy : y.toNat = Y)
    (h : D + Y = X) : (x - y).toNat = D := by
  have hX := x.isLt
  rw [BitVec.toNat_sub, hx, hy]
  omega

theorem sub_add_swap (x y c : Word) : x - y + c = x + c - y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  have hc := c.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add]
  omega

theorem lanes5_congr {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ} (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2)
    (h3 : a3 = b3) (h4 : a4 = b4) : lanes5 a0 a1 a2 a3 a4 = lanes5 b0 b1 b2 b3 b4 := by
  subst h0 h1 h2 h3 h4; rfl

theorem packed_lanes (x : EF) :
    (packed x).toNat = lanes5 x.c0.val x.c1.val x.c2.val x.c3.val x.c4.val := packed_toNat x

/-- `addLanes`, as the contracts compute it: the sum, less the prime in the lanes that reach
it. -/
def addW (x y : Word) : Word :=
  if (x + y + 452312821728632006638659744032470891714787547824814258031432022097081139200#256) &&& 57896044632138071048499363270101552670898295023804999087140084780284237578240#256 = 0 then (x + y) &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256
  else (x + y - (((x + y + 452312821728632006638659744032470891714787547824814258031432022097081139200#256) >>> 31) &&& 26959946673427741531515197488526605382048662297336849890248889466880#256) * 2130706433#256) &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256

/-- `subLanes`, as the contracts compute it: the difference and the prime, less the prime in
the lanes that did not borrow. -/
def subW (x y : Word) : Word :=
  if (x - y + 57896044632138071048499363270101552670898295023804999087140084780284237578240#256) &&& 57896044632138071048499363270101552670898295023804999087140084780284237578240#256 = 0 then (x - y + 57443731810409439041860703526069081779183507475980184829108652758187156439040#256) &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256
  else (x - y - (((x - y + 57896044632138071048499363270101552670898295023804999087140084780284237578240#256) >>> 31) &&& 26959946673427741531515197488526605382048662297336849890248889466880#256) * 2130706433#256 + 57443731810409439041860703526069081779183507475980184829108652758187156439040#256) &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256

section sums
variable {x y : Word} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ} (hx : x.toNat = lanes5 a0 a1 a2 a3 a4)
  (hy : y.toNat = lanes5 b0 b1 b2 b3 b4)
  (ha0 : a0 < 2130706433) (ha1 : a1 < 2130706433) (ha2 : a2 < 2130706433) (ha3 : a3 < 2130706433) (ha4 : a4 < 2130706433)
  (hb0 : b0 < 2130706433) (hb1 : b1 < 2130706433) (hb2 : b2 < 2130706433) (hb3 : b3 < 2130706433) (hb4 : b4 < 2130706433)
include hx hy ha0 ha1 ha2 ha3 ha4 hb0 hb1 hb2 hb3 hb4

theorem addW_toNat : (addW x y).toNat = lanes5 ((a0 + b0) % 2130706433) ((a1 + b1) % 2130706433) ((a2 + b2) % 2130706433) ((a3 + b3) % 2130706433) ((a4 + b4) % 2130706433) := by
  have hs : (x + y).toNat = lanes5 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) := by
    rw [add_toNat hx hy (by rw [lanes5_add]; exact lanes5_lt (by omega) (by omega) (by omega) (by omega) (by omega)), lanes5_add]
  have hC : (452312821728632006638659744032470891714787547824814258031432022097081139200#256).toNat = lanes5 16777215 16777215 16777215 16777215 16777215 := rfl
  have hc : (x + y + 452312821728632006638659744032470891714787547824814258031432022097081139200#256).toNat = lanes5 (a0 + b0 + 16777215) (a1 + b1 + 16777215) (a2 + b2 + 16777215) (a3 + b3 + 16777215) (a4 + b4 + 16777215) := by
    rw [add_toNat hs hC (by rw [lanes5_add]; exact lanes5_lt (by omega) (by omega) (by omega) (by omega) (by omega)), lanes5_add]
  unfold addW
  split
  · rename_i hz
    obtain ⟨z0, z1, z2, z3, z4⟩ := signW hc (by omega) (by omega) (by omega) (by omega) (by omega) hz
    rw [topW hs (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact lanes5_congr (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hm := mulPW (bitsW hc (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hd := sub_toNat (D := lanes5 ((a0 + b0) % 2130706433) ((a1 + b1) % 2130706433) ((a2 + b2) % 2130706433) ((a3 + b3) % 2130706433) ((a4 + b4) % 2130706433)) hs hm
      (by rw [lanes5_add]; exact lanes5_congr (by omega) (by omega) (by omega) (by omega) (by omega))
    rw [topW hd (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem subW_toNat : (subW x y).toNat =
    lanes5 ((2130706433 - b0 + a0) % 2130706433) ((2130706433 - b1 + a1) % 2130706433) ((2130706433 - b2 + a2) % 2130706433) ((2130706433 - b3 + a3) % 2130706433) ((2130706433 - b4 + a4) % 2130706433) := by
  have hM : (57896044632138071048499363270101552670898295023804999087140084780284237578240#256).toNat = lanes5 2147483648 2147483648 2147483648 2147483648 2147483648 := rfl
  have hP : (57443731810409439041860703526069081779183507475980184829108652758187156439040#256).toNat = lanes5 2130706433 2130706433 2130706433 2130706433 2130706433 := rfl
  have hc : (x - y + 57896044632138071048499363270101552670898295023804999087140084780284237578240#256).toNat = lanes5 (a0 + 2147483648 - b0) (a1 + 2147483648 - b1) (a2 + 2147483648 - b2) (a3 + 2147483648 - b3) (a4 + 2147483648 - b4) := by
    rw [sub_add_swap]
    exact sub_toNat (add_toNat hx hM (by rw [lanes5_add]; exact lanes5_lt (by omega) (by omega) (by omega) (by omega) (by omega))) hy
      (by rw [lanes5_add, lanes5_add]; exact lanes5_congr (by omega) (by omega) (by omega) (by omega) (by omega))
  have hd : (x - y + 57443731810409439041860703526069081779183507475980184829108652758187156439040#256).toNat = lanes5 (a0 + 2130706433 - b0) (a1 + 2130706433 - b1) (a2 + 2130706433 - b2) (a3 + 2130706433 - b3) (a4 + 2130706433 - b4) := by
    rw [sub_add_swap]
    exact sub_toNat (add_toNat hx hP (by rw [lanes5_add]; exact lanes5_lt (by omega) (by omega) (by omega) (by omega) (by omega))) hy
      (by rw [lanes5_add, lanes5_add]; exact lanes5_congr (by omega) (by omega) (by omega) (by omega) (by omega))
  unfold subW
  split
  · rename_i hz
    obtain ⟨z0, z1, z2, z3, z4⟩ := signW hc (by omega) (by omega) (by omega) (by omega) (by omega) hz
    rw [topW hd (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact lanes5_congr (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hm := mulPW (bitsW hc (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [sub_add_swap]
    have he := sub_toNat (D := lanes5 ((2130706433 - b0 + a0) % 2130706433) ((2130706433 - b1 + a1) % 2130706433) ((2130706433 - b2 + a2) % 2130706433) ((2130706433 - b3 + a3) % 2130706433) ((2130706433 - b4 + a4) % 2130706433)) hd hm
      (by rw [lanes5_add]; exact lanes5_congr (by omega) (by omega) (by omega) (by omega) (by omega))
    rw [topW he (by omega) (by omega) (by omega) (by omega) (by omega)]

end sums

/-- The contracts' addition is the extension's. -/
theorem addW_packed (a b : EF) : addW (packed a) (packed b) = packed (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [addW_toNat (packed_lanes a) (packed_lanes b) a.c0.isLt a.c1.isLt a.c2.isLt a.c3.isLt
    a.c4.isLt b.c0.isLt b.c1.isLt b.c2.isLt b.c3.isLt b.c4.isLt, packed_toNat]
  rfl

/-- The contracts' subtraction is the extension's. -/
theorem subW_packed (a b : EF) : subW (packed a) (packed b) = packed (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [subW_toNat (packed_lanes a) (packed_lanes b) a.c0.isLt a.c1.isLt a.c2.isLt a.c3.isLt
    a.c4.isLt b.c0.isLt b.c1.isLt b.c2.isLt b.c3.isLt b.c4.isLt, packed_toNat]
  rfl

/-! ## The contracts' functions -/

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- `mulPacked` gives the product. -/
theorem fun_mulPacked_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [mulW x y] m) : SCall R env fun_mulPacked [x, y] m Q := by
  refine SCall.intro ?_
  simp only [fun_mulPacked, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

/-- `addLanes` gives the sum. -/
theorem usr_addLanes_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [addW x y] m) : SCall R env usr_addLanes [x, y] m Q := by
  refine SCall.intro ?_
  simp only [usr_addLanes, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  · rename_i hz
    rw [bool_ne_zero, decide_eq_true_eq] at hz
    rwa [show addW x y = _ from ite_eq_left hz] at h
  · rename_i hz
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    rwa [show addW x y = _ from ite_eq_right hz] at h

/-- `subLanes` gives the difference. -/
theorem usr_subLanes_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW x y] m) : SCall R env usr_subLanes [x, y] m Q := by
  refine SCall.intro ?_
  simp only [usr_subLanes, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  · rename_i hz
    rw [bool_ne_zero, decide_eq_true_eq] at hz
    rwa [show subW x y = _ from ite_eq_left hz] at h
  · rename_i hz
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    rwa [show subW x y = _ from ite_eq_right hz] at h

/-! The same with one argument a constant, as the compiler specialized them. -/

theorem add_sub_rot (a x b : Word) : a + x - b = x - b + a := by bv_omega
theorem add_sub_swap (x a b : Word) : x + a - b = x - b + a := by bv_omega
theorem sub_sub_add (a x b c : Word) : a - x - b + c = a - (x + b) + c := by bv_omega

/-- `addLanes` with one on the left. -/
theorem usr_addLanes_47876_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [addW (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word) x] m) : SCall R env usr_addLanes_47876 [x] m Q := by
  refine SCall.intro ?_
  simp only [usr_addLanes_47876, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  all_goals rename_i hz
  all_goals unfold addW at h
  all_goals have ec : (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word) + x + 452312821728632006638659744032470891714787547824814258031432022097081139200#256 = x + 452312848688578673789299538699485978734418221461958680572004503200691388416#256 := by bv_omega
  all_goals rw [ec, add_sub_rot] at h
  · rw [bool_ne_zero, decide_eq_true_eq] at hz
    rw [ite_eq_left hz] at h
    exact h
  · rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    rw [ite_eq_right hz] at h
    exact h

/-- `addLanes` with one on the right. -/
theorem usr_addLanes_53450_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [addW x (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word)] m) : SCall R env usr_addLanes_53450 [x] m Q := by
  refine SCall.intro ?_
  simp only [usr_addLanes_53450, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  all_goals rename_i hz
  all_goals unfold addW at h
  all_goals have ec : x + (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word) + 452312821728632006638659744032470891714787547824814258031432022097081139200#256 = x + 452312848688578673789299538699485978734418221461958680572004503200691388416#256 := by bv_omega
  all_goals rw [ec, add_sub_swap] at h
  · rw [bool_ne_zero, decide_eq_true_eq] at hz
    rw [ite_eq_left hz] at h
    exact h
  · rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    rw [ite_eq_right hz] at h
    exact h

/-- `addLanes` with zero on the left. -/
theorem usr_addLanes_40873_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [addW 0#256 x] m) : SCall R env usr_addLanes_40873 [x] m Q := by
  refine SCall.intro ?_
  simp only [usr_addLanes_40873, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  all_goals rename_i hz
  all_goals unfold addW at h
  all_goals rw [BitVec.zero_add] at h
  · rw [bool_ne_zero, decide_eq_true_eq] at hz
    rw [ite_eq_left hz] at h
    exact h
  · rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    rw [ite_eq_right hz] at h
    exact h

/-- `subLanes` from one. -/
theorem usr_subLanes_48210_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word) x] m) : SCall R env usr_subLanes_48210 [x] m Q := by
  refine SCall.intro ?_
  simp only [usr_subLanes_48210, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  all_goals rename_i hz
  all_goals unfold subW at h
  all_goals rw [sub_sub_add] at h
  · rw [bool_ne_zero, decide_eq_true_eq] at hz
    rw [ite_eq_left hz] at h
    exact h
  · rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    rw [ite_eq_right hz] at h
    exact h

/-- `subLanes` from zero. -/
theorem usr_subLanes_54318_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW 0#256 x] m) : SCall R env usr_subLanes_54318 [x] m Q := by
  refine SCall.intro ?_
  simp only [usr_subLanes_54318, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  all_goals rename_i hz
  all_goals unfold subW at h
  all_goals rw [sub_sub_add] at h
  · rw [bool_ne_zero, decide_eq_true_eq] at hz
    rw [ite_eq_left hz] at h
    exact h
  · rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    rw [ite_eq_right hz] at h
    exact h

/-- `subLanes` of one. -/
theorem usr_subLanes_47875_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW x (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word)] m) : SCall R env usr_subLanes_47875 [x] m Q := by
  refine SCall.intro ?_
  simp only [usr_subLanes_47875, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  all_goals rename_i hz
  all_goals unfold subW at h
  all_goals have ec : x - (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word) + 57896044632138071048499363270101552670898295023804999087140084780284237578240#256 = x + 57896044605178124381348723475434537583878664350167854664599512299180627329024#256 := by bv_omega
  all_goals have e1 : x - (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word) + 57443731810409439041860703526069081779183507475980184829108652758187156439040#256 = x + 57443731783449492374710063731402066692163876802343040406568080277083546189824#256 := by bv_omega
  all_goals have e2 : ∀ b : Word, x - (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word) - b + 57443731810409439041860703526069081779183507475980184829108652758187156439040#256 = x - b + 57443731783449492374710063731402066692163876802343040406568080277083546189824#256 := fun b => by bv_omega
  all_goals rw [ec, e2, e1] at h
  · rw [bool_ne_zero, decide_eq_true_eq] at hz
    rw [ite_eq_left hz] at h
    exact h
  · rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    rw [ite_eq_right hz] at h
    exact h

theorem toNat_and32 (x : Word) : (x &&& 4294967295#256).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, ← and_low32]; rfl

/-- Five words of 32 bits put in a word's lanes. -/
theorem assemble {w0 w1 w2 w3 w4 : Word} {r0 r1 r2 r3 r4 : ℕ} (e0 : w0.toNat = r0) (e1 : w1.toNat = r1)
    (e2 : w2.toNat = r2) (e3 : w3.toNat = r3) (e4 : w4.toNat = r4) (h0 : r0 < 2 ^ 32)
    (h1 : r1 < 2 ^ 32) (h2 : r2 < 2 ^ 32) (h3 : r3 < 2 ^ 32) (h4 : r4 < 2 ^ 32) :
    (w0 <<< 224 ||| w1 <<< 192 ||| (w2 <<< 160 ||| w3 <<< 128) ||| w4 <<< 96).toNat =
      lanes5 r0 r1 r2 r3 r4 := by
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e0, e1, e2, e3, e4]
  rw [Nat.mod_eq_of_lt (show r0 * 2 ^ 224 < 2 ^ 256 by have := h0; omega),
    Nat.mod_eq_of_lt (show r1 * 2 ^ 192 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show r2 * 2 ^ 160 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show r3 * 2 ^ 128 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show r4 * 2 ^ 96 < 2 ^ 256 by omega)]
  exact or_lanes h1 h2 h3 h4

/-- A word's lanes, read. -/
theorem lanes_read {x : Word} {a0 a1 a2 a3 a4 : ℕ} (hx : x.toNat = lanes5 a0 a1 a2 a3 a4)
    (h1 : a1 < 2 ^ 32) (h2 : a2 < 2 ^ 32) (h3 : a3 < 2 ^ 32) (h4 : a4 < 2 ^ 32) :
    (x >>> 224).toNat = a0 ∧ (x >>> 192 &&& 4294967295#256).toNat = a1 ∧ (x >>> 160 &&& 4294967295#256).toNat = a2 ∧ (x >>> 128 &&& 4294967295#256).toNat = a3 ∧ (x >>> 96 &&& 4294967295#256).toNat = a4 := by
  simp only [toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hx]
  unfold lanes5
  omega

theorem ofNat_modP (n : ℕ) : (BitVec.ofNat 256 (n % 2130706433)).toNat = n % 2130706433 := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## A base-field scalar -/

/-- `mulBase`, as the contracts compute it: each lane's product with the scalar, reduced. -/
def scalarW (s : ℕ) (x : Word) : Word :=
  BitVec.ofNat 256 ((x >>> 224).toNat * s % 2130706433) <<< 224 |||
      BitVec.ofNat 256 ((x >>> 192 &&& 4294967295#256).toNat * s % 2130706433) <<< 192 |||
    (BitVec.ofNat 256 ((x >>> 160 &&& 4294967295#256).toNat * s % 2130706433) <<< 160 |||
      BitVec.ofNat 256 ((x >>> 128 &&& 4294967295#256).toNat * s % 2130706433) <<< 128) |||
    BitVec.ofNat 256 ((x >>> 96 &&& 4294967295#256).toNat * s % 2130706433) <<< 96

theorem scalarW_toNat {x : Word} {a0 a1 a2 a3 a4 : ℕ} (hx : x.toNat = lanes5 a0 a1 a2 a3 a4)
    (h1 : a1 < 2 ^ 32) (h2 : a2 < 2 ^ 32) (h3 : a3 < 2 ^ 32) (h4 : a4 < 2 ^ 32) (s : ℕ) :
    (scalarW s x).toNat =
      lanes5 (a0 * s % 2130706433) (a1 * s % 2130706433) (a2 * s % 2130706433) (a3 * s % 2130706433) (a4 * s % 2130706433) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := lanes_read hx h1 h2 h3 h4
  unfold scalarW
  rw [e0, e1, e2, e3, e4]
  exact assemble (ofNat_modP _) (ofNat_modP _) (ofNat_modP _) (ofNat_modP _) (ofNat_modP _)
    (by omega) (by omega) (by omega) (by omega) (by omega)

theorem ofBase_mul (s : F) (e : EF) :
    EF.ofBase s * e = ⟨s * e.c0, s * e.c1, s * e.c2, s * e.c3, s * e.c4⟩ := by
  show EF.mk (s * e.c0 + (0 * e.c4 + 0 * e.c3 + 0 * e.c2 + 0 * e.c1) - 0 * e.c4)
    (s * e.c1 + 0 * e.c0 + (0 * e.c4 + 0 * e.c3 + 0 * e.c2))
    (s * e.c2 + 0 * e.c1 + 0 * e.c0 - (0 * e.c4 + 0 * e.c3 + 0 * e.c2 + 0 * e.c1) +
      (0 * e.c4 + 0 * e.c3) + 0 * e.c4)
    (s * e.c3 + 0 * e.c2 + 0 * e.c1 + 0 * e.c0 - (0 * e.c4 + 0 * e.c3 + 0 * e.c2) + 0 * e.c4)
    (s * e.c4 + 0 * e.c3 + 0 * e.c2 + 0 * e.c1 + 0 * e.c0 - (0 * e.c4 + 0 * e.c3)) = _
  congr 1 <;> ring

theorem lt32 (z : F) : z.val < 2 ^ 32 := lt_trans (lt31 z) (by norm_num)

/-- The contracts' product with a base-field scalar is the extension's. -/
theorem scalarW_packed (s : F) (e : EF) : scalarW s.val (packed e) = packed (EF.ofBase s * e) := by
  apply BitVec.eq_of_toNat_eq
  rw [scalarW_toNat (packed_lanes e) (lt32 _) (lt32 _) (lt32 _) (lt32 _), ofBase_mul,
    packed_lanes]
  exact lanes5_congr (by rw [Nat.mul_comm]; rfl) (by rw [Nat.mul_comm]; rfl) (by rw [Nat.mul_comm]; rfl) (by rw [Nat.mul_comm]; rfl) (by rw [Nat.mul_comm]; rfl)

theorem fun_mulBase_53359_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [scalarW 2 x] m) : SCall R env fun_mulBase_53359 [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_mulBase_53359, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

theorem fun_mulBase_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [scalarW 4 x] m) : SCall R env fun_mulBase [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_mulBase, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

theorem fun_mulBase_53363_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [scalarW 8 x] m) : SCall R env fun_mulBase_53363 [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_mulBase_53363, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

theorem fun_mulBase_53366_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [scalarW 16 x] m) : SCall R env fun_mulBase_53366 [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_mulBase_53366, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

theorem fun_mulBase_53419_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [scalarW 32 x] m) : SCall R env fun_mulBase_53419 [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_mulBase_53419, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

theorem fun_mulBase_53421_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [scalarW 64 x] m) : SCall R env fun_mulBase_53421 [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_mulBase_53421, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

theorem fun_mulBase_53489_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [scalarW 1065353217 x] m) : SCall R env fun_mulBase_53489 [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_mulBase_53489, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

/-! ## What a word must be to hold an element -/

/-- `fromBase` gives a base-field element's place in the extension, and takes no other
word. -/
theorem fun_fromBase_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : x < 2130706433#256 → Q [x <<< 224] m) : SCall R env fun_fromBase [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_fromBase, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
  exact h hz

theorem fromBase_packed (n : F) : BitVec.ofNat 256 n.val <<< 224 = packed (EF.ofBase n) := by
  apply BitVec.eq_of_toNat_eq
  have h := lt31 n
  rw [packed_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  show n.val % 2 ^ 256 * 2 ^ 224 % 2 ^ 256 =
    n.val * 2 ^ 224 + 0 * 2 ^ 192 + 0 * 2 ^ 160 + 0 * 2 ^ 128 + 0 * 2 ^ 96
  omega

/-- What `validatePacked` asks of a word: nothing below the lanes, and each lane below the
prime. -/
def validW (x : Word) : Prop :=
  x &&& 79228162514264337593543950335#256 ||| x &&& 57896044632138071048499363270101552670898295023804999087140084780284237578240#256 ||| ((x &&& 57896044605178124375071621738586355182371689641756336789803234890035348111360#256) + 452312821728632006638659744032470891714787547824814258031432022097081139200#256) &&& 57896044632138071048499363270101552670898295023804999087140084780284237578240#256 = 0

theorem fun_validatePacked_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : validW x → Q [] m) : SCall R env fun_validatePacked [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_validatePacked, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  rename_i hz
  rw [bool_ne_zero, decide_eq_true_eq] at hz
  exact h hz

theorem low_step {a : ℕ} (r c : ℕ) (ha : a < 2 ^ 32) :
    (a + 2 ^ 32 * r) &&& (2147483647 + 2 ^ 32 * c) = a % 2 ^ 31 + 2 ^ 32 * (r &&& c) := by
  rw [and_split 32, show (a + 2 ^ 32 * r) % 2 ^ 32 = a from by omega,
    show (a + 2 ^ 32 * r) / 2 ^ 32 = r from by omega,
    show (2147483647 + 2 ^ 32 * c) % 2 ^ 32 = 2 ^ 31 - 1 from by omega,
    show (2147483647 + 2 ^ 32 * c) / 2 ^ 32 = c from by omega, Nat.and_two_pow_sub_one_eq_mod]

/-- Each lane without its top bit. -/
theorem lanes5_low31 {a0 a1 a2 a3 a4 : ℕ} (h0 : a0 < 2 ^ 32) (h1 : a1 < 2 ^ 32) (h2 : a2 < 2 ^ 32)
    (h3 : a3 < 2 ^ 32) (h4 : a4 < 2 ^ 32) : lanes5 a0 a1 a2 a3 a4 &&& 57896044605178124375071621738586355182371689641756336789803234890035348111360 =
      lanes5 (a0 % 2 ^ 31) (a1 % 2 ^ 31) (a2 % 2 ^ 31) (a3 % 2 ^ 31) (a4 % 2 ^ 31) := by
  have e : lanes5 a0 a1 a2 a3 a4 = 2 ^ 96 * (a4 + 2 ^ 32 * (a3 + 2 ^ 32 * (a2 + 2 ^ 32 *
      (a1 + 2 ^ 32 * (a0 + 2 ^ 32 * 0))))) := by
    unfold lanes5; ring
  rw [e, and_split 96, show 57896044605178124375071621738586355182371689641756336789803234890035348111360 % 2 ^ 96 = 0 from by norm_num,
    show 57896044605178124375071621738586355182371689641756336789803234890035348111360 / 2 ^ 96 = 2147483647 + 2 ^ 32 * (2147483647 + 2 ^ 32 * (2147483647 + 2 ^ 32 *
      (2147483647 + 2 ^ 32 * (2147483647 + 2 ^ 32 * 0)))) from by norm_num, Nat.and_zero,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2 ^ 96), low_step _ _ h4, low_step _ _ h3,
    low_step _ _ h2, low_step _ _ h1, low_step _ _ h0]
  unfold lanes5
  simp only [Nat.and_zero]
  ring

/-- A word that `validatePacked` takes holds an element. -/
theorem validW_packed {x : Word} (h : validW x) : ∃ e : EF, x = packed e := by
  unfold validW at h
  obtain ⟨h12, h3⟩ := BitVec.or_eq_zero_iff.mp h
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.mp h12
  have hlow : x.toNat % 2 ^ 96 = 0 := by
    have e := congrArg BitVec.toNat h1
    rw [BitVec.toNat_and] at e
    have e' : x.toNat &&& (2 ^ 96 - 1) = 0 := e
    rwa [Nat.and_two_pow_sub_one_eq_mod] at e'
  have hX := x.isLt
  have hx : x.toNat = lanes5 (x.toNat / 2 ^ 224) (x.toNat / 2 ^ 192 % 2 ^ 32)
      (x.toNat / 2 ^ 160 % 2 ^ 32) (x.toNat / 2 ^ 128 % 2 ^ 32) (x.toNat / 2 ^ 96 % 2 ^ 32) := by
    unfold lanes5; omega
  obtain ⟨l0, l1, l2, l3, l4, hx, b0, b1, b2, b3, b4⟩ : ∃ l0 l1 l2 l3 l4,
      x.toNat = lanes5 l0 l1 l2 l3 l4 ∧ l0 < 2 ^ 32 ∧ l1 < 2 ^ 32 ∧ l2 < 2 ^ 32 ∧ l3 < 2 ^ 32 ∧
        l4 < 2 ^ 32 :=
    ⟨_, _, _, _, _, hx, by omega, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num),
      Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩
  obtain ⟨z0, z1, z2, z3, z4⟩ := signW hx b0 b1 b2 b3 b4 h2
  have h7 : (x &&& 57896044605178124375071621738586355182371689641756336789803234890035348111360#256).toNat = lanes5 l0 l1 l2 l3 l4 := by
    have e : (x &&& 57896044605178124375071621738586355182371689641756336789803234890035348111360#256).toNat = x.toNat &&& 57896044605178124375071621738586355182371689641756336789803234890035348111360 := by rw [BitVec.toNat_and]; rfl
    rw [e, hx, lanes5_low31 b0 b1 b2 b3 b4]
    exact lanes5_congr (by omega) (by omega) (by omega) (by omega) (by omega)
  have hC : (452312821728632006638659744032470891714787547824814258031432022097081139200#256).toNat = lanes5 16777215 16777215 16777215 16777215 16777215 := rfl
  have hc : ((x &&& 57896044605178124375071621738586355182371689641756336789803234890035348111360#256) + 452312821728632006638659744032470891714787547824814258031432022097081139200#256).toNat = lanes5 (l0 + 16777215) (l1 + 16777215) (l2 + 16777215) (l3 + 16777215) (l4 + 16777215) := by
    rw [add_toNat h7 hC (by rw [lanes5_add]; exact lanes5_lt (by omega) (by omega) (by omega) (by omega) (by omega)), lanes5_add]
  obtain ⟨y0, y1, y2, y3, y4⟩ := signW hc (by omega) (by omega) (by omega) (by omega) (by omega) h3
  refine ⟨⟨⟨l0, by show l0 < 2130706433; omega⟩, ⟨l1, by show l1 < 2130706433; omega⟩, ⟨l2, by show l2 < 2130706433; omega⟩, ⟨l3, by show l3 < 2130706433; omega⟩, ⟨l4, by show l4 < 2130706433; omega⟩⟩,
    BitVec.eq_of_toNat_eq ?_⟩
  rw [packed_lanes]
  exact hx

/-! ## The square -/

/-- `squarePacked`, as the contracts compute it: `mulPacked` with the cross product taken once
and doubled by the shifts. -/
def squareW (x : Word) : Word :=
  let ae := x >>> 96 &&& 1461501636990620551361974531748726005748293697535#256
  let ao := x >>> 128 &&& 1461501636990620551361974531748726005748293697535#256
  let even := ae * ae
  let odd := ao * ao
  let p := ae * ao
  let c5 := p >>> 63 &&& 18446744073709551615#256
  let c6 := (even >>> 64 &&& 18446744073709551615#256) + (odd &&& 18446744073709551615#256)
  let c7 := p <<< 1 &&& 18446744073709551615#256
  let c8 := even &&& 18446744073709551615#256
  ((x >>> 224 * x >>> 224 + c5 + (73210515576894521344#256 - c8)) % 2130706433#256) <<< 224 |||
      (((p >>> 191 &&& 18446744073709551615#256) + c6) % 2130706433#256) <<< 192 |||
    (((even >>> 192 + odd >>> 128 + (73210515576894521344#256 - c5) + c7 + c8) % 2130706433#256) <<< 160 |||
      (((p >>> 127 &&& 18446744073709551615#256) + (73210515576894521344#256 - c6) + c8) % 2130706433#256) <<< 128) |||
    (((even >>> 128 &&& 18446744073709551615#256) + (odd >>> 64 &&& 18446744073709551615#256) + (73210515576894521344#256 - c7)) % 2130706433#256) <<< 96

theorem dbl64 (p : Word) : (p + p) >>> 64 &&& 18446744073709551615#256 = p >>> 63 &&& 18446744073709551615#256 := by
  apply BitVec.eq_of_toNat_eq
  have hp := p.isLt
  rw [toNat_and64, toNat_and64, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
  omega

theorem dbl0 (p : Word) : (p + p) &&& 18446744073709551615#256 = p <<< 1 &&& 18446744073709551615#256 := by
  apply BitVec.eq_of_toNat_eq
  have hp := p.isLt
  rw [toNat_and64, toNat_and64, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
  omega

theorem dbl192 (p : Word) : (p + p) >>> 192 = p >>> 191 &&& 18446744073709551615#256 := by
  apply BitVec.eq_of_toNat_eq
  have hp := p.isLt
  rw [toNat_and64, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
  omega

theorem dbl128 (p : Word) : (p + p) >>> 128 &&& 18446744073709551615#256 = p >>> 127 &&& 18446744073709551615#256 := by
  apply BitVec.eq_of_toNat_eq
  have hp := p.isLt
  rw [toNat_and64, toNat_and64, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
  omega

theorem squareW_eq (x : Word) : squareW x = mulW x x := by
  simp only [squareW, mulW, mulOut]
  generalize x >>> 96 &&& 1461501636990620551361974531748726005748293697535#256 = ae
  generalize x >>> 128 &&& 1461501636990620551361974531748726005748293697535#256 = ao
  rw [BitVec.mul_comm ao ae, dbl64, dbl0, dbl192, dbl128]

/-- The contracts' square is the extension's. -/
theorem squareW_packed (e : EF) : squareW (packed e) = packed (e * e) := by
  rw [squareW_eq, mulW_packed]

/-- `squarePacked` gives the square. -/
theorem fun_squarePacked_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [squareW x] m) : SCall R env fun_squarePacked [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_squarePacked, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

end ZkEvm
