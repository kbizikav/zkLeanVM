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
(`fun_mulPacked_spec`), and it is the extension's product (`mulW_packed`).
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

end ZkEvm
