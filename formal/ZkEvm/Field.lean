module

public import ZkEvm.Code
public import ZkLeanVM.Evm.Logic
public import ZkLeanVM.Field

@[expose] public section

/-!
# The contracts' field arithmetic

An extension element occupies the high five 32-bit lanes of a word (`packed`).
`ProductLanes.read` accounts for the carry when the compiler combines two of the
64-bit lane products. `fun_mulPacked_spec` identifies the result of the Yul code
with `mulW`, and `mulW_packed` proves that this is the extension product.
The same correspondence holds for addition, subtraction and squaring. The inlined
uses of `scalarW` and `fromBase_packed` are proved in Scalar and FromBase.
`validW_packed` recovers an element from any word that passes the validity check.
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

/-- Keep the third 64-bit lane in place for reduction by the shifted modulus. -/
theorem and128 (x : Word) :
    x &&& 6277101735386680763495507056286727952638980837032266301440#256 =
      (x >>> 128 &&& 18446744073709551615#256) <<< 128 := by
  rw [BitVec.shiftLeft_and_distrib, BitVec.shiftLeft_ushiftRight, BitVec.and_assoc]
  rfl

/-- The low lane of `combined` cannot carry. Its middle lane may carry, so the high
contribution is subtracted as a whole before reducing the middle coefficient. -/
def mulOut (t even odd cross : Word) : Word :=
  let c5 := cross >>> 64 &&& 18446744073709551615#256
  let combined := even >>> 64 + odd
  let c6 := combined &&& 18446744073709551615#256
  let c7 := cross &&& 18446744073709551615#256
  let c8 := even &&& 18446744073709551615#256
  let hi := even >>> 192 + odd >>> 128
  let mid := combined >>> 64 - hi <<< 64
  ((t + c5 + (73210515576894521344#256 - c8)) % 2130706433#256) <<< 224 |||
      ((cross >>> 192 + c6) % 2130706433#256) <<< 192 |||
    (((hi + (73210515576894521344#256 - c5) + c7 + c8) % 2130706433#256) <<< 160 |||
      (((cross &&& 6277101735386680763495507056286727952638980837032266301440#256) +
        ((73210515576894521344#256 - c6) + c8) <<< 128) %
          725041828234909986498547735943718136714203496448#256)) |||
    ((mid + (73210515576894521344#256 - c7)) % 2130706433#256) <<< 96

/-- Shared word products for multiplication, multiply-add and equality evaluation. -/
structure Products where
  t : Word
  even : Word
  odd : Word
  cross : Word

def products (a b : Word) : Products :=
  let ae := a >>> 96 &&& 1461501636990620551361974531748726005748293697535#256
  let ao := a >>> 128 &&& 1461501636990620551361974531748726005748293697535#256
  let be := b >>> 96 &&& 1461501636990620551361974531748726005748293697535#256
  let bo := b >>> 128 &&& 1461501636990620551361974531748726005748293697535#256
  ⟨a >>> 224 * b >>> 224, ae * be, ao * bo, ae * bo + ao * be⟩

def Products.reduce (w : Products) : Word := mulOut w.t w.even w.odd w.cross

/-- `mulPacked`, as the contracts compute it. -/
def mulW (a b : Word) : Word := (products a b).reduce

/-- Each convolution coefficient fits its lane before reduction. The one sum
masked directly from the combined word also has to fit, independently of its terms. -/
structure ProductLanes (w : Products) (T E0 E1 E2 E3 O0 O1 O2 C0 C1 C2 C3 : ℕ) : Prop where
  ht : w.t.toNat = T
  he : w.even.toNat = E0 + 2 ^ 64 * E1 + 2 ^ 128 * E2 + 2 ^ 192 * E3
  ho : w.odd.toNat = O0 + 2 ^ 64 * O1 + 2 ^ 128 * O2
  hc : w.cross.toNat = C0 + 2 ^ 64 * C1 + 2 ^ 128 * C2 + 2 ^ 192 * C3
  hT : T < 2 ^ 64
  hE0 : E0 < 2 ^ 64
  hE1 : E1 < 2 ^ 64
  hE2 : E2 < 2 ^ 64
  hE3 : E3 < 2 ^ 64
  hO0 : O0 < 2 ^ 64
  hO1 : O1 < 2 ^ 64
  hO2 : O2 < 2 ^ 64
  hC0 : C0 < 2 ^ 64
  hC1 : C1 < 2 ^ 64
  hC2 : C2 < 2 ^ 64
  hC3 : C3 < 2 ^ 64
  h6 : E1 + O0 < 2 ^ 64

/-- The lanes used by both multiplication and the fused equality polynomial. -/
theorem ProductLanes.read {w : Products} {T E0 E1 E2 E3 O0 O1 O2 C0 C1 C2 C3 : ℕ}
    (hw : ProductLanes w T E0 E1 E2 E3 O0 O1 O2 C0 C1 C2 C3) :
    (w.even &&& 18446744073709551615#256).toNat = E0 ∧
    (w.cross &&& 18446744073709551615#256).toNat = C0 ∧
    (w.cross >>> 64 &&& 18446744073709551615#256).toNat = C1 ∧
    (w.cross >>> 128 &&& 18446744073709551615#256).toNat = C2 ∧
    (w.cross >>> 192).toNat = C3 ∧
    (w.even >>> 64 + w.odd &&& 18446744073709551615#256).toNat = E1 + O0 ∧
    (w.even >>> 192 + w.odd >>> 128).toNat = E3 + O2 ∧
    ((w.even >>> 64 + w.odd) >>> 64 - (w.even >>> 192 + w.odd >>> 128) <<< 64).toNat =
      E2 + O1 := by
  rcases w with ⟨t, even, odd, cross⟩
  rcases hw with ⟨ht, he, ho, hc, hT, hE0, hE1, hE2, hE3, hO0, hO1, hO2, hC0, hC1, hC2, hC3, h6⟩
  simp only at ht he ho hc ⊢
  have e0 : (even &&& 18446744073709551615#256).toNat = E0 := by
    rw [toNat_and64, he]; exact lane0 _ _ _ hE0
  have e3 : (even >>> 192).toNat = E3 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, he]; exact lane3 _ hE0 hE1 hE2
  have o2 : (odd >>> 128).toNat = O2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ho]; exact lane2' _ hO0 hO1
  have k0 : (cross &&& 18446744073709551615#256).toNat = C0 := by
    rw [toNat_and64, hc]; exact lane0 _ _ _ hC0
  have k1 : (cross >>> 64 &&& 18446744073709551615#256).toNat = C1 := by
    rw [toNat_and64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hc]; exact lane1 _ _ hC0 hC1
  have k2 : (cross >>> 128 &&& 18446744073709551615#256).toNat = C2 := by
    rw [toNat_and64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hc]; exact lane2 _ hC0 hC1 hC2
  have k3 : (cross >>> 192).toNat = C3 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hc]; exact lane3 _ hC0 hC1 hC2
  let combined := even >>> 64 + odd
  have hcombined : combined.toNat = E1 + O0 + 2 ^ 64 * (E2 + O1) + 2 ^ 128 * (E3 + O2) := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, he, ho]
    omega
  have hc6 : (combined &&& 18446744073709551615#256).toNat = E1 + O0 := by rw [toNat_and64, hcombined]; omega
  let hi := even >>> 192 + odd >>> 128
  have hhi : hi.toNat = E3 + O2 := add_toNat e3 o2 (by omega)
  have hmid : (combined >>> 64 - hi <<< 64).toNat = E2 + O1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hcombined, hhi]
    omega
  exact ⟨e0, k0, k1, k2, k3, hc6, hhi, hmid⟩

set_option maxHeartbeats 500000 in
theorem mulOut_toNat {w : Products} {T E0 E1 E2 E3 O0 O1 O2 C0 C1 C2 C3 : ℕ}
    (hw : ProductLanes w T E0 E1 E2 E3 O0 O1 O2 C0 C1 C2 C3) :
    w.reduce.toNat =
      (T + C1 + (73210515576894521344 - E0)) % 2130706433 * 2 ^ 224 + (C3 + (E1 + O0)) % 2130706433 * 2 ^ 192 +
      (E3 + O2 + (73210515576894521344 - C1) + C0 + E0) % 2130706433 * 2 ^ 160 +
      (C2 + (73210515576894521344 - (E1 + O0)) + E0) % 2130706433 * 2 ^ 128 +
      (E2 + O1 + (73210515576894521344 - C0)) % 2130706433 * 2 ^ 96 := by
  rcases w with ⟨t, even, odd, cross⟩
  obtain ⟨hc8, k0, k1, k2, k3, hc6, hhi, hmid⟩ := hw.read
  rcases hw with ⟨ht, he, ho, hc, hT, hE0, hE1, hE2, hE3, hO0, hO1, hO2, hC0, hC1, hC2, hC3, h6⟩
  simp only [Products.reduce] at *
  unfold mulOut
  extract_lets c5 combined c6 c7 c8 hi mid
  have hL0 : ((t + c5 + (73210515576894521344#256 - c8)) % 2130706433#256).toNat = (T + C1 + (73210515576894521344 - E0)) % 2130706433 := by
    rw [toNat_modP, add_toNat (add_toNat ht k1 (by omega)) (subK_toNat hc8 (by omega))
      (by omega)]
  have hL1 : ((cross >>> 192 + c6) % 2130706433#256).toNat = (C3 + (E1 + O0)) % 2130706433 := by
    rw [toNat_modP, add_toNat k3 hc6 (by omega)]
  have hL2 : ((hi + (73210515576894521344#256 - c5) + c7 + c8) % 2130706433#256).toNat =
      (E3 + O2 + (73210515576894521344 - C1) + C0 + E0) % 2130706433 := by
    rw [toNat_modP, add_toNat (add_toNat (add_toNat hhi
      (subK_toNat k1 (by omega)) (by omega)) k0 (by omega)) hc8 (by omega)]
  have hL3 : (((cross &&& 6277101735386680763495507056286727952638980837032266301440#256) +
        ((73210515576894521344#256 - c6) + c8) <<< 128) %
          725041828234909986498547735943718136714203496448#256).toNat =
      (C2 + (73210515576894521344 - (E1 + O0)) + E0) % 2130706433 * 2 ^ 128 := by
    rw [and128, BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, k2,
      add_toNat (subK_toNat hc6 (by omega)) hc8 (by omega), ← Nat.mul_mod_mul_right]
    refine congrArg (fun z : ℕ => z % (2130706433 * 2 ^ 128)) ?_
    clear * - hC2 hE0 h6
    omega
  have hL4 : ((mid + (73210515576894521344#256 - c7)) % 2130706433#256).toNat =
      (E2 + O1 + (73210515576894521344 - C0)) % 2130706433 := by
    rw [toNat_modP, add_toNat hmid (subK_toNat k0 (by omega)) (by omega)]
  simp only [BitVec.toNat_or, hL3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hL0, hL1, hL2, hL4]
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
    Nat.mod_eq_of_lt (show l4 * 2 ^ 96 < 2 ^ 256 by omega)]
  exact or_lanes b1 b2 b3 b4

/-- The three packed products and the separate constant term do not carry between lanes. -/
theorem products_lanes {a b : Word} {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : ℕ}
    (ha : a.toNat = x0 * 2 ^ 224 + x1 * 2 ^ 192 + x2 * 2 ^ 160 + x3 * 2 ^ 128 + x4 * 2 ^ 96)
    (hb : b.toNat = y0 * 2 ^ 224 + y1 * 2 ^ 192 + y2 * 2 ^ 160 + y3 * 2 ^ 128 + y4 * 2 ^ 96)
    (hx0 : x0 < 2 ^ 31) (hx1 : x1 < 2 ^ 31) (hx2 : x2 < 2 ^ 31) (hx3 : x3 < 2 ^ 31)
    (hx4 : x4 < 2 ^ 31) (hy0 : y0 < 2 ^ 31) (hy1 : y1 < 2 ^ 31) (hy2 : y2 < 2 ^ 31)
    (hy3 : y3 < 2 ^ 31) (hy4 : y4 < 2 ^ 31) :
    ProductLanes (products a b) (x0 * y0)
      (x4 * y4) (x4 * y2 + x2 * y4) (x4 * y0 + x2 * y2 + x0 * y4) (x2 * y0 + x0 * y2)
      (x3 * y3) (x3 * y1 + x1 * y3) (x1 * y1)
      (x4 * y3 + x3 * y4) ((x4 * y1 + x2 * y3) + (x3 * y2 + x1 * y4))
      ((x2 * y1 + x0 * y3) + (x3 * y0 + x1 * y2)) (x0 * y1 + x1 * y0) := by
  unfold products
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
  exact ⟨ht, heven, hodd, hcross, w1 (pb hx0 hy0), w1 (pb hx4 hy4), w2 (s2 (pb hx4 hy2) (pb hx2 hy4)),
    (s3 (pb hx4 hy0) (pb hx2 hy2) (pb hx0 hy4)), (w2 (s2 (pb hx2 hy0) (pb hx0 hy2))), (w1 (pb hx3 hy3)), (w2 (s2 (pb hx3 hy1) (pb hx1 hy3))),
    (w1 (pb hx1 hy1)), (w2 (s2 (pb hx4 hy3) (pb hx3 hy4))), (s22 (s2 (pb hx4 hy1) (pb hx2 hy3)) (s2 (pb hx3 hy2) (pb hx1 hy4))),
    (s22 (s2 (pb hx2 hy1) (pb hx0 hy3)) (s2 (pb hx3 hy0) (pb hx1 hy2))), (w2 (s2 (pb hx0 hy1) (pb hx1 hy0))),
    (s3 (pb hx4 hy2) (pb hx2 hy4) (pb hx3 hy3))⟩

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
  exact mulOut_toNat (products_lanes ha hb hx0 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4)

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

/-- The selected lanes in `c` need one subtraction of the field modulus. -/
def corrected (v c : Word) : Word :=
  (v - (c >>> 31 &&& 26959946673427741531515197488526605382048662297336849890248889466880#256) * 2130706433#256) &&&
    115792089237316195423570985008687907853269984665561335876943319670319585689600#256

private theorem top96 (x : Word) : (x &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256).toNat =
    x.toNat / 2 ^ 96 * 2 ^ 96 := by
  have e : x &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256 = x >>> 96 <<< 96 := by
    rw [BitVec.shiftLeft_ushiftRight]; rfl
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt)]

/-- The correction has 96 low zero bits. Masking off those bits commutes with
subtracting it, even if the intermediate word wraps. -/
theorem corrected_mask (v c : Word) :
    corrected v c = (v &&& ~~~79228162514264337593543950335#256) -
      (c >>> 31 &&& 26959946673427741531515197488526605382048662297336849890248889466880#256) * 2130706433#256 := by
  let z := c >>> 31 &&& 26959946673427741531515197488526605382048662297336849890248889466880#256
  have hz : z.toNat % 2 ^ 96 = 0 := by
    rw [BitVec.toNat_and, Nat.and_mod_two_pow,
      show (26959946673427741531515197488526605382048662297336849890248889466880#256).toNat % 2 ^ 96 = 0 from rfl, Nat.and_zero]
  unfold corrected
  rw [show ~~~79228162514264337593543950335#256 = 115792089237316195423570985008687907853269984665561335876943319670319585689600#256 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [top96, BitVec.toNat_sub, BitVec.toNat_sub, top96, BitVec.toNat_mul]
  have hv := v.isLt
  have h := z.isLt
  rw [show (2130706433#256).toNat = 2130706433 from rfl]
  unfold z at hz h
  omega

theorem corrected_early (v c : Word)
    (h : c &&& 57896044632138071048499363270101552670898295023804999087140084780284237578240#256 = 0) :
    corrected v c = v &&& ~~~79228162514264337593543950335#256 := by
  have e : c >>> 31 &&& 26959946673427741531515197488526605382048662297336849890248889466880#256 = 0#256 := by
    have t := congrArg (fun w : Word => w >>> 31) h
    rw [BitVec.ushiftRight_and_distrib] at t
    exact t
  rw [corrected_mask, e, BitVec.zero_mul, BitVec.sub_zero]

/-- Bias each lane so that its top bit indicates a sum at least the modulus. -/
def addW (x y : Word) : Word :=
  corrected (x + y) (x + y + 452312821728632006638659744032470891714787547824814258031432022097081139200#256)

/-- Adding the modulus first compensates exactly those lanes that borrow. -/
def subW (x y : Word) : Word :=
  corrected (x - y + 57443731810409439041860703526069081779183507475980184829108652758187156439040#256)
    (x - y + 57896044632138071048499363270101552670898295023804999087140084780284237578240#256)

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
  unfold addW corrected
  have hm := mulPW (bitsW hc (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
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
  unfold subW corrected
  have hm := mulPW (bitsW hc (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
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

private theorem mul_or (a b c d e : Word) :
    a ||| b ||| (c ||| d) ||| e = d ||| (b ||| c) ||| (e ||| a) := by ac_rfl

/-- The optimizer inlines the same five-lane product in the equality table.
The operand order here also covers the standalone `mulPacked` function. -/
theorem mulW_expansion (x y : Word) : mulW x y =
    let a := x >>> 96 &&& 1461501636990620551361974531748726005748293697535#256
    let b := x >>> 128 &&& 1461501636990620551361974531748726005748293697535#256
    let c := y >>> 128 &&& 1461501636990620551361974531748726005748293697535#256
    let d := 1461501636990620551361974531748726005748293697535#256 &&& y >>> 96
    let cross := c * a + d * b
    let even := a * d
    let lo := cross &&& 18446744073709551615#256
    let tail := even &&& 18446744073709551615#256
    let odd := b * c
    let hi := even >>> 192 + odd >>> 128
    let combined := odd + even >>> 64
    let mid := combined &&& 18446744073709551615#256
    let edge := 18446744073709551615#256 &&& cross >>> 64
    (((6277101735386680763495507056286727952638980837032266301440#256 &&& cross) +
        ((73210515576894521344#256 - mid) + tail) <<< 128) %
        725041828234909986498547735943718136714203496448#256 |||
      (((cross >>> 192 + mid) % 2130706433#256) <<< 192 |||
        ((tail + (hi + (73210515576894521344#256 - edge) + lo)) % 2130706433#256) <<< 160)) |||
      ((((73210515576894521344#256 - lo) + (combined >>> 64 - hi <<< 64)) % 2130706433#256) <<< 96 |||
        (((73210515576894521344#256 - tail) + (edge + x >>> 224 * y >>> 224)) % 2130706433#256) <<< 224) := by
  simp only [mulW, Products.reduce, products]
  rw [BitVec.and_comm 1461501636990620551361974531748726005748293697535#256 (y >>> 96)]
  generalize x >>> 96 &&& 1461501636990620551361974531748726005748293697535#256 = ae
  generalize x >>> 128 &&& 1461501636990620551361974531748726005748293697535#256 = ao
  generalize y >>> 96 &&& 1461501636990620551361974531748726005748293697535#256 = be
  generalize y >>> 128 &&& 1461501636990620551361974531748726005748293697535#256 = bo
  rw [BitVec.mul_comm bo ae, BitVec.mul_comm be ao]
  generalize ae * bo + ao * be = cross
  generalize ae * be = even
  generalize ao * bo = odd
  generalize x >>> 224 * y >>> 224 = t
  simp only [mulOut]
  rw [BitVec.and_comm 6277101735386680763495507056286727952638980837032266301440#256 cross,
    BitVec.and_comm 18446744073709551615#256 (cross >>> 64), BitVec.add_comm odd (even >>> 64)]
  rw [BitVec.add_comm (even &&& 18446744073709551615#256) (_ + _),
    BitVec.add_comm (73210515576894521344#256 - (cross &&& 18446744073709551615#256)) (_ - _),
    BitVec.add_comm (73210515576894521344#256 - (even &&& 18446744073709551615#256)) (_ + _),
    BitVec.add_comm (cross >>> 64 &&& 18446744073709551615#256) t]
  exact mul_or _ _ _ _ _

/-- `mulPacked` gives the product. -/
theorem fun_mulPacked_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [mulW x y] m) : SCall R env fun_mulPacked [x, y] m Q := by
  refine SCall.intro ?_
  simp only [fun_mulPacked, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  refine (congrArg (fun z => Q [z] m) ?_).mp h
  exact mulW_expansion x y

/-! Branchless operations and their constant specializations. -/

local macro "field_run " fn:ident : tactic => `(tactic| (
  refine SCall.intro ?_
  simp only [$fn:ident, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars))

theorem sub_corrected (x y : Word) : subW x y =
    ((x - y - (((x - y + 57896044632138071048499363270101552670898295023804999087140084780284237578240#256) >>> 31) &&&
      26959946673427741531515197488526605382048662297336849890248889466880#256) * 2130706433#256 +
      57443731810409439041860703526069081779183507475980184829108652758187156439040#256) &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256) := by
  unfold subW corrected
  rw [← sub_add_swap (x - y)]

private theorem sub_bias (x y c : Word) : x - y + c = x + (c - y) := by bv_omega

theorem fun_add_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [addW x y] m) :
    SCall R env fun_add [x, y] m Q := by
  field_run fun_add
  exact h

theorem fun_sub_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW x y] m) :
    SCall R env fun_sub [x, y] m Q := by
  field_run fun_sub
  rw [sub_corrected] at h
  exact h

theorem fun_add_b_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [addW x y] m) :
    SCall R env fun_add_b [x, y] m Q := by
  field_run fun_add_b
  exact h

theorem fun_sub_b_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW x y] m) :
    SCall R env fun_sub_b [x, y] m Q := by
  field_run fun_sub_b
  rw [sub_corrected] at h
  exact h

theorem fun_sub_44974_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW 26959946667150639794667015087019630673637144422540572481103610249216#256 x] m) :
    SCall R env fun_sub_44974 [x] m Q := by
  field_run fun_sub_44974
  rw [sub_corrected, BitVec.sub_sub] at h
  exact h

theorem fun_sub_40650_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW 26959946667150639794667015087019630673637144422540572481103610249216#256 x] m) :
    SCall R env fun_sub_40650 [x] m Q := by
  field_run fun_sub_40650
  rw [sub_corrected, BitVec.sub_sub] at h
  exact h

theorem fun_add_40651_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [addW x 26959946667150639794667015087019630673637144422540572481103610249216#256] m) :
    SCall R env fun_add_40651 [x] m Q := by
  field_run fun_add_40651
  rw [addW, BitVec.add_assoc, corrected, ← sub_add_swap] at h
  exact h

theorem fun_sub_44604_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW x 26959946667150639794667015087019630673637144422540572481103610249216#256] m) :
    SCall R env fun_sub_44604 [x] m Q := by
  field_run fun_sub_44604
  rw [subW, sub_bias, sub_bias, corrected, ← sub_add_swap] at h
  exact h

/-! The inline assembly helpers skip the correction when all five selector bits are zero. -/

local macro "lane_exit " h:ident : tactic => `(tactic| (
  · rename_i hz
    rw [bool_ne_zero, decide_eq_true_eq] at hz
    erw [corrected_early _ _ hz] at $h:ident
    exact $h
  · rw [corrected_mask] at $h:ident
    exact $h))

theorem usr_addLanes_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [addW x y] m) :
    SCall R env usr_addLanes [x, y] m Q := by
  field_run usr_addLanes
  all_goals rw [addW] at h
  lane_exit h

theorem usr_subLanes_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW x y] m) :
    SCall R env usr_subLanes [x, y] m Q := by
  field_run usr_subLanes
  all_goals rw [subW] at h
  lane_exit h

theorem usr_addLanes_47638_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [addW x 26959946667150639794667015087019630673637144422540572481103610249216#256] m) :
    SCall R env usr_addLanes_47638 [x] m Q := by
  field_run usr_addLanes_47638
  all_goals rw [addW, BitVec.add_assoc] at h
  lane_exit h

theorem usr_addLanes_71144_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [addW x 80879840001451919384001045261058892020911433267621717443310830747648#256] m) :
    SCall R env usr_addLanes_71144 [x] m Q := by
  field_run usr_addLanes_71144
  all_goals rw [addW, BitVec.add_assoc] at h
  lane_exit h

theorem usr_subLanes_47609_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW 26959946667150639794667015087019630673637144422540572481103610249216#256 x] m) :
    SCall R env usr_subLanes_47609 [x] m Q := by
  field_run usr_subLanes_47609
  all_goals rw [subW] at h
  lane_exit h

theorem usr_subLanes_47641_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW x 26959946667150639794667015087019630673637144422540572481103610249216#256] m) :
    SCall R env usr_subLanes_47641 [x] m Q := by
  field_run usr_subLanes_47641
  all_goals rw [subW, sub_bias, sub_bias] at h
  lane_exit h

theorem usr_subLanes_71156_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [subW x 134799733335753198973335075435098153368185722112702862405518051246080#256] m) :
    SCall R env usr_subLanes_71156 [x] m Q := by
  field_run usr_subLanes_71156
  all_goals rw [subW, sub_bias, sub_bias] at h
  lane_exit h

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
/-! ## What a word must be to hold an element -/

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

/-- Squaring shares both mixed terms, so the cross product is doubled once. -/
def squareW (x : Word) : Word :=
  let ae := x >>> 96 &&& 1461501636990620551361974531748726005748293697535#256
  let ao := x >>> 128 &&& 1461501636990620551361974531748726005748293697535#256
  let p := ao * ae
  mulOut (x >>> 224 * x >>> 224) (ae * ae) (ao * ao) (p + p)

theorem dbl64 (p : Word) : (p + p) >>> 64 &&& 18446744073709551615#256 = p >>> 63 &&& 18446744073709551615#256 := by
  apply BitVec.eq_of_toNat_eq
  have hp := p.isLt
  rw [toNat_and64, toNat_and64, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
  omega

theorem dbl192 (p : Word) : (p + p) >>> 192 = p >>> 191 &&& 18446744073709551615#256 := by
  apply BitVec.eq_of_toNat_eq
  have hp := p.isLt
  rw [toNat_and64, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
  omega

theorem double_shift (p : Word) : p + p = p <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_two]

theorem squareW_eq (x : Word) : squareW x = mulW x x := by
  simp only [squareW, mulW, Products.reduce, products]
  rw [BitVec.mul_comm (x >>> 96 &&& 1461501636990620551361974531748726005748293697535#256)
    (x >>> 128 &&& 1461501636990620551361974531748726005748293697535#256)]

/-- The contracts' square is the extension's. -/
theorem squareW_packed (e : EF) : squareW (packed e) = packed (e * e) := by
  rw [squareW_eq, mulW_packed]

private theorem swap_terms (a b c d : Word) : a + b + c + d = b + a + d + c := by ac_rfl

private theorem square_or (a b c d e : Word) :
    a ||| b ||| (c ||| d) ||| e = c ||| b ||| a ||| (e ||| d) := by ac_rfl

/-- `squarePacked` gives the square. -/
theorem fun_squarePacked_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : Q [squareW x] m) : SCall R env fun_squarePacked [x] m Q := by
  field_run fun_squarePacked
  refine (congrArg (fun z => Q [z] m) ?_).mp h
  simp only [squareW]
  rw [BitVec.and_comm 1461501636990620551361974531748726005748293697535#256 (x >>> 128)]
  generalize x >>> 96 &&& 1461501636990620551361974531748726005748293697535#256 = ae
  generalize x >>> 128 &&& 1461501636990620551361974531748726005748293697535#256 = ao
  generalize ao * ae = p
  generalize ae * ae = even
  generalize ao * ao = odd
  generalize x >>> 224 * x >>> 224 = t
  simp only [mulOut]
  rw [dbl64, dbl192, double_shift p]
  rw [BitVec.and_comm 18446744073709551615#256 (p <<< 1),
    BitVec.and_comm 18446744073709551615#256 (even >>> 64 + odd),
    BitVec.add_comm (_ &&& _) (p >>> 191 &&& 18446744073709551615#256),
    BitVec.add_comm (73210515576894521344#256 - (p <<< 1 &&& 18446744073709551615#256)) (_ - _),
    BitVec.add_comm (even &&& 18446744073709551615#256) (_ - _),
    BitVec.add_comm ((_ : Word) <<< 128) (_ &&& _),
    BitVec.add_comm (t + _) (_ - _), ← BitVec.add_assoc (_ - _) t, swap_terms]
  exact square_or _ _ _ _ _

end ZkEvm
