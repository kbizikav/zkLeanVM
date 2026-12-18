module

public import ZkEvm.Field

@[expose] public section

/-!
# Fused multiplication and addition

The addend is distributed over the separate constant term and the two highest
lanes of each of the odd and cross products. Each addition must fit its lane
before the shared reduction can be applied.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM

def Products.inject (w : Products) (c : Word) : Products :=
  ⟨w.t + c >>> 224, w.even,
    w.odd + (c >>> 32 &&& 1461501636990620551361974531748726005743998730240#256),
    w.cross + (c &&& 26959946660873538060741835960174461801712224375691125448863740067840#256)⟩

def mulAddW (a b c : Word) : Word := ((products a b).inject c).reduce

private theorem and_pair (n : ℕ) : n &&& 79228162495817593524129366015 =
    n % 2 ^ 32 + 2 ^ 64 * (n / 2 ^ 64 % 2 ^ 32) := by
  rw [and_split 64 n, show 79228162495817593524129366015 % 2 ^ 64 = 4294967295 from rfl,
    show 79228162495817593524129366015 / 2 ^ 64 = 4294967295 from rfl, and_low32, and_low32]
  omega

private theorem addend_lanes (z : EF) :
    (packed z >>> 224).toNat = z.c0.val ∧
    (packed z >>> 32 &&& 1461501636990620551361974531748726005743998730240#256).toNat =
      2 ^ 64 * z.c4.val + 2 ^ 128 * z.c2.val ∧
    (packed z &&& 26959946660873538060741835960174461801712224375691125448863740067840#256).toNat =
      2 ^ 128 * z.c3.val + 2 ^ 192 * z.c1.val := by
  have b1 := lt31 z.c1
  have b2 := lt31 z.c2
  have b3 := lt31 z.c3
  have b4 := lt31 z.c4
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, packed_toNat, packedNat]; omega
  · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      and_split 64, show (1461501636990620551361974531748726005743998730240#256).toNat %
        2 ^ 64 = 0 from rfl, Nat.and_zero,
      show (1461501636990620551361974531748726005743998730240#256).toNat / 2 ^ 64 =
        79228162495817593524129366015 from rfl, and_pair, packed_toNat, packedNat]
    omega
  · rw [BitVec.toNat_and, and_split 128,
      show (26959946660873538060741835960174461801712224375691125448863740067840#256).toNat %
        2 ^ 128 = 0 from rfl, Nat.and_zero,
      show (26959946660873538060741835960174461801712224375691125448863740067840#256).toNat /
        2 ^ 128 = 79228162495817593524129366015 from rfl, and_pair, packed_toNat, packedNat]
    omega

private theorem add_odd {a b : Word} {A B C X Y : ℕ}
    (ha : a.toNat = A + 2 ^ 64 * B + 2 ^ 128 * C)
    (hb : b.toNat = 2 ^ 64 * X + 2 ^ 128 * Y) (h0 : A < 2 ^ 64)
    (h1 : B + X < 2 ^ 64) (h2 : C + Y < 2 ^ 64) :
    (a + b).toNat = A + 2 ^ 64 * (B + X) + 2 ^ 128 * (C + Y) := by
  rw [BitVec.toNat_add, ha, hb]
  omega

private theorem add_cross {a b : Word} {A B C D X Y : ℕ}
    (ha : a.toNat = A + 2 ^ 64 * B + 2 ^ 128 * C + 2 ^ 192 * D)
    (hb : b.toNat = 2 ^ 128 * X + 2 ^ 192 * Y) (h0 : A < 2 ^ 64) (h1 : B < 2 ^ 64)
    (h2 : C + X < 2 ^ 64) (h3 : D + Y < 2 ^ 64) :
    (a + b).toNat = A + 2 ^ 64 * B + 2 ^ 128 * (C + X) + 2 ^ 192 * (D + Y) := by
  rw [BitVec.toNat_add, ha, hb]
  omega

private theorem ProductLanes.inject {w : Products} {T E0 E1 E2 E3 O0 O1 O2 C0 C1 C2 C3 : ℕ}
    (hw : ProductLanes w T E0 E1 E2 E3 O0 O1 O2 C0 C1 C2 C3) (z : EF)
    {u v r : Word} (zt : u.toNat = z.c0.val)
    (zo : v.toNat = 2 ^ 64 * z.c4.val + 2 ^ 128 * z.c2.val)
    (zc : r.toNat = 2 ^ 128 * z.c3.val + 2 ^ 192 * z.c1.val)
    (bt : T + z.c0.val < 2 ^ 64) (bo1 : O1 + z.c4.val < 2 ^ 64)
    (bo2 : O2 + z.c2.val < 2 ^ 64) (bc2 : C2 + z.c3.val < 2 ^ 64)
    (bc3 : C3 + z.c1.val < 2 ^ 64) :
    ProductLanes ⟨w.t + u, w.even, w.odd + v, w.cross + r⟩ (T + z.c0.val) E0 E1 E2 E3
      O0 (O1 + z.c4.val) (O2 + z.c2.val) C0 C1 (C2 + z.c3.val) (C3 + z.c1.val) := by
  have t := add_toNat hw.ht zt (lt_trans bt (show 2 ^ 64 < 2 ^ 256 by decide))
  have o := add_odd hw.ho zo hw.hO0 bo1 bo2
  have c := add_cross hw.hc zc hw.hC0 hw.hC1 bc2 bc3
  refine ⟨?_, ?_, ?_, ?_, bt, hw.hE0, hw.hE1, hw.hE2, hw.hE3, hw.hO0, bo1, bo2,
    hw.hC0, hw.hC1, bc2, bc3, hw.h6⟩
  · exact t
  · exact hw.he
  · exact o
  · exact c

/-- A strict 62-bit bound per product alone would leave no room after four products. -/
private theorem prod_bound (x y : F) : x.val * y.val ≤ (2 ^ 31 - 1) ^ 2 := by
  have hx := lt31 x
  have hy := lt31 y
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem plus_coeff {u m : ℕ} {x : F} (z : F)
    (hx : m % 2130706433 = x.val) (h : u = m + z.val) :
    u % 2130706433 = (x + z).val := by
  rw [h, ← Nat.mod_add_mod, hx]
  rfl

theorem mulAddW_packed (x y z : EF) :
    mulAddW (packed x) (packed y) (packed z) = packed (x * y + z) := by
  have hw := products_lanes (packed_toNat x) (packed_toNat y)
    (lt31 x.c0) (lt31 x.c1) (lt31 x.c2) (lt31 x.c3) (lt31 x.c4)
    (lt31 y.c0) (lt31 y.c1) (lt31 y.c2) (lt31 y.c3) (lt31 y.c4)
  obtain ⟨zt, zo, zc⟩ := addend_lanes z
  have hp := hw.inject z zt zo zc
    (by have := prod_bound x.c0 y.c0; have := lt31 z.c0; omega)
    (by have := prod_bound x.c3 y.c1; have := prod_bound x.c1 y.c3; have := lt31 z.c4; omega)
    (by have := prod_bound x.c1 y.c1; have := lt31 z.c2; omega)
    (by
      have := prod_bound x.c2 y.c1
      have := prod_bound x.c0 y.c3
      have := prod_bound x.c3 y.c0
      have := prod_bound x.c1 y.c2
      have := lt31 z.c3
      omega)
    (by have := prod_bound x.c0 y.c1; have := prod_bound x.c1 y.c0; have := lt31 z.c1; omega)
  apply BitVec.eq_of_toNat_eq
  rw [mulAddW, Products.inject, mulOut_toNat hp, packed_lanes]
  exact lanes5_congr (plus_coeff z.c0 (coef0 x y) (by omega))
    (plus_coeff z.c1 (coef1 x y) (by omega)) (plus_coeff z.c2 (coef2 x y) (by omega))
    (plus_coeff z.c3 (coef3 x y) (by omega)) (plus_coeff z.c4 (coef4 x y) (by omega))

private theorem fused_or (a b c d e : Word) :
    a ||| b ||| (c ||| d) ||| e = d ||| c ||| e ||| (b ||| a) := by ac_rfl

private theorem reorder_middle (a b c d : Word) : a + b + c + d = c + (d + (a + b)) := by ac_rfl

/-- Both forms of `mulAdd` emit the same five reductions in a different stack order. -/
private theorem fused_order (t even odd cross : Word) :
    mulOut t even odd cross =
    let c8 := 18446744073709551615#256 &&& even
    let c7 := 18446744073709551615#256 &&& cross
    let hi := odd >>> 128 + even >>> 192
    let combined := odd + even >>> 64
    let c6 := 18446744073709551615#256 &&& combined
    let c5 := cross >>> 64 &&& 18446744073709551615#256
    (((6277101735386680763495507056286727952638980837032266301440#256 &&& cross) +
      (c8 + (73210515576894521344#256 - c6)) <<< 128) %
      725041828234909986498547735943718136714203496448#256 |||
    ((c7 + (c8 + (hi + (73210515576894521344#256 - c5)))) % 2130706433#256) <<< 160 |||
    (((73210515576894521344#256 - c7) + (combined >>> 64 - hi <<< 64)) % 2130706433#256) <<< 96) |||
    (((c6 + cross >>> 192) % 2130706433#256) <<< 192 |||
      (((73210515576894521344#256 - c8) + (c5 + t)) % 2130706433#256) <<< 224) := by
  simp only [mulOut]
  rw [BitVec.add_comm (even >>> 192) (odd >>> 128), BitVec.add_comm (even >>> 64) odd,
    BitVec.and_comm even 18446744073709551615#256, BitVec.and_comm cross 18446744073709551615#256,
    BitVec.and_comm (odd + even >>> 64) 18446744073709551615#256,
    BitVec.and_comm cross 6277101735386680763495507056286727952638980837032266301440#256,
    BitVec.add_comm t (_ &&& _), BitVec.add_comm ((_ &&& _) + t) (_ - _),
    BitVec.add_comm (cross >>> 192) (_ &&& _), reorder_middle,
    BitVec.add_comm (_ - _) (18446744073709551615#256 &&& even),
    BitVec.add_comm ((_ : Word) >>> 64 - _) (_ - _)]
  exact fused_or _ _ _ _ _

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

local macro "mul_add_run " fn:ident h:ident x:ident y:ident q:ident machine:ident : tactic => `(tactic| (
  refine SCall.intro ?_
  simp only [$fn:ident, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  refine (congrArg (fun z => $q [z] $machine) ?_).mp $h
  simp only [mulAddW, Products.reduce, Products.inject, products]
  rw [BitVec.and_comm 1461501636990620551361974531748726005748293697535#256 ($x >>> 128),
    BitVec.and_comm 1461501636990620551361974531748726005748293697535#256 ($y >>> 128)]
  generalize $x >>> 96 &&& 1461501636990620551361974531748726005748293697535#256 = ae
  generalize $x >>> 128 &&& 1461501636990620551361974531748726005748293697535#256 = ao
  generalize $y >>> 96 &&& 1461501636990620551361974531748726005748293697535#256 = be
  generalize $y >>> 128 &&& 1461501636990620551361974531748726005748293697535#256 = bo
  rw [BitVec.mul_comm ao bo, BitVec.add_comm (ae * bo) (ao * be)]))

theorem fun_mulAdd_spec {x y z : Word} {Q : List Word → Machine → Prop}
    (h : Q [mulAddW x y z] m) : SCall R env fun_mulAdd [x, y, z] m Q := by
  mul_add_run fun_mulAdd h x y Q m
  rw [BitVec.and_comm z 26959946660873538060741835960174461801712224375691125448863740067840#256,
    BitVec.and_comm (z >>> 32) 1461501636990620551361974531748726005743998730240#256,
    BitVec.add_comm (_ * _) (z >>> 224), BitVec.add_comm (_ * _) (_ &&& _),
    BitVec.add_comm (_ + _) (_ &&& _)]
  exact fused_order _ _ _ _

theorem fun_mulAdd_44605_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [mulAddW x y (packed 1)] m) : SCall R env fun_mulAdd_44605 [x, y] m Q := by
  mul_add_run fun_mulAdd_44605 h x y Q m
  rw [show packed 1 >>> 224 = 1#256 from rfl,
    show packed 1 >>> 32 &&& 1461501636990620551361974531748726005743998730240#256 =
      0#256 from rfl,
    show packed 1 &&& 26959946660873538060741835960174461801712224375691125448863740067840#256 =
      0#256 from rfl, BitVec.add_zero, BitVec.add_zero, fused_order]
  dsimp only
  rw [← BitVec.add_assoc _ _ 1#256, ← BitVec.add_assoc _ _ 1#256]

end ZkEvm
