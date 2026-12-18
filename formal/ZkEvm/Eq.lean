module

public import ZkEvm.Field
public import ZkLeanVM.ExtField

@[expose] public section

/-!
# The contracts' `eq`

This is the fused evaluation of `a * b + (1 - a) * (1 - b)`. The product uses the
same word lanes as `mulPacked`. The compiler folds multiples of the prime into
the numerators, then doubles each and subtracts the corresponding sum lane.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM

theorem and_at128 (n : ℕ) : n &&& 1461501636990620551282746369252908412224164331520 =
    2 ^ 128 * (n / 2 ^ 128 % 2 ^ 32) := by
  rw [and_split 128 n,
    show 1461501636990620551282746369252908412224164331520 % 2 ^ 128 = 0 from by norm_num,
    show 1461501636990620551282746369252908412224164331520 / 2 ^ 128 = 4294967295
      from by norm_num, Nat.and_zero, and_low32]
  omega

theorem toNat_at128 (x : Word) :
    (x &&& 1461501636990620551282746369252908412224164331520#256).toNat =
      2 ^ 128 * (x.toNat / 2 ^ 128 % 2 ^ 32) := by
  rw [BitVec.toNat_and, ← and_at128]; rfl

def eqOut (w : Products) (s : Word) : Word :=
  let hi := w.even >>> 192 + w.odd >>> 128
  let c8 := w.even &&& 18446744073709551615#256
  let combined := w.even >>> 64 + w.odd
  let c6 := combined &&& 18446744073709551615#256
  let c7 := w.cross &&& 18446744073709551615#256
  let c5 := w.cross >>> 64 &&& 18446744073709551615#256
  let mid := combined >>> 64 - hi <<< 64
  let l0 := ((w.t + c5 - c8 + 73210515580090580994#256) <<< 1 - s >>> 128) % 2130706433#256
  let l1 := ((c6 + w.cross >>> 192) <<< 1 - (s >>> 96 &&& 4294967295#256) +
    8522825732#256) % 2130706433#256
  let l2 := ((hi + c8 + c7 - c5 + 73210515579025227777#256) <<< 1 -
    (s >>> 64 &&& 4294967295#256)) % 2130706433#256
  let l3 := (((c8 - c6 + 73210515579025227777#256) <<< 128 +
    (w.cross &&& 6277101735386680763495507056286727952638980837032266301440#256)) <<< 1 -
    (s <<< 96 &&& 1461501636990620551282746369252908412224164331520#256)) %
    725041828234909986498547735943718136714203496448#256
  let l4 := ((mid - c7 + 73210515579025227777#256) <<< 1 -
    (s &&& 4294967295#256)) % 2130706433#256
  l0 <<< 224 ||| l1 <<< 192 ||| (l2 <<< 160 ||| l3) ||| l4 <<< 96

def eqW (a b : Word) : Word := eqOut (products a b) (b >>> 96 + a >>> 96)

private theorem eq_or (a b c d e : Word) :
    a ||| b ||| (c ||| d) ||| e = b ||| a ||| (d ||| e ||| c) := by ac_rfl

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- `eq` computes the word function. -/
theorem fun_eq_spec {x y : Word} {Q : List Word → Machine → Prop}
    (h : Q [eqW x y] m) : SCall R env fun_eq [x, y] m Q := by
  refine SCall.intro ?_
  simp only [fun_eq, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  refine (congrArg (fun z => Q [z] m) ?_).mp h
  simp only [eqW, products]
  rw [BitVec.and_comm 1461501636990620551361974531748726005748293697535#256 (x >>> 128),
    BitVec.mul_comm (y >>> 224) (x >>> 224)]
  generalize x >>> 96 &&& 1461501636990620551361974531748726005748293697535#256 = ae
  generalize x >>> 128 &&& 1461501636990620551361974531748726005748293697535#256 = ao
  generalize y >>> 96 &&& 1461501636990620551361974531748726005748293697535#256 = be
  generalize y >>> 128 &&& 1461501636990620551361974531748726005748293697535#256 = bo
  rw [BitVec.mul_comm bo ao, BitVec.add_comm (ao * be) (ae * bo)]
  generalize ae * bo + ao * be = cross
  generalize y >>> 96 + x >>> 96 = s
  simp only [eqOut]
  rw [BitVec.and_comm 18446744073709551615#256 cross,
    BitVec.and_comm 18446744073709551615#256 (cross >>> 64),
    BitVec.and_comm 6277101735386680763495507056286727952638980837032266301440#256 cross,
    BitVec.and_comm 4294967295#256 (s >>> 96), BitVec.and_comm 4294967295#256 (s >>> 64)]
  exact eq_or _ _ _ _ _

/-- Doubling the biased word introduces a multiple of the modulus and, for
the constant term, one. All subtractions have their EVM wraparound semantics. -/
private theorem eq_lane {x y k s : Word} {X Y B S : ℕ}
    (hx : x.toNat = X) (hy : y.toNat = Y) (hk : 2 * k.toNat = 2 * 73210515576894521344 + B)
    (hs : s.toNat = S) (bx : X < 2 ^ 66) (by' : Y < 2 ^ 64) (bb : B < 2 ^ 33) (bs : S < 2 ^ 32) :
    (((x - y + k) <<< 1 - s) % 2130706433#256).toNat =
      (2 * (X + (73210515576894521344 - Y)) + B - S) % 2130706433 := by
  rw [toNat_modP, sub_add_swap, BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_sub, BitVec.toNat_add, hx, hy, hs]
  refine congrArg (fun z : ℕ => z % 2130706433) ?_
  omega

private theorem eq_lane1 {x y s : Word} {X Y S : ℕ}
    (hx : x.toNat = X) (hy : y.toNat = Y) (hs : s.toNat = S)
    (bx : X < 2 ^ 64) (by' : Y < 2 ^ 64) (bs : S < 2 ^ 32) :
    (((x + y) <<< 1 - s + 8522825732#256) % 2130706433#256).toNat =
      (2 * (Y + X) + 8522825732 - S) % 2130706433 := by
  rw [toNat_modP, sub_add_swap, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_add, hx, hy, hs, show (8522825732#256).toNat = 8522825732 from rfl]
  refine congrArg (fun z : ℕ => z % 2130706433) ?_
  omega

private theorem eq_lane3 {x y cross s : Word} {X Y C S : ℕ}
    (hx : x.toNat = X) (hy : y.toNat = Y)
    (hc : (cross >>> 128 &&& 18446744073709551615#256).toNat = C)
    (hs : s.toNat = 2 ^ 128 * S) (bx : X < 2 ^ 64) (by' : Y < 2 ^ 64)
    (bc : C < 2 ^ 64) (bs : S < 2 ^ 32) :
    (((x - y + 73210515579025227777#256) <<< 128 +
      (cross &&& 6277101735386680763495507056286727952638980837032266301440#256)) <<< 1 - s) %
      725041828234909986498547735943718136714203496448#256 =
      BitVec.ofNat 256 ((2 * (C + (73210515576894521344 - Y) + X) + 4261412866 - S) %
        2130706433) <<< 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [and128, sub_add_swap, BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_shiftLeft,
    BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, BitVec.toNat_sub,
    BitVec.toNat_add, hx, hy, hc, hs, show (73210515579025227777#256).toNat =
      73210515579025227777 from rfl, ofNat_modP, Nat.mod_eq_of_lt
        (show _ % 2130706433 * 2 ^ 128 < 2 ^ 256 by omega), ← Nat.mul_mod_mul_right (2 ^ 128) _ 2130706433]
  refine congrArg (fun z : ℕ => z % (2130706433 * 2 ^ 128)) ?_
  omega

set_option maxHeartbeats 500000 in
private theorem eqOut_toNat {w : Products} {T E0 E1 E2 E3 O0 O1 O2 C0 C1 C2 C3 : ℕ}
    (hw : ProductLanes w T E0 E1 E2 E3 O0 O1 O2 C0 C1 C2 C3)
    {s : Word} {S0 S1 S2 S3 S4 : ℕ}
    (hs : s.toNat = S0 * 2 ^ 128 + S1 * 2 ^ 96 + S2 * 2 ^ 64 + S3 * 2 ^ 32 + S4)
    (b0 : S0 < 2 ^ 32) (b1 : S1 < 2 ^ 32) (b2 : S2 < 2 ^ 32)
    (b3 : S3 < 2 ^ 32) (b4 : S4 < 2 ^ 32) :
    (eqOut w s).toNat = lanes5
      ((2 * (T + C1 + (73210515576894521344 - E0)) + 6392119300 - S0) % 2130706433)
      ((2 * (C3 + (E1 + O0)) + 8522825732 - S1) % 2130706433)
      ((2 * (E3 + O2 + (73210515576894521344 - C1) + C0 + E0) + 4261412866 - S2) % 2130706433)
      ((2 * (C2 + (73210515576894521344 - (E1 + O0)) + E0) + 4261412866 - S3) % 2130706433)
      ((2 * (E2 + O1 + (73210515576894521344 - C0)) + 4261412866 - S4) % 2130706433) := by
  have s0 : (s >>> 128).toNat = S0 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs]; omega
  have s1 : (s >>> 96 &&& 4294967295#256).toNat = S1 := by
    rw [toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs]; omega
  have s2 : (s >>> 64 &&& 4294967295#256).toNat = S2 := by
    rw [toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs]; omega
  have s3 : (s <<< 96 &&& 1461501636990620551282746369252908412224164331520#256).toNat =
      2 ^ 128 * S3 := by
    rw [toNat_at128, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hs]; omega
  have s4 : (s &&& 4294967295#256).toNat = S4 := by rw [toNat_and32, hs]; omega
  obtain ⟨hc8, k0, k1, k2, k3, hc6, hhi, hmid⟩ := hw.read
  rcases hw with ⟨ht, _, _, _, hT, hE0, _, hE2, hE3, _, hO1, hO2, hC0, hC1, hC2, hC3, h6⟩
  unfold eqOut
  dsimp only
  rw [eq_lane3 hc8 hc6 k2 s3 hE0 h6 hC2 b3]
  refine assemble ?_ (eq_lane1 hc6 k3 s1 h6 hC3 b1) ?_ (ofNat_modP _) ?_
    (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact eq_lane (add_toNat ht k1 (by omega)) hc8 rfl s0 (by omega) hE0 (by decide) (by omega)
  · rw [eq_lane (B := 4261412866) (add_toNat (add_toNat hhi hc8 (by omega)) k0 (by omega))
      k1 rfl s2 (by omega) hC1 (by decide) b2]
    rw [show E3 + O2 + E0 + C0 + (73210515576894521344 - C1) =
      E3 + O2 + (73210515576894521344 - C1) + C0 + E0 by ac_rfl]
  · exact eq_lane hmid k0 rfl s4 (by omega) hC0 (by decide) b4

/-- Reconcile the new, smaller multiples of p with the original coefficient formula. -/
private theorem eq_bias {a b : ℕ} (d : ℕ) (h : a + d * 2130706433 = b) :
    a % 2130706433 = b % 2130706433 := by
  rw [← h, Nat.add_mul_mod_self_right]

/-- The word-level result also holds for 31-bit coefficients above the field modulus. -/
theorem eqW_toNat {a b : Word} {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : ℕ}
    (ha : a.toNat = lanes5 x0 x1 x2 x3 x4) (hb : b.toNat = lanes5 y0 y1 y2 y3 y4)
    (hx0 : x0 < 2 ^ 31) (hx1 : x1 < 2 ^ 31) (hx2 : x2 < 2 ^ 31) (hx3 : x3 < 2 ^ 31)
    (hx4 : x4 < 2 ^ 31) (hy0 : y0 < 2 ^ 31) (hy1 : y1 < 2 ^ 31) (hy2 : y2 < 2 ^ 31)
    (hy3 : y3 < 2 ^ 31) (hy4 : y4 < 2 ^ 31) :
    (eqW a b).toNat = lanes5
      ((2 * (x0 * y0 + ((x4 * y1 + x3 * y2) + (x2 * y3 + x1 * y4)) + (2342736498460624683008 - x4 * y4)) + 8522825733 - (x0 + y0)) % 2130706433)
      ((2 * ((x0 * y1 + x1 * y0) + (x4 * y2 + x3 * y3 + x2 * y4)) + 8522825732 - (x1 + y1)) % 2130706433)
      ((2 * ((x0 * y2 + x1 * y1 + x2 * y0) + (2342736498460624683008 - ((x4 * y1 + x3 * y2) + (x2 * y3 + x1 * y4))) + (x4 * y3 + x3 * y4) + x4 * y4) + 8522825732 - (x2 + y2)) % 2130706433)
      ((2 * (((x0 * y3 + x1 * y2) + (x2 * y1 + x3 * y0)) + (2342736498460624683008 - (x4 * y2 + x3 * y3 + x2 * y4)) + x4 * y4) + 8522825732 - (x3 + y3)) % 2130706433)
      ((2 * ((((x0 * y4 + x1 * y3) + (x2 * y2 + x3 * y1)) + x4 * y0) + (2342736498460624683008 - (x4 * y3 + x3 * y4))) + 8522825732 - (x4 + y4)) % 2130706433) := by
  have hw := products_lanes ha hb hx0 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4
  have hs : (b >>> 96 + a >>> 96).toNat =
      (x0 + y0) * 2 ^ 128 + (x1 + y1) * 2 ^ 96 +
      (x2 + y2) * 2 ^ 64 + (x3 + y3) * 2 ^ 32 + (x4 + y4) := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ha, hb]
    unfold lanes5
    omega
  rw [eqW, eqOut_toNat hw hs (by omega) (by omega) (by omega) (by omega) (by omega)]
  refine lanes5_congr ?_ ?_ ?_ ?_ ?_
  · have h := pb hx4 hy4
    apply eq_bias (2 * (2 ^ 40 - 2 ^ 35) + 1)
    omega
  · apply eq_bias 0
    omega
  · have h := s22 (s2 (pb hx4 hy1) (pb hx2 hy3)) (s2 (pb hx3 hy2) (pb hx1 hy4))
    apply eq_bias (2 * (2 ^ 40 - 2 ^ 35) + 2)
    omega
  · have h := s3 (pb hx4 hy2) (pb hx2 hy4) (pb hx3 hy3)
    apply eq_bias (2 * (2 ^ 40 - 2 ^ 35) + 2)
    omega
  · have h := s2 (pb hx4 hy3) (pb hx3 hy4)
    apply eq_bias (2 * (2 ^ 40 - 2 ^ 35) + 2)
    omega

theorem cast_B : ((2342736498460624683008 : ℕ) : F) = 0 := by
  have h : (2342736498460624683008 : ℕ) = P * 1099511627776 := by norm_num [P]
  have hp : ((P : ℕ) : F) = 0 := ZMod.natCast_self P
  rw [h, Nat.cast_mul, hp, zero_mul]

theorem castB_sub {b : ℕ} (h : b < 2 ^ 64) : ((2342736498460624683008 - b : ℕ) : F) = -(b : F) := by
  rw [Nat.cast_sub (by omega), cast_B, zero_sub]

theorem cast_4P : ((8522825732 : ℕ) : F) = 0 := by
  have h : (8522825732 : ℕ) = P * 4 := by norm_num [P]
  have hp : ((P : ℕ) : F) = 0 := ZMod.natCast_self P
  rw [h, Nat.cast_mul, hp, zero_mul]

theorem cast_4P1 : ((8522825733 : ℕ) : F) = 1 := by
  rw [show (8522825733 : ℕ) = 8522825732 + 1 from rfl, Nat.cast_add, cast_4P, zero_add,
    Nat.cast_one]

theorem eq_form (x y : EF) : x * y + (1 - x) * (1 - y) = x * y + x * y - x - y + 1 := by ring

theorem eqc0 (x y : EF) :
    (2 * (x.c0.val * y.c0.val + ((x.c4.val * y.c1.val + x.c3.val * y.c2.val) + (x.c2.val * y.c3.val + x.c1.val * y.c4.val)) + (2342736498460624683008 - x.c4.val * y.c4.val)) + 8522825733 - (x.c0.val + y.c0.val)) % 2130706433 =
      (x * y + (1 - x) * (1 - y)).c0.val := by
  refine val_of_cast ?_
  have h0 := lt31 x.c0
  have h1 := lt31 y.c0
  rw [Nat.cast_sub (by omega), two_mul, eq_form]
  simp only [Nat.cast_add, Nat.cast_mul, castB_sub (w1 (pb (lt31 x.c4) (lt31 y.c4))), cast_val, cast_4P1]
  show _ = (x * y).c0 + (x * y).c0 - x.c0 - y.c0 + 1
  rw [show (x * y).c0 = x.c0 * y.c0 + (x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1) - x.c4 * y.c4 from rfl]
  ring

theorem eqc1 (x y : EF) :
    (2 * ((x.c0.val * y.c1.val + x.c1.val * y.c0.val) + (x.c4.val * y.c2.val + x.c3.val * y.c3.val + x.c2.val * y.c4.val)) + 8522825732 - (x.c1.val + y.c1.val)) % 2130706433 =
      (x * y + (1 - x) * (1 - y)).c1.val := by
  refine val_of_cast ?_
  have h0 := lt31 x.c1
  have h1 := lt31 y.c1
  rw [Nat.cast_sub (by omega), two_mul, eq_form]
  simp only [Nat.cast_add, Nat.cast_mul, cast_val, cast_4P]
  show _ = (x * y).c1 + (x * y).c1 - x.c1 - y.c1 + 0
  rw [show (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + (x.c2 * y.c4 + x.c3 * y.c3 + x.c4 * y.c2) from rfl]
  ring

theorem eqc2 (x y : EF) :
    (2 * ((x.c0.val * y.c2.val + x.c1.val * y.c1.val + x.c2.val * y.c0.val) + (2342736498460624683008 - ((x.c4.val * y.c1.val + x.c3.val * y.c2.val) + (x.c2.val * y.c3.val + x.c1.val * y.c4.val))) + (x.c4.val * y.c3.val + x.c3.val * y.c4.val) + x.c4.val * y.c4.val) + 8522825732 - (x.c2.val + y.c2.val)) % 2130706433 =
      (x * y + (1 - x) * (1 - y)).c2.val := by
  refine val_of_cast ?_
  have h0 := lt31 x.c2
  have h1 := lt31 y.c2
  rw [Nat.cast_sub (by omega), two_mul, eq_form]
  simp only [Nat.cast_add, Nat.cast_mul, castB_sub (s22 (s2 (pb (lt31 x.c4) (lt31 y.c1)) (pb (lt31 x.c3) (lt31 y.c2))) (s2 (pb (lt31 x.c2) (lt31 y.c3)) (pb (lt31 x.c1) (lt31 y.c4)))), cast_val, cast_4P]
  show _ = (x * y).c2 + (x * y).c2 - x.c2 - y.c2 + 0
  rw [show (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - (x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1) + (x.c3 * y.c4 + x.c4 * y.c3) + x.c4 * y.c4 from rfl]
  ring

theorem eqc3 (x y : EF) :
    (2 * (((x.c0.val * y.c3.val + x.c1.val * y.c2.val) + (x.c2.val * y.c1.val + x.c3.val * y.c0.val)) + (2342736498460624683008 - (x.c4.val * y.c2.val + x.c3.val * y.c3.val + x.c2.val * y.c4.val)) + x.c4.val * y.c4.val) + 8522825732 - (x.c3.val + y.c3.val)) % 2130706433 =
      (x * y + (1 - x) * (1 - y)).c3.val := by
  refine val_of_cast ?_
  have h0 := lt31 x.c3
  have h1 := lt31 y.c3
  rw [Nat.cast_sub (by omega), two_mul, eq_form]
  simp only [Nat.cast_add, Nat.cast_mul, castB_sub (s3 (pb (lt31 x.c4) (lt31 y.c2)) (pb (lt31 x.c3) (lt31 y.c3)) (pb (lt31 x.c2) (lt31 y.c4))), cast_val, cast_4P]
  show _ = (x * y).c3 + (x * y).c3 - x.c3 - y.c3 + 0
  rw [show (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 - (x.c2 * y.c4 + x.c3 * y.c3 + x.c4 * y.c2) + x.c4 * y.c4 from rfl]
  ring

theorem eqc4 (x y : EF) :
    (2 * ((((x.c0.val * y.c4.val + x.c1.val * y.c3.val) + (x.c2.val * y.c2.val + x.c3.val * y.c1.val)) + x.c4.val * y.c0.val) + (2342736498460624683008 - (x.c4.val * y.c3.val + x.c3.val * y.c4.val))) + 8522825732 - (x.c4.val + y.c4.val)) % 2130706433 =
      (x * y + (1 - x) * (1 - y)).c4.val := by
  refine val_of_cast ?_
  have h0 := lt31 x.c4
  have h1 := lt31 y.c4
  rw [Nat.cast_sub (by omega), two_mul, eq_form]
  simp only [Nat.cast_add, Nat.cast_mul, castB_sub (w2 (s2 (pb (lt31 x.c4) (lt31 y.c3)) (pb (lt31 x.c3) (lt31 y.c4)))), cast_val, cast_4P]
  show _ = (x * y).c4 + (x * y).c4 - x.c4 - y.c4 + 0
  rw [show (x * y).c4 = x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0 - (x.c3 * y.c4 + x.c4 * y.c3) from rfl]
  ring

/-- The contracts' `eq` is the extension's: `x y + (1 - x) (1 - y)`. -/
theorem eqW_packed (x y : EF) : eqW (packed x) (packed y) = packed (x * y + (1 - x) * (1 - y)) := by
  apply BitVec.eq_of_toNat_eq
  rw [eqW_toNat (packed_lanes x) (packed_lanes y) (lt31 x.c0) (lt31 x.c1) (lt31 x.c2) (lt31 x.c3)
    (lt31 x.c4) (lt31 y.c0) (lt31 y.c1) (lt31 y.c2) (lt31 y.c3) (lt31 y.c4), packed_lanes]
  exact lanes5_congr (eqc0 x y) (eqc1 x y) (eqc2 x y) (eqc3 x y) (eqc4 x y)

end ZkEvm
