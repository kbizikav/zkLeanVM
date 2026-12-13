module

public import ZkEvm.Field
public import ZkLeanVM.ExtField

@[expose] public section

/-!
# The contracts' `eq`

`eq(a, b) = a b + (1 - a)(1 - b)`, in one function: the product's coefficients from three
products of words whose lanes of 64 bits hold four coefficients each (`spreadLo`, `spreadHi`,
`spreadMid`), then twice each, less the two elements' own coefficients, and one. Here: the word
function (`eqW`) is what the code computes (`fun_eq_spec`), and it is the extension's
(`eqW_packed`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM

/-! ## The lanes spread -/

theorem and_at64 (n : ℕ) : n &&& 79228162495817593519834398720 = 2 ^ 64 * (n / 2 ^ 64 % 2 ^ 32) := by
  rw [and_split 64 n, show 79228162495817593519834398720 % 2 ^ 64 = 0 from by norm_num,
    show 79228162495817593519834398720 / 2 ^ 64 = 4294967295 from by norm_num, Nat.and_zero,
    and_low32]
  omega

theorem and_at128 (n : ℕ) : n &&& 1461501636990620551282746369252908412224164331520 =
    2 ^ 128 * (n / 2 ^ 128 % 2 ^ 32) := by
  rw [and_split 128 n,
    show 1461501636990620551282746369252908412224164331520 % 2 ^ 128 = 0 from by norm_num,
    show 1461501636990620551282746369252908412224164331520 / 2 ^ 128 = 4294967295
      from by norm_num, Nat.and_zero, and_low32]
  omega

theorem and_at192 (n : ℕ) :
    n &&& 26959946660873538059280334323183841250429478006438217036639575736320 =
      2 ^ 192 * (n / 2 ^ 192 % 2 ^ 32) := by
  rw [and_split 192 n,
    show 26959946660873538059280334323183841250429478006438217036639575736320 % 2 ^ 192 = 0
      from by norm_num,
    show 26959946660873538059280334323183841250429478006438217036639575736320 / 2 ^ 192 =
      4294967295 from by norm_num, Nat.and_zero, and_low32]
  omega

theorem toNat_at64 (x : Word) : (x &&& 79228162495817593519834398720#256).toNat =
    2 ^ 64 * (x.toNat / 2 ^ 64 % 2 ^ 32) := by
  rw [BitVec.toNat_and, ← and_at64]; rfl

theorem toNat_at128 (x : Word) :
    (x &&& 1461501636990620551282746369252908412224164331520#256).toNat =
      2 ^ 128 * (x.toNat / 2 ^ 128 % 2 ^ 32) := by
  rw [BitVec.toNat_and, ← and_at128]; rfl

theorem toNat_at192 (x : Word) :
    (x &&& 26959946660873538059280334323183841250429478006438217036639575736320#256).toNat =
      2 ^ 192 * (x.toNat / 2 ^ 192 % 2 ^ 32) := by
  rw [BitVec.toNat_and, ← and_at192]; rfl

theorem or_spread {l0 l1 l2 l3 : ℕ} (h0 : l0 < 2 ^ 64) (h1 : l1 < 2 ^ 64) (h2 : l2 < 2 ^ 64) :
    l0 ||| 2 ^ 64 * l1 ||| (2 ^ 128 * l2 ||| 2 ^ 192 * l3) =
      l0 + 2 ^ 64 * l1 + 2 ^ 128 * l2 + 2 ^ 192 * l3 := by
  rw [Nat.or_comm l0, or_disj 64 l1 l0 h0, Nat.or_comm (2 ^ 128 * l2),
    or_disj 192 l3 _ (by omega), Nat.or_comm,
    show 2 ^ 192 * l3 + 2 ^ 128 * l2 = 2 ^ 128 * (2 ^ 64 * l3 + l2) from by ring,
    or_disj 128 _ _ (by omega)]
  ring

/-- A word's first four lanes, 64 bits apart. -/
def spreadLo (a : Word) : Word :=
  a >>> 224 ||| a >>> 128 &&& 79228162495817593519834398720#256 |||
    (a >>> 32 &&& 1461501636990620551282746369252908412224164331520#256 |||
      a <<< 64 &&& 26959946660873538059280334323183841250429478006438217036639575736320#256)

/-- A word's last four lanes, 64 bits apart, the last first. -/
def spreadHi (a : Word) : Word :=
  a >>> 96 &&& 4294967295#256 ||| a >>> 64 &&& 79228162495817593519834398720#256 |||
    (a >>> 32 &&& 1461501636990620551282746369252908412224164331520#256 |||
      a &&& 26959946660873538059280334323183841250429478006438217036639575736320#256)

/-- A word's last four lanes, 64 bits apart. -/
def spreadMid (b : Word) : Word :=
  spreadLo b >>> 64 |||
    b <<< 96 &&& 26959946660873538059280334323183841250429478006438217036639575736320#256

section
variable {a : Word} {x0 x1 x2 x3 x4 : ℕ}

theorem spreadLo_toNat (ha : a.toNat = lanes5 x0 x1 x2 x3 x4) (h1 : x1 < 2 ^ 32)
    (h2 : x2 < 2 ^ 32) (h3 : x3 < 2 ^ 32) (h4 : x4 < 2 ^ 32) :
    (spreadLo a).toNat = x0 + 2 ^ 64 * x1 + 2 ^ 128 * x2 + 2 ^ 192 * x3 := by
  have hlt := a.isLt
  unfold spreadLo
  simp only [BitVec.toNat_or, toNat_at64, toNat_at128, toNat_at192, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ha]
  have e0 : lanes5 x0 x1 x2 x3 x4 / 2 ^ 224 = x0 := by unfold lanes5; omega
  have e1 : lanes5 x0 x1 x2 x3 x4 / 2 ^ 128 / 2 ^ 64 % 2 ^ 32 = x1 := by unfold lanes5; omega
  have e2 : lanes5 x0 x1 x2 x3 x4 / 2 ^ 32 / 2 ^ 128 % 2 ^ 32 = x2 := by unfold lanes5; omega
  have e3 : lanes5 x0 x1 x2 x3 x4 * 2 ^ 64 % 2 ^ 256 / 2 ^ 192 % 2 ^ 32 = x3 := by
    unfold lanes5; omega
  have b0 : x0 < 2 ^ 32 := by rw [ha] at hlt; unfold lanes5 at hlt; omega
  rw [e0, e1, e2, e3]
  exact or_spread (by omega) (by omega) (by omega)

theorem spreadHi_toNat (ha : a.toNat = lanes5 x0 x1 x2 x3 x4) (h1 : x1 < 2 ^ 32)
    (h2 : x2 < 2 ^ 32) (h3 : x3 < 2 ^ 32) (h4 : x4 < 2 ^ 32) :
    (spreadHi a).toNat = x4 + 2 ^ 64 * x3 + 2 ^ 128 * x2 + 2 ^ 192 * x1 := by
  unfold spreadHi
  simp only [BitVec.toNat_or, toNat_at64, toNat_at128, toNat_at192, toNat_and32,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha]
  have e0 : lanes5 x0 x1 x2 x3 x4 / 2 ^ 96 % 2 ^ 32 = x4 := by unfold lanes5; omega
  have e1 : lanes5 x0 x1 x2 x3 x4 / 2 ^ 64 / 2 ^ 64 % 2 ^ 32 = x3 := by unfold lanes5; omega
  have e2 : lanes5 x0 x1 x2 x3 x4 / 2 ^ 32 / 2 ^ 128 % 2 ^ 32 = x2 := by unfold lanes5; omega
  have e3 : lanes5 x0 x1 x2 x3 x4 / 2 ^ 192 % 2 ^ 32 = x1 := by unfold lanes5; omega
  rw [e0, e1, e2, e3]
  exact or_spread (by omega) (by omega) (by omega)

theorem spreadMid_toNat (ha : a.toNat = lanes5 x0 x1 x2 x3 x4) (h1 : x1 < 2 ^ 32)
    (h2 : x2 < 2 ^ 32) (h3 : x3 < 2 ^ 32) (h4 : x4 < 2 ^ 32) :
    (spreadMid a).toNat = x1 + 2 ^ 64 * x2 + 2 ^ 128 * x3 + 2 ^ 192 * x4 := by
  unfold spreadMid
  rw [BitVec.toNat_or, toNat_at192, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, spreadLo_toNat ha h1 h2 h3 h4, ha]
  have e0 : (x0 + 2 ^ 64 * x1 + 2 ^ 128 * x2 + 2 ^ 192 * x3) / 2 ^ 64 =
      x1 + 2 ^ 64 * x2 + 2 ^ 128 * x3 := by
    have hlt := a.isLt
    rw [ha] at hlt; unfold lanes5 at hlt; omega
  have e1 : lanes5 x0 x1 x2 x3 x4 * 2 ^ 96 % 2 ^ 256 / 2 ^ 192 % 2 ^ 32 = x4 := by
    unfold lanes5; omega
  rw [e0, e1, Nat.or_comm, or_disj 192 _ _ (by omega)]
  omega

end

/-! ## The word function -/

/-- The result's coefficients, from the lanes of the products. -/
def eqOut (low high t a b : Word) : Word :=
  let c5 := high >>> 192
  let c6 := high >>> 128 &&& 18446744073709551615#256
  let c7 := high >>> 64 &&& 18446744073709551615#256
  let c8 := high &&& 18446744073709551615#256
  ((((low &&& 18446744073709551615#256) + c5 + (2342736498460624683008#256 - c8)) <<< 1 +
        (0#256 - (a >>> 224 + b >>> 224)) + 8522825733#256) % 2130706433#256) <<< 224 |||
      ((((low >>> 64 &&& 18446744073709551615#256) + c6) <<< 1 +
        (0#256 - ((a >>> 192 &&& 4294967295#256) + (b >>> 192 &&& 4294967295#256))) +
          8522825732#256) % 2130706433#256) <<< 192 |||
    (((((low >>> 128 &&& 18446744073709551615#256) + (2342736498460624683008#256 - c5) + c7 +
          c8) <<< 1 +
        (0#256 - ((a >>> 160 &&& 4294967295#256) + (b >>> 160 &&& 4294967295#256))) +
          8522825732#256) % 2130706433#256) <<< 160 |||
      (((low >>> 192 + (2342736498460624683008#256 - c6) + c8) <<< 1 +
        (0#256 - ((a >>> 128 &&& 4294967295#256) + (b >>> 128 &&& 4294967295#256))) +
          8522825732#256) % 2130706433#256) <<< 128) |||
    (((t + (2342736498460624683008#256 - c7)) <<< 1 +
        (0#256 - ((a >>> 96 &&& 4294967295#256) + (b >>> 96 &&& 4294967295#256))) +
          8522825732#256) % 2130706433#256) <<< 96

/-- `eq`, as the contracts compute it: the product's coefficients from three products of spread
words, twice each, less the two elements' own, and one. -/
def eqW (a b : Word) : Word :=
  eqOut (spreadLo a * spreadLo b) (spreadHi a * spreadHi b)
    ((spreadLo a * spreadMid b) >>> 192 + (a >>> 96 &&& 4294967295#256) * b >>> 224) a b

theorem toNat_subB (x : Word) : (2342736498460624683008#256 - x).toNat =
    (2 ^ 256 - x.toNat + 2342736498460624683008) % 2 ^ 256 := by
  rw [BitVec.toNat_sub]; rfl

theorem subB_toNat {c : Word} {C : ℕ} (hc : c.toNat = C) (h : C ≤ 2342736498460624683008) :
    (2342736498460624683008#256 - c).toNat = 2342736498460624683008 - C := by
  rw [toNat_subB, hc]; omega

/-- A coefficient before it is reduced: twice the product's, a multiple of the prime, less the
two elements' own. -/
theorem lane_toNat {mw s : Word} (c : Word) {M0 S : ℕ} (C : ℕ) (hm : mw.toNat = M0)
    (hs : s.toNat = S) (hc : c.toNat = C) (hS : S ≤ C) (hM : 2 * M0 + C < 2 ^ 256) :
    (mw <<< 1 + (0#256 - s) + c).toNat = 2 * M0 + C - S := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hm, hs, hc,
    Nat.shiftLeft_eq]
  show ((M0 * 2 ^ 1 % 2 ^ 256 + (2 ^ 256 - S + 0) % 2 ^ 256) % 2 ^ 256 + C) % 2 ^ 256 = _
  omega

theorem eqOut_toNat {low high t a b : Word} {L0 L1 L2 L3 H0 H1 H2 H3 T x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : ℕ}
    (hl : low.toNat = L0 + 2 ^ 64 * L1 + 2 ^ 128 * L2 + 2 ^ 192 * L3)
    (hh : high.toNat = H0 + 2 ^ 64 * H1 + 2 ^ 128 * H2 + 2 ^ 192 * H3) (ht : t.toNat = T)
    (ha : a.toNat = lanes5 x0 x1 x2 x3 x4) (hb : b.toNat = lanes5 y0 y1 y2 y3 y4)
    (hL0 : L0 < 2 ^ 64) (hL1 : L1 < 2 ^ 64) (hL2 : L2 < 2 ^ 64) (hL3 : L3 < 2 ^ 64)
    (hH0 : H0 < 2 ^ 64) (hH1 : H1 < 2 ^ 64) (hH2 : H2 < 2 ^ 64) (hH3 : H3 < 2 ^ 64)
    (hT : T < 2 ^ 65) (hx0 : x0 < 2 ^ 31) (hx1 : x1 < 2 ^ 31) (hx2 : x2 < 2 ^ 31)
    (hx3 : x3 < 2 ^ 31) (hx4 : x4 < 2 ^ 31) (hy0 : y0 < 2 ^ 31) (hy1 : y1 < 2 ^ 31)
    (hy2 : y2 < 2 ^ 31) (hy3 : y3 < 2 ^ 31) (hy4 : y4 < 2 ^ 31) :
    (eqOut low high t a b).toNat = lanes5
      ((2 * (L0 + H3 + (2342736498460624683008 - H0)) + 8522825733 - (x0 + y0)) % 2130706433)
      ((2 * (L1 + H2) + 8522825732 - (x1 + y1)) % 2130706433)
      ((2 * (L2 + (2342736498460624683008 - H3) + H1 + H0) + 8522825732 - (x2 + y2)) % 2130706433)
      ((2 * (L3 + (2342736498460624683008 - H2) + H0) + 8522825732 - (x3 + y3)) % 2130706433)
      ((2 * (T + (2342736498460624683008 - H1)) + 8522825732 - (x4 + y4)) % 2130706433) := by
  unfold eqOut
  extract_lets c5 c6 c7 c8
  have l0 : (low &&& 18446744073709551615#256).toNat = L0 := by
    rw [toNat_and64, hl]; exact lane0 _ _ _ hL0
  have l1 : (low >>> 64 &&& 18446744073709551615#256).toNat = L1 := by
    rw [toNat_and64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hl]
    exact lane1 _ _ hL0 hL1
  have l2 : (low >>> 128 &&& 18446744073709551615#256).toNat = L2 := by
    rw [toNat_and64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hl]
    exact lane2 _ hL0 hL1 hL2
  have l3 : (low >>> 192).toNat = L3 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hl]; exact lane3 _ hL0 hL1 hL2
  have k8 : c8.toNat = H0 := by
    rw [toNat_and64, hh]; exact lane0 _ _ _ hH0
  have k7 : c7.toNat = H1 := by
    rw [toNat_and64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hh]
    exact lane1 _ _ hH0 hH1
  have k6 : c6.toNat = H2 := by
    rw [toNat_and64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hh]
    exact lane2 _ hH0 hH1 hH2
  have k5 : c5.toNat = H3 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hh]; exact lane3 _ hH0 hH1 hH2
  obtain ⟨a0, a1, a2, a3, a4⟩ := lanes_read ha (by omega) (by omega) (by omega) (by omega)
  obtain ⟨b0, b1, b2, b3, b4⟩ := lanes_read hb (by omega) (by omega) (by omega) (by omega)
  refine assemble (r0 := (2 * (L0 + H3 + (2342736498460624683008 - H0)) + 8522825733 - (x0 + y0)) % 2130706433)
    (r1 := (2 * (L1 + H2) + 8522825732 - (x1 + y1)) % 2130706433)
    (r2 := (2 * (L2 + (2342736498460624683008 - H3) + H1 + H0) + 8522825732 - (x2 + y2)) % 2130706433)
    (r3 := (2 * (L3 + (2342736498460624683008 - H2) + H0) + 8522825732 - (x3 + y3)) % 2130706433)
    (r4 := (2 * (T + (2342736498460624683008 - H1)) + 8522825732 - (x4 + y4)) % 2130706433) ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [toNat_modP, lane_toNat 8522825733#256 8522825733 (add_toNat (add_toNat l0 k5 (by omega))
      (subB_toNat k8 (by omega)) (by omega)) (add_toNat a0 b0 (by omega)) rfl (by omega)
      (by omega)]
  · rw [toNat_modP, lane_toNat 8522825732#256 8522825732 (add_toNat l1 k6 (by omega))
      (add_toNat a1 b1 (by omega)) rfl (by omega) (by omega)]
  · rw [toNat_modP, lane_toNat 8522825732#256 8522825732 (add_toNat (add_toNat (add_toNat l2
      (subB_toNat k5 (by omega)) (by omega)) k7 (by omega)) k8 (by omega))
      (add_toNat a2 b2 (by omega)) rfl (by omega) (by omega)]
  · rw [toNat_modP, lane_toNat 8522825732#256 8522825732 (add_toNat (add_toNat l3
      (subB_toNat k6 (by omega)) (by omega)) k8 (by omega)) (add_toNat a3 b3 (by omega)) rfl
      (by omega) (by omega)]
  · rw [toNat_modP, lane_toNat 8522825732#256 8522825732 (add_toNat ht
      (subB_toNat k7 (by omega)) (by omega)) (add_toNat a4 b4 (by omega)) rfl (by omega)
      (by omega)]

/-- `eq` on words whose lanes are small: the coefficients, reduced. -/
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
  have hla := spreadLo_toNat ha (by omega) (by omega) (by omega) (by omega)
  have hlb := spreadLo_toNat hb (by omega) (by omega) (by omega) (by omega)
  have hha := spreadHi_toNat ha (by omega) (by omega) (by omega) (by omega)
  have hhb := spreadHi_toNat hb (by omega) (by omega) (by omega) (by omega)
  have hmb := spreadMid_toNat hb (by omega) (by omega) (by omega) (by omega)
  have hlow : (spreadLo a * spreadLo b).toNat = x0 * y0 + 2 ^ 64 * (x0 * y1 + x1 * y0) + 2 ^ 128 * (x0 * y2 + x1 * y1 + x2 * y0) +
      2 ^ 192 * ((x0 * y3 + x1 * y2) + (x2 * y1 + x3 * y0)) := by
    rw [BitVec.toNat_mul, hla, hlb,
      show (x0 + 2 ^ 64 * x1 + 2 ^ 128 * x2 + 2 ^ 192 * x3) *
          (y0 + 2 ^ 64 * y1 + 2 ^ 128 * y2 + 2 ^ 192 * y3) =
        x0 * y0 + 2 ^ 64 * (x0 * y1 + x1 * y0) + 2 ^ 128 * (x0 * y2 + x1 * y1 + x2 * y0) + 2 ^ 192 * ((x0 * y3 + x1 * y2) + (x2 * y1 + x3 * y0)) +
          2 ^ 256 * ((x1 * y3 + x2 * y2 + x3 * y1) + 2 ^ 64 * (x2 * y3 + x3 * y2) +
            2 ^ 128 * (x3 * y3)) from by ring]
    exact lanes4_mod _ (w1 (pb hx0 hy0)) (w2 (s2 (pb hx0 hy1) (pb hx1 hy0)))
      (s3 (pb hx0 hy2) (pb hx1 hy1) (pb hx2 hy0)) (s22 (s2 (pb hx0 hy3) (pb hx1 hy2)) (s2 (pb hx2 hy1) (pb hx3 hy0)))
  have hhigh : (spreadHi a * spreadHi b).toNat = x4 * y4 + 2 ^ 64 * (x4 * y3 + x3 * y4) + 2 ^ 128 * (x4 * y2 + x3 * y3 + x2 * y4) +
      2 ^ 192 * ((x4 * y1 + x3 * y2) + (x2 * y3 + x1 * y4)) := by
    rw [BitVec.toNat_mul, hha, hhb,
      show (x4 + 2 ^ 64 * x3 + 2 ^ 128 * x2 + 2 ^ 192 * x1) *
          (y4 + 2 ^ 64 * y3 + 2 ^ 128 * y2 + 2 ^ 192 * y1) =
        x4 * y4 + 2 ^ 64 * (x4 * y3 + x3 * y4) + 2 ^ 128 * (x4 * y2 + x3 * y3 + x2 * y4) + 2 ^ 192 * ((x4 * y1 + x3 * y2) + (x2 * y3 + x1 * y4)) +
          2 ^ 256 * ((x3 * y1 + x2 * y2 + x1 * y3) + 2 ^ 64 * (x2 * y1 + x1 * y2) +
            2 ^ 128 * (x1 * y1)) from by ring]
    exact lanes4_mod _ (w1 (pb hx4 hy4)) (w2 (s2 (pb hx4 hy3) (pb hx3 hy4)))
      (s3 (pb hx4 hy2) (pb hx3 hy3) (pb hx2 hy4)) (s22 (s2 (pb hx4 hy1) (pb hx3 hy2)) (s2 (pb hx2 hy3) (pb hx1 hy4)))
  have hmid : (spreadLo a * spreadMid b).toNat = x0 * y1 + 2 ^ 64 * (x0 * y2 + x1 * y1) + 2 ^ 128 * (x0 * y3 + x1 * y2 + x2 * y1) +
      2 ^ 192 * ((x0 * y4 + x1 * y3) + (x2 * y2 + x3 * y1)) := by
    rw [BitVec.toNat_mul, hla, hmb,
      show (x0 + 2 ^ 64 * x1 + 2 ^ 128 * x2 + 2 ^ 192 * x3) *
          (y1 + 2 ^ 64 * y2 + 2 ^ 128 * y3 + 2 ^ 192 * y4) =
        x0 * y1 + 2 ^ 64 * (x0 * y2 + x1 * y1) + 2 ^ 128 * (x0 * y3 + x1 * y2 + x2 * y1) + 2 ^ 192 * ((x0 * y4 + x1 * y3) + (x2 * y2 + x3 * y1)) +
          2 ^ 256 * ((x1 * y4 + x2 * y3 + x3 * y2) + 2 ^ 64 * (x2 * y4 + x3 * y3) +
            2 ^ 128 * (x3 * y4)) from by ring]
    exact lanes4_mod _ (w1 (pb hx0 hy1)) (w2 (s2 (pb hx0 hy2) (pb hx1 hy1)))
      (s3 (pb hx0 hy3) (pb hx1 hy2) (pb hx2 hy1)) (s22 (s2 (pb hx0 hy4) (pb hx1 hy3)) (s2 (pb hx2 hy2) (pb hx3 hy1)))
  have hm3 : ((spreadLo a * spreadMid b) >>> 192).toNat = ((x0 * y4 + x1 * y3) + (x2 * y2 + x3 * y1)) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hmid]
    exact lane3 _ (w1 (pb hx0 hy1)) (w2 (s2 (pb hx0 hy2) (pb hx1 hy1)))
      (s3 (pb hx0 hy3) (pb hx1 hy2) (pb hx2 hy1))
  obtain ⟨-, -, -, -, a4⟩ := lanes_read ha (by omega) (by omega) (by omega) (by omega)
  obtain ⟨b0, -⟩ := lanes_read hb (by omega) (by omega) (by omega) (by omega)
  have h40 : ((a >>> 96 &&& 4294967295#256) * b >>> 224).toNat = x4 * y0 := by
    rw [BitVec.toNat_mul, a4, b0]
    exact Nat.mod_eq_of_lt (lt_trans (pb hx4 hy0) (by norm_num))
  have hM3 := s22 (s2 (pb hx0 hy4) (pb hx1 hy3)) (s2 (pb hx2 hy2) (pb hx3 hy1))
  have h62 := pb hx4 hy0
  exact eqOut_toNat hlow hhigh (add_toNat hm3 h40 (by omega)) ha hb (w1 (pb hx0 hy0))
    (w2 (s2 (pb hx0 hy1) (pb hx1 hy0))) (s3 (pb hx0 hy2) (pb hx1 hy1) (pb hx2 hy0))
    (s22 (s2 (pb hx0 hy3) (pb hx1 hy2)) (s2 (pb hx2 hy1) (pb hx3 hy0))) (w1 (pb hx4 hy4))
    (w2 (s2 (pb hx4 hy3) (pb hx3 hy4))) (s3 (pb hx4 hy2) (pb hx3 hy3) (pb hx2 hy4))
    (s22 (s2 (pb hx4 hy1) (pb hx3 hy2)) (s2 (pb hx2 hy3) (pb hx1 hy4))) (by omega) hx0 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4

/-! ## It is the extension's -/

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
  exact h

end ZkEvm
