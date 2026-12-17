module

public import ZkEvm.Air
public import ZkEvm.DotLanes

@[expose] public section

/-!
# Radix-80 scalar products

The AIR matrix path packs five coefficients into two words per weight. The 80-bit spacing
leaves room for all sixteen products even for an unreduced 32-bit scalar.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- A weight's first three coefficients, each in 80 bits of one word. -/
def radLo (a : Word) : Word :=
  a >>> 224 ||| a >>> 112 &&& 5192296857325901808915867154513920#256 |||
    a &&& 6277101733925179126504886505003981583386072424808101969920#256

/-- A weight's last two coefficients, each in 80 bits of one word. -/
def radHi (a : Word) : Word :=
  a >>> 128 &&& 4294967295#256 ||| a >>> 16 &&& 5192296857325901808915867154513920#256

theorem ofNat_shl6 (i : ℕ) : BitVec.ofNat 256 i <<< 6 = BitVec.ofNat 256 (64 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- The inlined matrix setup allocates 1024 bytes and writes each of sixteen
weights in two words, a coefficient every 80 bits. -/
theorem hashAir_prepareRadix80_spec {src : Word} {l : List Word} (hl : 124 ≤ l.length)
    {Q : Flow → List Word → Machine → Prop} (hy : m.load 416#256 = src)
    (hf2 : free m < 2 ^ 64) (hs : 96 ≤ src.toNat ∧ src.toNat + 512 ≤ free m)
    (h : ∀ (l' : List Word) m', l'.getD 119 0 = m.load 64#256 →
      l'.getD 120 0 = m.load 64#256 + 1024#256 →
      (∀ i, i < 16 → m'.load (m.load 64#256 + BitVec.ofNat 256 (64 * i)) = radLo (m.load (src + BitVec.ofNat 256 i <<< 5)) ∧
        m'.load (m.load 64#256 + BitVec.ofNat 256 (64 * i) + 32#256) = radHi (m.load (src + BitVec.ofNat 256 i <<< 5))) →
      m'.load 64#256 = m.load 64#256 + 1024#256 →
      (∀ k, ¬(64 ≤ k ∧ k < 96) → ¬(free m ≤ k ∧ k < free m + 1024) → m'.byte k = m.byte k) →
      Q .next l' m') :
    SExecs R env ((hashAir.drop 210).take 5) l m Q := by
  yul_run
  yul_locals
  rename_i tf v1 h1 vEnd hEnd tfEnd v2 h2
  subst v1 vEnd v2
  have c := c64
  have hP : (m.load 64#256).toNat = free m := rfl
  have dA : ∀ j, j ≤ 16 → (m.load 64#256 + BitVec.ofNat 256 (64 * j)).toNat = free m + 64 * j :=
    fun j hj => by rw [toNat_addLit (by omega), hP]
  have dB : ∀ j, j < 16 → (m.load 64#256 + BitVec.ofNat 256 (64 * j) + 32#256).toNat = free m + 64 * j + 32 :=
    fun j hj => by rw [toNat_addLit (by rw [dA j (by omega)]; omega), dA j (by omega)]
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m2 => ∃ i : ℕ, 124 ≤ l'.length ∧
      l'.getD 119 0 = m.load 64#256 ∧ l'.getD 120 0 = m.load 64#256 + 1024#256 ∧
      l'.getD 121 0 = BitVec.ofNat 256 i ∧ i ≤ 16 ∧
      (∀ j, j < i → m2.load (m.load 64#256 + BitVec.ofNat 256 (64 * j)) = radLo (m.load (src + BitVec.ofNat 256 j <<< 5)) ∧
        m2.load (m.load 64#256 + BitVec.ofNat 256 (64 * j) + 32#256) = radHi (m.load (src + BitVec.ofNat 256 j <<< 5))) ∧
      m2.load 64#256 = m.load 64#256 + 1024#256 ∧
      ∀ k, ¬(64 ≤ k ∧ k < 96) → ¬(free m ≤ k ∧ k < free m + 1024) → m2.byte k = m.byte k)
    ⟨0, by simpa, by yul_locals, by yul_locals, by yul_locals, Nat.zero_le _,
      fun j hj => absurd hj (Nat.not_lt_zero _), Machine.load_store _ _ _,
      fun k hk _ => Machine.byte_store_ne _ _ (by omega)⟩ ?_
  rintro l' m2 ⟨i, hl', h119, h120, h121, hi16, hdone, h64, hframe⟩
  have hiN : (BitVec.ofNat 256 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  yul_run
  · rename_i hge
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, h121, hiN,
      show (16#256 : Word).toNat = 16 from rfl] at hge
    have hi : i = 16 := by omega
    subst hi
    exact h l' m2 h119 h120 hdone h64 hframe
  yul_locals
  rename_i hlt tf0 tf3 v3 h3 v4 v2 h4 tf4 tf5 h2
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, h121, hiN,
    show (16#256 : Word).toNat = 16 from rfl] at hlt
  have hsrc := wordIndex16_toNat (src := src) (i := i) (by omega) hlt
  have ha : m2.load (src + BitVec.ofNat 256 i <<< 5) = m.load (src + BitVec.ofNat 256 i <<< 5) :=
    load_kept fun k _ _ => hframe k (by omega) (by omega)
  have hptr : m2.load 416#256 = src := by
    rw [← hy]
    exact load_kept fun k h1 h2 => hframe k
      (by rw [show (416#256).toNat = 416 from rfl] at h1; omega)
      (by rw [show (416#256).toNat = 416 from rfl] at h2; omega)
  rw [h121, hptr, ha] at h3
  rw [h119, h121, ofNat_shl6] at h4
  rw [h121, ofNat_succ] at h2
  subst v3 v4 v2
  have e0 := dA i (by omega)
  have e1 := dB i hlt
  refine fun _ => ⟨i + 1, hl', h119, h120, rfl, hlt, fun j hj => ?_, ?_, fun k h1 h2 => ?_⟩
  · by_cases hji : j < i
    · have f0 := dA j (by omega)
      have f1 := dB j (by omega)
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact hdone j hji
    · have e : j = i := by omega
      subst e
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store, Machine.load_store]
      exact ⟨rfl, rfl⟩
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
    exact h64
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
    exact hframe k h1 h2

/-! ## The matrix inner product -/

/-- Sixteen scalars against sixteen words, in the machine's arithmetic. -/
def dot16 (s l : ℕ → Word) : Word :=
  s 0 * l 0 + s 1 * l 1 + s 2 * l 2 + s 3 * l 3 + s 4 * l 4 + s 5 * l 5 + s 6 * l 6 + s 7 * l 7 + s 8 * l 8 + s 9 * l 9 + s 10 * l 10 + s 11 * l 11 + s 12 * l 12 + s 13 * l 13 + s 14 * l 14 + s 15 * l 15

/-- The five coefficients, reduced and put in their places. -/
def radix80Out (a b : Word) : Word :=
  ((a &&& 1208925819614629174706175#256) % 2130706433#256) <<< 224 |||
      ((a >>> 80 &&& 1208925819614629174706175#256) % 2130706433#256) <<< 192 |||
    (a >>> 160 % 2130706433#256) <<< 160 |||
  (((b &&& 1208925819614629174706175#256) % 2130706433#256) <<< 128 |||
    (b >>> 80 % 2130706433#256) <<< 96)

theorem radLo_toNat {a : Word} {c0 c1 c2 c3 c4 : ℕ} (ha : a.toNat = lanes5 c0 c1 c2 c3 c4)
    (h0 : c0 < 2 ^ 32) (h1 : c1 < 2 ^ 32) (h2 : c2 < 2 ^ 32) (h3 : c3 < 2 ^ 32)
    (h4 : c4 < 2 ^ 32) : (radLo a).toNat = c0 + c1 * 2 ^ 80 + c2 * 2 ^ 160 := by
  have e1 : (5192296857325901808915867154513920#256 : Word).toNat = (2 ^ 32 - 1) * 2 ^ 80 := by
    decide
  have e2 : (6277101733925179126504886505003981583386072424808101969920#256 : Word).toNat =
      (2 ^ 32 - 1) * 2 ^ 160 := by decide
  have d0 : lanes5 c0 c1 c2 c3 c4 / 2 ^ 224 = c0 := by unfold lanes5; omega
  have d1 : lanes5 c0 c1 c2 c3 c4 / 2 ^ 112 / 2 ^ 80 % 2 ^ 32 = c1 := by unfold lanes5; omega
  have d2 : lanes5 c0 c1 c2 c3 c4 / 2 ^ 160 % 2 ^ 32 = c2 := by unfold lanes5; omega
  unfold radLo
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, ha, e1, e2, and_field, and_field, d0, d1, d2,
    or_add _ _ 80 (by omega), or_add _ _ 160 (by omega)]

theorem radHi_toNat {a : Word} {c0 c1 c2 c3 c4 : ℕ} (ha : a.toNat = lanes5 c0 c1 c2 c3 c4)
    (h3 : c3 < 2 ^ 32) (h4 : c4 < 2 ^ 32) : (radHi a).toNat = c3 + c4 * 2 ^ 80 := by
  have e1 : (5192296857325901808915867154513920#256 : Word).toNat = (2 ^ 32 - 1) * 2 ^ 80 := by
    decide
  have d3 : lanes5 c0 c1 c2 c3 c4 / 2 ^ 128 % 2 ^ 32 = c3 := by unfold lanes5; omega
  have d4 : lanes5 c0 c1 c2 c3 c4 / 2 ^ 16 / 2 ^ 80 % 2 ^ 32 = c4 := by unfold lanes5; omega
  unfold radHi
  rw [BitVec.toNat_or, toNat_and32, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ha, e1,
    and_field, d3, d4, or_add _ _ 80 (by omega)]

theorem dot16_eq (s l : ℕ → Word) :
    dot16 s l = BitVec.ofNat 256 (∑ j ∈ Finset.range 16, (s j).toNat * (l j).toNat) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, BitVec.ofNat_add,
    BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, dot16]

theorem sum3 (s a b c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, s j * (a j + b j * 2 ^ 80 + c j * 2 ^ 160) =
      ∑ j ∈ Finset.range n, s j * a j + (∑ j ∈ Finset.range n, s j * b j) * 2 ^ 80 +
        (∑ j ∈ Finset.range n, s j * c j) * 2 ^ 160 := by
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum2 (s a b : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, s j * (a j + b j * 2 ^ 80) =
      ∑ j ∈ Finset.range n, s j * a j + (∑ j ∈ Finset.range n, s j * b j) * 2 ^ 80 := by
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Sixteen products of numbers of 32 bits do not fill 80 bits. -/
theorem sum_lt80 {s c : ℕ → ℕ} (hs : ∀ j, j < 16 → s j < 2 ^ 32)
    (hc : ∀ j, j < 16 → c j < 2 ^ 32) : ∑ j ∈ Finset.range 16, s j * c j < 2 ^ 80 := by
  have h : ∑ j ∈ Finset.range 16, s j * c j ≤ ∑ _j ∈ Finset.range 16, 2 ^ 64 :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.mp hj
      calc s j * c j ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul (hs j hj).le (hc j hj).le
        _ = 2 ^ 64 := by norm_num
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  omega

theorem toNat_and80 (x : Word) : (x &&& 1208925819614629174706175#256).toNat = x.toNat % 2 ^ 80 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 80

theorem radix80Out_toNat {a b : Word} {A0 A1 A2 B0 B1 : ℕ}
    (ha : a.toNat = A0 + A1 * 2 ^ 80 + A2 * 2 ^ 160) (hb : b.toNat = B0 + B1 * 2 ^ 80)
    (h0 : A0 < 2 ^ 80) (h1 : A1 < 2 ^ 80) (h3 : B0 < 2 ^ 80) :
    (radix80Out a b).toNat = lanes5 (A0 % 2130706433) (A1 % 2130706433) (A2 % 2130706433)
      (B0 % 2130706433) (B1 % 2130706433) := by
  unfold radix80Out
  rw [or_regroup]
  refine assemble ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [toNat_modP, toNat_and80, ha]; congr 1; omega
  · rw [toNat_modP, toNat_and80, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha]
    congr 1; omega
  · rw [toNat_modP, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha]; congr 1; omega
  · rw [toNat_modP, toNat_and80, hb]; congr 1; omega
  · rw [toNat_modP, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hb]; congr 1; omega

/-- The two radix-80 sums encode the matrix row's inner product with the weights. -/
theorem radix80Out_packed {s lo hi : ℕ → Word} {w : ℕ → EF}
    (hs : ∀ j, j < 16 → (s j).toNat < 2 ^ 32)
    (hlo : ∀ j, j < 16 → lo j = radLo (packed (w j)))
    (hhi : ∀ j, j < 16 → hi j = radHi (packed (w j))) :
    radix80Out (dot16 s lo) (dot16 s hi) =
      packed (∑ j ∈ Finset.range 16, EF.ofBase (((s j).toNat : ℕ) : F) * w j) := by
  have hA : (dot16 s lo).toNat = ∑ j ∈ Finset.range 16, (s j).toNat * (w j).c0.val +
      (∑ j ∈ Finset.range 16, (s j).toNat * (w j).c1.val) * 2 ^ 80 +
      (∑ j ∈ Finset.range 16, (s j).toNat * (w j).c2.val) * 2 ^ 160 := by
    rw [dot16_eq, BitVec.toNat_ofNat, Finset.sum_congr rfl (fun j hj => by
      rw [hlo j (Finset.mem_range.mp hj), radLo_toNat (packed_lanes _) (lt32 _) (lt32 _)
        (lt32 _) (lt32 _) (lt32 _)]), sum3]
    have b0 := sum_lt80 hs (fun j _ => lt32 (w j).c0)
    have b1 := sum_lt80 hs (fun j _ => lt32 (w j).c1)
    have b2 := sum_lt80 hs (fun j _ => lt32 (w j).c2)
    exact Nat.mod_eq_of_lt (by omega)
  have hB : (dot16 s hi).toNat = ∑ j ∈ Finset.range 16, (s j).toNat * (w j).c3.val +
      (∑ j ∈ Finset.range 16, (s j).toNat * (w j).c4.val) * 2 ^ 80 := by
    rw [dot16_eq, BitVec.toNat_ofNat, Finset.sum_congr rfl (fun j hj => by
      rw [hhi j (Finset.mem_range.mp hj), radHi_toNat (packed_lanes _) (lt32 _) (lt32 _)]), sum2]
    have b3 := sum_lt80 hs (fun j _ => lt32 (w j).c3)
    have b4 := sum_lt80 hs (fun j _ => lt32 (w j).c4)
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [packed_lanes, radix80Out_toNat hA hB (sum_lt80 hs (fun j _ => lt32 (w j).c0))
    (sum_lt80 hs (fun j _ => lt32 (w j).c1)) (sum_lt80 hs (fun j _ => lt32 (w j).c3))]
  refine lanes5_congr (val_of_cast ?_) (val_of_cast ?_) (val_of_cast ?_) (val_of_cast ?_)
    (val_of_cast ?_)
  · rw [sum_c0, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c1, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c2, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c3, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c4, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]

end ZkEvm
