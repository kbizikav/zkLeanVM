module

public import ZkEvm.DotLanes
public import ZkEvm.Merkle
public import ZkEvm.TableDot

@[expose] public section

/-!
# The transposed base-field dot product

A calldata word contains eight scalars in big-endian order. Each parity gives four lanes.
The table reverses those lanes so that the coefficient of `2^192` in a product is exactly
a four-term scalar product. The bounds on the lower three coefficients exclude carries.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

def lanes64 (a b c d : ℕ) : ℕ := a + 2 ^ 64 * b + 2 ^ 128 * c + 2 ^ 192 * d

/-- The terms of higher degree disappear in the multiplication modulo `2^256`. -/
theorem highLane_product {x y : Word} {x0 x1 x2 x3 y0 y1 y2 y3 : ℕ}
    (hx : x.toNat = lanes64 x3 x2 x1 x0) (hy : y.toNat = lanes64 y0 y1 y2 y3)
    (hx0 : x0 < 2 ^ 31) (hx1 : x1 < 2 ^ 31) (hx2 : x2 < 2 ^ 31) (hx3 : x3 < 2 ^ 31)
    (hy0 : y0 < 2 ^ 31) (hy1 : y1 < 2 ^ 31) (hy2 : y2 < 2 ^ 31) (hy3 : y3 < 2 ^ 31) :
    ((x * y) >>> 192).toNat = x0 * y0 + x1 * y1 + (x2 * y2 + x3 * y3) := by
  have h0 := w1 (pb hx3 hy0)
  have h1 := w2 (s2 (pb hx2 hy0) (pb hx3 hy1))
  have h2 := s3 (pb hx1 hy0) (pb hx2 hy1) (pb hx3 hy2)
  have h3 := s22 (s2 (pb hx0 hy0) (pb hx1 hy1)) (s2 (pb hx2 hy2) (pb hx3 hy3))
  have cross : lanes64 x3 x2 x1 x0 * lanes64 y0 y1 y2 y3 =
      x3 * y0 + 2 ^ 64 * (x2 * y0 + x3 * y1) +
      2 ^ 128 * (x1 * y0 + x2 * y1 + x3 * y2) +
      2 ^ 192 * (x0 * y0 + x1 * y1 + (x2 * y2 + x3 * y3)) +
      2 ^ 256 * (x0 * y1 + x1 * y2 + x2 * y3 + 2 ^ 64 * (x0 * y2 + x1 * y3) +
        2 ^ 128 * (x0 * y3)) := by
    unfold lanes64
    ring
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, hx, hy, cross,
    lanes4_mod _ h0 h1 h2 h3, lane3 _ h0 h1 h2]

private theorem parity_lanes (x : Word) :
    (x &&& BitVec.ofNat 256 parityMask).toNat = lanes64 (x.toNat / 2 ^ 0 % 2 ^ 32)
      (x.toNat / 2 ^ 64 % 2 ^ 32) (x.toNat / 2 ^ 128 % 2 ^ 32) (x.toNat / 2 ^ 192 % 2 ^ 32) := by
  rw [BitVec.toNat_and, and_split 192,
    show (BitVec.ofNat 256 parityMask).toNat % 2 ^ 192 =
      1461501636990620551361974531748726005748293697535 from rfl,
    show (BitVec.ofNat 256 parityMask).toNat / 2 ^ 192 = 4294967295 from rfl,
    and_lanes, and_low32]
  unfold lanes64
  omega

private theorem transpose4_toNat (a b c d : Word) :
    (transpose4 a b c d).toNat =
      lanes64 (a >>> 224).toNat (b >>> 224).toNat (c >>> 224).toNat (d >>> 224).toNat := by
  have e1 : (79228162495817593519834398720#256).toNat = (2 ^ 32 - 1) * 2 ^ 64 := by decide
  have e2 : (1461501636990620551282746369252908412224164331520#256).toNat =
      (2 ^ 32 - 1) * 2 ^ 128 := by decide
  have e3 : (26959946660873538059280334323183841250429478006438217036639575736320#256).toNat =
      (2 ^ 32 - 1) * 2 ^ 192 := by decide
  unfold transpose4 lanes64
  rw [← BitVec.or_assoc]
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, e1, e2, e3, and_field]
  rw [or_add _ _ 64 (by omega), or_add _ _ 128 (by omega), or_add _ _ 192 (by omega)]
  omega

private def coeffNat (x : EF) : ℕ → ℕ
  | 0 => x.c0.val
  | 1 => x.c1.val
  | 2 => x.c2.val
  | 3 => x.c3.val
  | 4 => x.c4.val
  | _ => 0

private theorem coeff_lt (x : EF) {k : ℕ} (hk : k < 5) : coeffNat x k < 2 ^ 31 := by
  interval_cases k <;> simp only [coeffNat] <;> exact lt31 _

private theorem coeff_shift (x : EF) {k : ℕ} (hk : k < 5) :
    ((packed x <<< (32 * k)) >>> 224).toNat = coeffNat x k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, packed_lanes, lanes5]
  have h0 := lt31 x.c0
  have h1 := lt31 x.c1
  have h2 := lt31 x.c2
  have h3 := lt31 x.c3
  have h4 := lt31 x.c4
  interval_cases k <;> simp only [coeffNat, Nat.reduceMul] <;> omega

def baseScalar (cd : Array UInt8) (src : Word) (j : ℕ) : ℕ :=
  u32be cd (src.toNat + 4 * j)

variable {m : Machine} {cd : Array UInt8} {src ptr : Word} {g q k n : ℕ} {w : ℕ → EF}

private theorem rowLane (cd : Array UInt8) (hsrc : src.toNat + 32 * g < 2 ^ 256)
    (hq : q < 2) {i : ℕ} (hi : i < 4) :
    ((groupWord cd src g >>> (32 * q)).toNat / 2 ^ (64 * (3 - i))) % 2 ^ 32 =
      baseScalar cd src (8 * g + (1 - q) + 2 * i) := by
  rw [groupWord, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← pow_add, show 32 * q + 64 * (3 - i) = 32 * (7 - (1 - q + 2 * i)) by omega,
    toNat_addLit hsrc, lane_be cd _ (by omega), baseScalar]
  congr 1
  omega

private theorem parity_toNat (cd : Array UInt8) (hsrc : src.toNat + 32 * g < 2 ^ 256)
    (hq : q < 2) :
    let i := 8 * g + (1 - q)
    (groupWord cd src g >>> (32 * q) &&& BitVec.ofNat 256 parityMask).toNat =
      lanes64 (baseScalar cd src (i + 6)) (baseScalar cd src (i + 4))
        (baseScalar cd src (i + 2)) (baseScalar cd src i) := by
  dsimp only
  rw [parity_lanes]
  congr 1
  · exact rowLane cd hsrc hq (show 3 < 4 by decide)
  · exact rowLane cd hsrc hq (show 2 < 4 by decide)
  · exact rowLane cd hsrc hq (show 1 < 4 by decide)
  · exact rowLane cd hsrc hq (show 0 < 4 by decide)

private def termAt (cd : Array UInt8) (src : Word) (w : ℕ → EF) (k i : ℕ) : ℕ :=
  baseScalar cd src i * coeffNat (w i) k

private theorem parity_product (ht : BaseTable m ptr (fun i => packed (w i)) n)
    (hs : ∀ j, j < 8 * n → baseScalar cd src j < 2 ^ 31)
    (hsrc : src.toNat + 32 * g < 2 ^ 256) (hg : g < n) (hq : q < 2) (hk : k < 5) :
    let i := 8 * g + (1 - q)
    let term := termAt cd src w k
    (((groupWord cd src g >>> (32 * q) &&& BitVec.ofNat 256 parityMask) *
      m.load (tableAt ptr g q k)) >>> 192).toNat =
      term i + term (i + 2) + (term (i + 4) + term (i + 6)) := by
  dsimp only [termAt]
  rw [ht g q k hg hq hk]
  refine highLane_product (parity_toNat cd hsrc hq) ?_ (hs _ (by omega)) (hs _ (by omega))
    (hs _ (by omega)) (hs _ (by omega)) (coeff_lt _ hk) (coeff_lt _ hk) (coeff_lt _ hk)
    (coeff_lt _ hk)
  simp only [tableWord, transpose4_toNat, coeff_shift _ hk]

private theorem tableOffset (p : Word) (g k q : ℕ) :
    p + BitVec.ofNat 256 (320 * g) + BitVec.ofNat 256 (64 * k + 32 * q) = tableAt p g q k := by
  unfold tableAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 320 * g + (64 * k + 32 * q) =
    320 * g + 32 * q + 64 * k by omega]

private theorem high_add (x y : Word) :
    (x >>> 192 + y >>> 192).toNat = (x >>> 192).toNat + (y >>> 192).toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem groupDot_sum (ht : BaseTable m ptr (fun i => packed (w i)) n)
    (hs : ∀ j, j < 8 * n → baseScalar cd src j < 2 ^ 31)
    (hsrc : src.toNat + 32 * g < 2 ^ 256) (hg : g < n) (hk : k < 5) :
    (groupDot m (ptr + BitVec.ofNat 256 (320 * g)) (groupWord cd src g) k).toNat =
      ∑ i ∈ Finset.range 8, termAt cd src w k (8 * g + i) := by
  have odd := parity_product ht hs hsrc hg (show 0 < 2 by decide) hk
  have even := parity_product ht hs hsrc hg (show 1 < 2 by decide) hk
  rw [← tableOffset] at odd even
  simp only [Nat.mul_zero, BitVec.ushiftRight_zero, Nat.mul_one, Nat.sub_zero, Nat.sub_self,
    Nat.add_zero] at odd even
  rw [groupDot, high_add, odd, even]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
  ac_rfl

private theorem runningSum_bound (cd : Array UInt8) (m : Machine) (src ptr : Word) (k g : ℕ) :
    (runningSum cd m src ptr k g).toNat ≤ 2 ^ 65 * g := by
  induction g with
  | zero => simp [runningSum]
  | succ g ih =>
    rw [runningSum, BitVec.toNat_add]
    refine le_trans (Nat.mod_le _ _) ?_
    rw [groupDot, high_add]
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

private theorem runningSum_eq (ht : BaseTable m ptr (fun i => packed (w i)) n)
    (hs : ∀ j, j < 8 * n → baseScalar cd src j < 2 ^ 31) (hn : n ≤ 4)
    (hsrc : src.toNat + 32 * n < 2 ^ 256) (hg : g ≤ n) (hk : k < 5) :
    (runningSum cd m src ptr k g).toNat =
      ∑ i ∈ Finset.range (8 * g), termAt cd src w k i := by
  induction g with
  | zero => simp [runningSum]
  | succ g ih =>
    rw [runningSum, BitVec.toNat_add, Nat.mod_eq_of_lt, ih (by omega),
      groupDot_sum ht hs (by omega) hg hk, Nat.mul_succ, Finset.sum_range_add]
    have h := runningSum_bound cd m src ptr k g
    rw [groupDot, high_add]
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

/-- The field inner product with the row of four-byte big-endian scalars starting at `p`. -/
def baseDot (cd : Array UInt8) (p : ℕ) (w : ℕ → EF) (count : ℕ) : EF :=
  ∑ i ∈ Finset.range count, EF.ofBase (u32be cd (p + 4 * i) : F) * w i

/-- Four products per 64-bit lane fit for every 31-bit scalar. The canonicality check of
the Merkle row gives the stronger bound by the field modulus. -/
theorem tableOut_packed (ht : BaseTable m ptr (fun i => packed (w i)) n)
    (hs : ∀ j, j < 8 * n → baseScalar cd src j < 2 ^ 31) (hn : n ≤ 4)
    (hsrc : src.toNat + 32 * n < 2 ^ 256) :
    tableOut cd m src ptr n = packed (baseDot cd src.toNat w (8 * n)) := by
  have hd (k : ℕ) (hk : k < 5) :
      (runningSum cd m src ptr k n % 2130706433#256).toNat =
      (∑ i ∈ Finset.range (8 * n), termAt cd src w k i) % 2130706433 := by
    rw [toNat_modP, runningSum_eq ht hs hn hsrc (le_refl n) hk]
  apply BitVec.eq_of_toNat_eq
  rw [tableOut, assembleDot, groupCount, ite_eq_left hsrc, or_regroup, packed_lanes, baseDot]
  refine assemble ?_ ?_ ?_ ?_ ?_ (lt32 _) (lt32 _) (lt32 _) (lt32 _) (lt32 _)
  all_goals
    first
    | rw [hd 0 (by decide), sum_c0]
    | rw [hd 1 (by decide), sum_c1]
    | rw [hd 2 (by decide), sum_c2]
    | rw [hd 3 (by decide), sum_c3]
    | rw [hd 4 (by decide), sum_c4]
    apply val_of_cast
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [termAt, coeffNat, Nat.cast_mul, cast_val, ofBase_mul]
    rfl

private theorem tableOut_rowOk {row len off : Word}
    (ht : BaseTable m ptr (fun i => packed (w i)) n)
    (hs : rowOk cd (row.toNat + off.toNat) (8 * n)) (hn : n ≤ 4)
    (hspan : row.toNat + len.toNat < 2 ^ 256)
    (hle : off.toNat ≤ len.toNat) (hneed : 32 * n ≤ len.toNat - off.toNat) :
    tableOut cd m (row + off) ptr n =
      packed (baseDot cd (row.toNat + off.toNat) w (8 * n)) := by
  have ha : (row + off).toNat = row.toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hbs : ∀ j, j < 8 * n → baseScalar cd (row + off) j < 2 ^ 31 := by
    intro j hj
    rw [baseScalar, ha]
    exact Nat.lt_trans (hs j hj) (by decide)
  rw [tableOut_packed ht hbs hn (by omega), ha]

variable {R : Array UInt8 → Prop} {env : Env} {row len off point : Word}
  {Q : List Word → Machine → Prop}

/-- For a Merkle-checked row and a prepared table, the width-16 call yields the field sum. -/
theorem fun_foldLeaf_base16_packed (ht : BaseTable m ptr (fun i => packed (w i)) 2)
    (hs : rowOk env.calldata (row.toNat + off.toNat) 16)
    (hspan : row.toNat + len.toNat < 2 ^ 256)
    (h : off.toNat ≤ len.toNat → 64 ≤ len.toNat - off.toNat →
      Q [packed (baseDot env.calldata (row.toNat + off.toNat) w 16)] m) :
    SCall R env fun_foldLeaf_40637 [row, len, off, 16#256, point, ptr] m Q := by
  refine fun_foldLeaf_base16_spec fun hle hneed => ?_
  rw [tableOut_rowOk ht hs (by decide) hspan hle hneed]
  exact h hle hneed

/-- For a Merkle-checked row and a prepared table, the width-32 call yields the field sum. -/
theorem fun_foldLeaf_base32_packed (ht : BaseTable m ptr (fun i => packed (w i)) 4)
    (hs : rowOk env.calldata (row.toNat + off.toNat) 32)
    (hspan : row.toNat + len.toNat < 2 ^ 256)
    (h : off.toNat ≤ len.toNat → 128 ≤ len.toNat - off.toNat →
      Q [packed (baseDot env.calldata (row.toNat + off.toNat) w 32)] m) :
    SCall R env fun_foldLeaf_40637 [row, len, off, 32#256, point, ptr] m Q := by
  refine fun_foldLeaf_base32_spec fun hle hneed => ?_
  rw [tableOut_rowOk ht hs (by decide) hspan hle hneed]
  exact h hle hneed

end ZkEvm
