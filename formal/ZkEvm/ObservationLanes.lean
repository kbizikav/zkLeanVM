module

public import ZkEvm.Stream
import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Encoding transcript observations

An observed word holds at most eight field elements. In each lane the Yul byte
shuffle puts the least significant byte first. The tail write masks the old
destination so the bytes after the last element survive a full-width mstore.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

def bswapLanes (w : Word) : Word :=
  let r := w >>> 8
  let l := w <<< 8
  (r &&& 6874786401724074090536375359574284372422408885825600641753357966377215#256 |||
    (l &&& 1759945318841362967177312092051016799340136674771353764288859639392567040#256)) <<< 16 |||
    ((l &&& 115341536360906404779899502576747487978354537254490211650198994186870666100480#256 |||
      (r &&& 450552876409790643671482431940419874915447411150352389258589821042463539455#256))
      >>> 16 &&& 1766820105243087041267848467410591083712559083657179364930612997358944255#256)

theorem usr_bswapLanes_spec {R : Array UInt8 → Prop} {env : Env} {m : Machine}
    {w : Word} {Q : List Word → Machine → Prop} (h : Q [bswapLanes w] m) :
    SCall R env usr_bswapLanes [w] m Q := by
  refine SCall.intro ?_
  simp only [usr_bswapLanes, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem bswapLanes_bit (w : Word) {i : Nat} (hi : i < 256) :
    (bswapLanes w).getLsbD i =
      w.getLsbD (32 * (i / 32) + 8 * (3 - i % 32 / 8) + i % 8) := by
  simp only [bswapLanes, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem byteMask_high {i : Nat} (hi : ¬i < 8) : (255#256).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow ((by decide : 255 < 2 ^ 8).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hi))), Bool.and_false]

theorem bswapLanes_byte (w : Word) {j k : Nat} (hj : j < 8) (hk : k < 4) :
    bswapLanes w >>> (8 * (31 - (4 * j + k))) &&& 255#256 =
      w >>> (32 * (7 - j) + 8 * k) &&& 255#256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 8
  · rw [bswapLanes_bit _ (by omega)]
    congr 2
    omega
  · rw [byteMask_high h, Bool.and_false, Bool.and_false]

theorem byteOfWord_eq (w : Word) {i : Nat} (hi : i < 32) :
    ((bytesOfWord w).getD i 0).toNat = (w >>> (8 * (31 - i)) &&& 255#256).toNat := by
  rw [getD_bytesOfWord _ _ hi, UInt8.toNat_ofNat', BitVec.toNat_and,
    show (255#256 : Word).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight]

theorem packN_read {xs : List F} {j : Nat} (hj : j < xs.length) :
    packN xs / 2 ^ (32 * (xs.length - j - 1)) % 2 ^ 32 = (xs.getD j 0).val := by
  induction xs using List.reverseRecOn with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | append_singleton xs x ih =>
    have hx := lt32 x
    rw [List.length_append, List.length_singleton] at hj ⊢
    rw [packN_snoc]
    by_cases h : j < xs.length
    · rw [List.getD_append _ _ _ _ h,
        show 32 * (xs.length + 1 - j - 1) = 32 + 32 * (xs.length - j - 1) by omega,
        pow_add, ← Nat.div_div_eq_div_mul,
        show (packN xs * 2 ^ 32 + x.val) / 2 ^ 32 = packN xs by omega]
      exact ih h
    · have he : j = xs.length := by omega
      subst j
      rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self,
        show xs.length + 1 - xs.length - 1 = 0 by omega]
      change (packN xs * 2 ^ 32 + x.val) / 1 % 2 ^ 32 = x.val
      omega

def alignedLanes (xs : List F) : Word :=
  BitVec.ofNat 256 (packN xs) <<< (256 - 32 * xs.length)

theorem alignedLanes_toNat {xs : List F} (hl : xs.length ≤ 8) :
    (alignedLanes xs).toNat = packN xs * 2 ^ (256 - 32 * xs.length) := by
  have hlt := packN_lt xs
  have hpow : 2 ^ (32 * xs.length) ≤ (2 : ℕ) ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_lt_mul_of_pos_right hlt (show 0 < 2 ^ (256 - 32 * xs.length) by positivity)
  rw [← pow_add, Nat.add_sub_of_le (by omega)] at hm
  rw [alignedLanes, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt.trans_le hpow),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hm]

theorem alignedLanes_read {xs : List F} (hl : xs.length ≤ 8) {j : Nat} (hj : j < 8) :
    (alignedLanes xs).toNat / 2 ^ (32 * (7 - j)) % 2 ^ 32 = (xs.getD j 0).val := by
  rw [alignedLanes_toNat hl]
  by_cases hx : j < xs.length
  · rw [show 32 * (7 - j) = 256 - 32 * xs.length + 32 * (xs.length - j - 1) by omega,
      pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
    exact packN_read hx
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
      show 256 - 32 * xs.length = (32 * (j - xs.length) + 32) + 32 * (7 - j) by omega,
      pow_add, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity), pow_add, ← Nat.mul_assoc,
      Nat.mul_mod_left]
    rfl


theorem leBytes_len (x : F) : (leBytes x).length = 4 := rfl

theorem leBytes_read (x : F) {k : Nat} (hk : k < 4) :
    ((leBytes x).getD k 0).toNat = x.val / 2 ^ (8 * k) % 256 := by
  change (((List.range 4).map (fun j => UInt8.ofNat (x.val / 256 ^ j % 256))).getD k 0).toNat = _
  rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range,
    UInt8.toNat_ofNat', pow_mul, Nat.mod_mod]
  rfl

theorem leBytes_flatMap_len (xs : List F) : (xs.flatMap leBytes).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, leBytes_len, ih, List.length_cons]
    omega

theorem leBytes_flatMap_read {xs : List F} {i : Nat} (hi : i < 4 * xs.length) :
    (xs.flatMap leBytes).getD i 0 = (leBytes (xs.getD (i / 4) 0)).getD (i % 4) 0 := by
  induction xs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x xs ih =>
    rw [List.length_cons] at hi
    rw [List.flatMap_cons]
    by_cases h : i < 4
    · rw [List.getD_append _ _ _ _ (by rw [leBytes_len]; exact h), Nat.div_eq_of_lt h,
        Nat.mod_eq_of_lt h, List.getD_cons_zero]
    · rw [List.getD_append_right _ _ _ _ (by rw [leBytes_len]; omega), leBytes_len,
        ih (by omega), show i / 4 = (i - 4) / 4 + 1 by omega, List.getD_cons_succ,
        show (i - 4) % 4 = i % 4 by omega]

def observedWord (xs : List F) : Word := bswapLanes (alignedLanes xs)

theorem observedWord_byte {xs : List F} (hl : xs.length ≤ 8) {i : Nat} (hi : i < 32) :
    (bytesOfWord (observedWord xs)).getD i 0 =
      (leBytes (xs.getD (i / 4) 0)).getD (i % 4) 0 := by
  have hj : i / 4 < 8 := by omega
  have hk : i % 4 < 4 := by omega
  apply UInt8.toNat_inj.mp
  rw [byteOfWord_eq _ hi, leBytes_read _ hk, observedWord, ← Nat.div_add_mod i 4]
  rw [show (4 * (i / 4) + i % 4) / 4 = i / 4 by omega,
    show (4 * (i / 4) + i % 4) % 4 = i % 4 by omega, bswapLanes_byte _ hj hk,
    BitVec.toNat_and, show (255#256 : Word).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    pow_add, ← Nat.div_div_eq_div_mul, ← alignedLanes_read hl hj]
  generalize i % 4 = k at hk ⊢
  interval_cases k <;> omega

theorem observedWord_take {xs : List F} (hl : xs.length ≤ 8) :
    (bytesOfWord (observedWord xs)).take (4 * xs.length) = xs.flatMap leBytes := by
  apply List.ext_getElem
  · rw [List.length_take, bytesOfWord_length, leBytes_flatMap_len, Nat.min_eq_left (by omega)]
  · intro i h1 h2
    have hsize := leBytes_flatMap_len xs
    rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by rw [bytesOfWord_length]; omega),
      ← List.getD_eq_getElem _ 0 h2, observedWord_byte hl (by omega),
      leBytes_flatMap_read (by rw [leBytes_flatMap_len] at h2; exact h2)]

theorem observedWord_zero {xs : List F} (hl : xs.length ≤ 8) {i : Nat} (hi : i < 32)
    (ht : 4 * xs.length ≤ i) :
    (bytesOfWord (observedWord xs)).getD i 0 = 0 := by
  rw [observedWord_byte hl hi, List.getD_eq_getElem?_getD (l := xs),
    List.getElem?_eq_none (by omega), Option.getD_none]
  have hk : i % 4 < 4 := by omega
  generalize i % 4 = k at hk ⊢
  interval_cases k <;> rfl

theorem observedWord_full {xs : List F} (hl : xs.length = 8) :
    bytesOfWord (bswapLanes (BitVec.ofNat 256 (packN xs))) = xs.flatMap leBytes := by
  have h := observedWord_take hl.le
  rw [show 4 * xs.length = 32 by omega, List.take_of_length_le (bytesOfWord_length _).le,
    observedWord, alignedLanes, hl] at h
  change bytesOfWord (bswapLanes (BitVec.ofNat 256 (packN xs) <<< 0)) = _ at h
  rwa [BitVec.shiftLeft_zero] at h

/-- The last store merges old bytes beyond the partial word. -/
def mergeLanes (old : Word) (xs : List F) : Word :=
  old &&& (BitVec.allOnes 256 >>> (32 * xs.length)) ||| observedWord xs

theorem tailMask_byte {n i : Nat} (hi : i < 32) :
    (BitVec.allOnes 256 >>> (32 * n)) >>> (8 * (31 - i)) &&& 255#256 =
      if i < 4 * n then 0#256 else 255#256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes]
  split
  · rw [decide_eq_false (by omega), Bool.false_and]
    simp
  · by_cases hk : k < 8
    · rw [decide_eq_true (by omega), Bool.true_and]
    · rw [byteMask_high hk, Bool.and_false]

theorem mergeLanes_byte {xs : List F} (old : Word) (hl : xs.length ≤ 8) {i : Nat} (hi : i < 32) :
    (bytesOfWord (mergeLanes old xs)).getD i 0 =
      if i < 4 * xs.length then (bytesOfWord (observedWord xs)).getD i 0
      else (bytesOfWord old).getD i 0 := by
  apply UInt8.toNat_inj.mp
  rw [byteOfWord_eq _ hi, mergeLanes, BitVec.ushiftRight_or_distrib, BitVec.and_or_distrib_right,
    BitVec.ushiftRight_and_distrib, BitVec.and_assoc, tailMask_byte hi]
  split
  · rw [BitVec.and_zero, BitVec.zero_or, byteOfWord_eq _ hi]
  · rename_i hn
    have he := congrArg UInt8.toNat (observedWord_zero hl hi (Nat.not_lt.mp hn))
    rw [byteOfWord_eq _ hi] at he
    rw [word_eq_ofNat he, byteOfWord_eq _ hi]
    rw [show BitVec.ofNat 256 (0 : UInt8).toNat = 0#256 from rfl, BitVec.or_zero]


/-! ## Checking and collecting the array words -/

def fieldWord (x : F) : Word := BitVec.ofNat 256 x.val

def pushLane (acc w : Word) : Word := (acc <<< 32) ||| w

def flagLane (bad w : Word) : Word := bad ||| Evm.bool (decide (2130706432#256 < w))

theorem flagLane_ok {bad w : Word} (h : flagLane bad w = 0) :
    bad = 0 ∧ w = fieldWord (natToF w.toNat) := by
  obtain ⟨h0, h1⟩ := BitVec.or_eq_zero_iff.mp h
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at h1
  have hlt : w.toNat < P := Nat.lt_succ_of_le h1
  exact ⟨h0, word_eq_ofNat (Nat.mod_eq_of_lt hlt).symm⟩

theorem pushLane_packN {xs : List F} {acc : Word} (ha : acc.toNat = packN xs) (hl : xs.length < 8)
    (x : F) : (pushLane acc (fieldWord x)).toNat = packN (xs ++ [x]) := by
  have hlt : packN xs < 2 ^ 224 := (packN_lt xs).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hx := lt32 x
  rw [pushLane, fieldWord, BitVec.toNat_or, toNat_ofNat_small hx.le, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, ha, Nat.mod_eq_of_lt (by omega), Nat.mul_comm, or_disj 32 _ _ hx, packN_snoc,
    Nat.mul_comm]

/-- Range checking is deferred. A zero final flag certifies every accumulated
lane and the incoming flag even when the untrusted words exceed 32 bits. -/
structure Collected (m : Machine) (src : Word) (start : Word) (n : Nat) (acc bad : Word) : Prop where
  valid : bad = 0 → start = 0 ∧ ∃ xs : List F, xs.length = n ∧ acc.toNat = packN xs ∧
    ∀ j, j < n → m.load (src + BitVec.ofNat 256 (32 * j)) = fieldWord (xs.getD j 0)

theorem Collected.empty (m : Machine) (src start : Word) : Collected m src start 0 0#256 start :=
  ⟨fun h => ⟨h, [], rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

theorem Collected.push {m : Machine} {src start acc bad : Word} {n : Nat}
    (h : Collected m src start n acc bad) (hn : n < 8) {w : Word}
    (hw : m.load (src + BitVec.ofNat 256 (32 * n)) = w) :
    Collected m src start (n + 1) (pushLane acc w) (flagLane bad w) := by
  refine ⟨fun hv => ?_⟩
  obtain ⟨hb, he⟩ := flagLane_ok hv
  obtain ⟨hs, xs, hx, ha, hr⟩ := h.valid hb
  refine ⟨hs, xs ++ [natToF w.toNat], by simp [hx], ?_, fun j hj => ?_⟩
  · exact (congrArg (fun v => (pushLane acc v).toNat) he).trans
      (pushLane_packN ha (by omega) _)
  · by_cases hj' : j < n
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact hr j hj'
    · have hje : j = n := by omega
      subst j
      rw [List.getD_append_right _ _ _ _ (by omega), hx, Nat.sub_self, hw]
      exact he

/-- The main array loop unrolls eight consecutive `pushLane` operations. -/
def loadEight (m : Machine) (src : Word) : Word :=
  pushLane (pushLane (pushLane (pushLane (pushLane (pushLane (pushLane
    (m.load src) (m.load (src + 32#256))) (m.load (src + 64#256))) (m.load (src + 96#256)))
    (m.load (src + 128#256))) (m.load (src + 160#256))) (m.load (src + 192#256)))
    (m.load (src + 224#256))

def flagEight (m : Machine) (src bad : Word) : Word :=
  flagLane (flagLane (flagLane (flagLane (flagLane (flagLane (flagLane (flagLane
    bad (m.load src)) (m.load (src + 32#256))) (m.load (src + 64#256))) (m.load (src + 96#256)))
    (m.load (src + 128#256))) (m.load (src + 160#256))) (m.load (src + 192#256)))
    (m.load (src + 224#256))

theorem collectEight (m : Machine) (src bad : Word) :
    Collected m src bad 8 (loadEight m src) (flagEight m src bad) := by
  have h := (Collected.empty m src bad).push (by decide) (w := m.load src)
    (by rw [show BitVec.ofNat 256 (32 * 0) = 0#256 from rfl, BitVec.add_zero])
  rw [pushLane, BitVec.zero_shiftLeft, BitVec.zero_or] at h
  exact ((((((h.push (by decide) rfl).push (by decide) rfl).push (by decide) rfl).push
    (by decide) rfl).push (by decide) rfl).push (by decide) rfl).push (by decide) rfl

end ZkEvm
