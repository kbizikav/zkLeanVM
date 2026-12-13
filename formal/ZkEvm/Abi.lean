module

public import ZkEvm.Fractions

@[expose] public section

/-!
# Decoding the calldata

What solc's decoders of the call's arguments leave in the memory: a `uint256[]` of the calldata
as a new array of its words (`cdArr`), a fixed-size one as its words in a row, a `Round` as its
eight words, and five arrays as five new arrays and their places. Each gives where the new
memory is (from the old free pointer on) and that the memory below it is kept.

The bounds the decoders check against the calldata's size are not all carried to the
conclusions: only that what was read ends within the size given.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The calldata's word at a place. -/
def cdw (env : Env) (p : ℕ) : Word := wordOfBytes (readBytes env.calldata p 32)

/-- The calldata's `uint256[]` at a place: its length, then its words. -/
def cdArr (env : Env) (p : ℕ) : List Word :=
  (List.range (cdw env p).toNat).map fun j => cdw env (p + 32 + 32 * j)

theorem cdArr_length (env : Env) (p : ℕ) : (cdArr env p).length = (cdw env p).toNat := by
  rw [cdArr, List.length_map, List.length_range]

/-- The bytes an array of `n` words takes, its length counted. -/
theorem array_allocation_size_array_struct_Round_dyn_spec {n : Word}
    {Q : List Word → Machine → Prop} (h : n.toNat ≤ 18446744073709551615 → Q [n <<< 5 + 32#256] m) :
    SCall R env array_allocation_size_array_struct_Round_dyn [n] m Q := by
  refine SCall.intro ?_
  simp only [array_allocation_size_array_struct_Round_dyn, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  rename_i w hx hw
  subst hw
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at hx
  exact h (by omega)

set_option maxHeartbeats 2000000 in
/-- `n` words of the calldata from `src`, as a new array. -/
theorem abi_decode_available_length_array_uint256_dyn_spec (henv : env.self.funs = funs)
    {src n e : Word} {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (hs : src.toNat < 2 ^ 128)
    (h : ∀ m', src.toNat + 32 * n.toNat ≤ e.toNat →
      Arr m' (m.load 64#256) ((List.range n.toNat).map fun j => cdw env (src.toNat + 32 * j)) →
      free m' = free m + 32 + 32 * n.toNat → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env abi_decode_available_length_array_uint256_dyn [src, n, e] m Q := by
  refine SCall.intro ?_
  simp only [abi_decode_available_length_array_uint256_dyn, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  refine array_allocation_size_array_struct_Round_dyn_spec fun hn => ?_
  rw [one_one]
  intro w4 hw4
  subst hw4
  yul_run using henv
  yul_vars
  rename_i _ w5 hw5
  subst hw5
  refine finalize_allocation_spec fun ha1 ha2 => ?_
  have hfm : free m = (m.load 64#256).toNat := rfl
  have n64 : (64#256 : Word).toNat = 64 := rfl
  have e5 : (n <<< 5).toNat = 32 * n.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hsz : (n <<< 5 + 32#256).toNat = 32 * n.toNat + 32 := by
    rw [toNat_addLit (by omega), e5]
  have hr : (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = 32 * n.toNat + 32 := by
    rw [round31 (by omega), hsz]
    omega
  have hnf : (m.load 64#256 + (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat =
      free m + 32 * n.toNat + 32 := by
    have e := BitVec.toNat_add (m.load 64#256) (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)
    rw [hr] at e
    omega
  generalize hnfe : m.load 64#256 + (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) = nf at *
  have t7 : (src + n <<< 5).toNat = src.toNat + 32 * n.toNat := by
    rw [BitVec.toNat_add, e5]
    omega
  yul_run using henv
  yul_vars
  rename_i w3 w6a w6 w7 w8 h3 h6a _ h6 h7 hchk h8
  subst w3 w6a w6 w7 w8
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, t7] at hchk
  have h0len : ((m.store 64#256 nf).store (m.load 64#256) n).load (m.load 64#256) = n :=
    Machine.load_store _ _ _
  have h0free : ((m.store 64#256 nf).store (m.load 64#256) n).load 64#256 = nf := by
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  have h0kept : ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) →
      ((m.store 64#256 nf).store (m.load 64#256) n).byte b = m.byte b := fun b b1 b2 => by
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
  generalize (m.store 64#256 nf).store (m.load 64#256) n = m0 at *
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (k : ℕ) (d s : Word),
    l = [src, n, e, m.load 64#256, n <<< 5 + 32#256, m.load 64#256, d, src + n <<< 5, s] ∧
    d = m.load 64#256 + BitVec.ofNat 256 (32 * k + 32) ∧ s = src + BitVec.ofNat 256 (32 * k) ∧
    k ≤ n.toNat ∧
    (∀ b, ¬(free m + 32 ≤ b ∧ b < free m + 32 + 32 * n.toNat) → m'.byte b = m0.byte b) ∧
    ∀ j, j < k → m'.load (m.load 64#256 + BitVec.ofNat 256 (32 * j + 32)) =
      cdw env (src.toNat + 32 * j)) ?_ ?_
  · exact ⟨0, _, _, rfl, rfl, (BitVec.add_zero src).symm, Nat.zero_le _, fun _ _ => rfl,
      fun j hj => absurd hj (by omega)⟩
  rintro l m1 ⟨k, d, s, rfl, hd, hs', hk, hfr, hel⟩
  subst hd hs'
  have ts : (src + BitVec.ofNat 256 (32 * k)).toNat = src.toNat + 32 * k :=
    toNat_addLit (by omega)
  have td : (m.load 64#256 + BitVec.ofNat 256 (32 * k + 32)).toNat = free m + 32 * k + 32 :=
    toNat_addLit (by omega)
  yul_run using henv
  all_goals yul_vars
  · rename_i hex
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ts, t7] at hex
    have hkn : k = n.toNat := by omega
    subst hkn
    have hfree1 : free m1 = nf.toNat :=
      congrArg BitVec.toNat ((load_kept fun b b1 b2 => hfr b (by omega)).trans h0free)
    refine h m1 (by omega) ⟨?_, ?_, fun j hj => ?_⟩ (by omega) (by omega) fun b b1 b2 => ?_
    · rw [load_kept fun b b1 b2 => hfr b (by omega), h0len, List.length_map, List.length_range]
    · rw [List.length_map, List.length_range]
      omega
    · rw [List.length_map, List.length_range] at hj
      rw [elemAddr, hel j hj, List.getD_eq_getElem _ _ (by
        rw [List.length_map, List.length_range]; exact hj), List.getElem_map, List.getElem_range]
    · rw [hfr b (by omega)]
      exact h0kept b b1 b2
  rename_i w6 w8 hlt _ h6 h8
  subst h6 h8
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ts, t7] at hlt
  refine fun _ => ⟨k + 1, _, _, rfl, ?_, ?_, by omega, fun b b1 => ?_, fun j hj => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * k + 32 + 32 = 32 * (k + 1) + 32 by omega]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * k + 32 = 32 * (k + 1) by omega]
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact hfr b b1
  · by_cases hjk : j = k
    · subst hjk
      rw [Machine.load_store, ts]
      rfl
    · have tj : (m.load 64#256 + BitVec.ofNat 256 (32 * j + 32)).toNat = free m + 32 * j + 32 :=
        toNat_addLit (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact hel j (by omega)

/-- A `uint256[]` of the calldata at `off` (its length, then its words), as a new array. -/
theorem abi_decode_array_uint256_dyn_spec (henv : env.self.funs = funs)
    {off e : Word} {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (ho : off.toNat < 2 ^ 127)
    (h : ∀ m', off.toNat + 32 + 32 * (cdw env off.toNat).toNat ≤ e.toNat →
      Arr m' (m.load 64#256) (cdArr env off.toNat) →
      free m' = free m + 32 + 32 * (cdw env off.toNat).toNat → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env abi_decode_array_uint256_dyn [off, e] m Q := by
  refine SCall.intro ?_
  simp only [abi_decode_array_uint256_dyn, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  have t32 : (off + 32#256).toNat = off.toNat + 32 := toNat_addLit (by omega)
  yul_run using henv
  yul_vars
  refine abi_decode_available_length_array_uint256_dyn_spec henv hf (by omega) ?_
  rw [t32]
  intro m' h1 h2 h3 h4 h5
  rw [one_one]
  intro w hw
  subst hw
  yul_run using henv
  yul_vars
  exact h m' h1 h2 h3 h4 h5

set_option maxHeartbeats 2000000 in
/-- 2 words of the calldata from `off`, as a new `uint256[2]`. -/
theorem abi_decode_t_array_t_uint256_spec (henv : env.self.funs = funs)
    {off e : Word} {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (ho : off.toNat < 2 ^ 128)
    (h : ∀ m', off.toNat + 64 ≤ e.toNat →
      (∀ j, j < 2 → m'.load (m.load 64#256 + BitVec.ofNat 256 (32 * j)) =
        cdw env (off.toNat + 32 * j)) →
      free m' = free m + 64 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env abi_decode_t_array_t_uint256 [off, e] m Q := by
  refine SCall.intro ?_
  simp only [abi_decode_t_array_t_uint256, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine finalize_allocation_spec fun ha1 ha2 => ?_
  have hfm : free m = (m.load 64#256).toNat := rfl
  have n64 : (64#256 : Word).toNat = 64 := rfl
  rw [show ((2#256 : Word) <<< 5 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) = 64#256 from by decide] at ha1 ha2 ⊢
  have hnf : (m.load 64#256 + 64#256).toNat = free m + 64 := toNat_addLit (by omega)
  generalize hnfe : m.load 64#256 + 64#256 = nf at *
  have t7 : (off + 64#256).toNat = off.toNat + 64 := toNat_addLit (by omega)
  yul_run using henv
  yul_vars
  rename_i w3 w6 w7 w8 h3 h6 h7 hchk h8
  subst w3 w6 w7 w8
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, t7] at hchk
  have h0free : (m.store 64#256 nf).load 64#256 = nf := Machine.load_store _ _ _
  have h0kept : ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) →
      (m.store 64#256 nf).byte b = m.byte b := fun b b1 b2 => by
    rw [Machine.byte_store_ne _ _ (by omega)]
  generalize m.store 64#256 nf = m0 at *
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (k : ℕ) (d s : Word),
    l = [off, e, 0, m.load 64#256, (2#256 : Word) <<< 5, m.load 64#256, d, off + 64#256, s] ∧
    d = m.load 64#256 + BitVec.ofNat 256 (32 * k) ∧ s = off + BitVec.ofNat 256 (32 * k) ∧
    k ≤ 2 ∧
    (∀ b, ¬(free m ≤ b ∧ b < free m + 64) → m'.byte b = m0.byte b) ∧
    ∀ j, j < k → m'.load (m.load 64#256 + BitVec.ofNat 256 (32 * j)) =
      cdw env (off.toNat + 32 * j)) ?_ ?_
  · exact ⟨0, _, _, rfl, (BitVec.add_zero _).symm, (BitVec.add_zero off).symm, Nat.zero_le _,
      fun _ _ => rfl, fun j hj => absurd hj (by omega)⟩
  rintro l m1 ⟨k, d, s, rfl, hd, hs', hk, hfr, hel⟩
  subst hd hs'
  have ts : (off + BitVec.ofNat 256 (32 * k)).toNat = off.toNat + 32 * k :=
    toNat_addLit (by omega)
  have td : (m.load 64#256 + BitVec.ofNat 256 (32 * k)).toNat = free m + 32 * k :=
    toNat_addLit (by omega)
  yul_run using henv
  all_goals yul_vars
  · rename_i w hex hw
    subst hw
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ts, t7] at hex
    have hkn : k = 2 := by omega
    subst hkn
    have hfree1 : free m1 = nf.toNat :=
      congrArg BitVec.toNat ((load_kept fun b b1 b2 => hfr b (by omega)).trans h0free)
    refine h m1 (by omega) hel (by omega) (by omega) fun b b1 b2 => ?_
    rw [hfr b (by omega)]
    exact h0kept b b1 b2
  rename_i w6 w8 hlt _ h6 h8
  subst h6 h8
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ts, t7] at hlt
  refine fun _ => ⟨k + 1, _, _, rfl, ?_, ?_, by omega, fun b b1 => ?_, fun j hj => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * k + 32 = 32 * (k + 1) by omega]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * k + 32 = 32 * (k + 1) by omega]
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact hfr b b1
  · by_cases hjk : j = k
    · subst hjk
      rw [Machine.load_store, ts]
      rfl
    · have tj : (m.load 64#256 + BitVec.ofNat 256 (32 * j)).toNat = free m + 32 * j :=
        toNat_addLit (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact hel j (by omega)

set_option maxHeartbeats 2000000 in
/-- 8 words of the calldata from `off`, as a new `uint256[8]`. -/
theorem abi_decode_array_uint256_spec (henv : env.self.funs = funs)
    {off e : Word} {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (ho : off.toNat < 2 ^ 128)
    (h : ∀ m', off.toNat + 256 ≤ e.toNat →
      (∀ j, j < 8 → m'.load (m.load 64#256 + BitVec.ofNat 256 (32 * j)) =
        cdw env (off.toNat + 32 * j)) →
      free m' = free m + 256 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env abi_decode_array_uint256 [off, e] m Q := by
  refine SCall.intro ?_
  simp only [abi_decode_array_uint256, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine finalize_allocation_spec fun ha1 ha2 => ?_
  have hfm : free m = (m.load 64#256).toNat := rfl
  have n64 : (64#256 : Word).toNat = 64 := rfl
  rw [show ((8#256 : Word) <<< 5 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) = 256#256 from by decide] at ha1 ha2 ⊢
  have hnf : (m.load 64#256 + 256#256).toNat = free m + 256 := toNat_addLit (by omega)
  generalize hnfe : m.load 64#256 + 256#256 = nf at *
  have t7 : (off + 256#256).toNat = off.toNat + 256 := toNat_addLit (by omega)
  yul_run using henv
  yul_vars
  rename_i w3 w6 w7 w8 h3 h6 h7 hchk h8
  subst w3 w6 w7 w8
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, t7] at hchk
  have h0free : (m.store 64#256 nf).load 64#256 = nf := Machine.load_store _ _ _
  have h0kept : ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) →
      (m.store 64#256 nf).byte b = m.byte b := fun b b1 b2 => by
    rw [Machine.byte_store_ne _ _ (by omega)]
  generalize m.store 64#256 nf = m0 at *
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (k : ℕ) (d s : Word),
    l = [off, e, 0, m.load 64#256, (8#256 : Word) <<< 5, m.load 64#256, d, off + 256#256, s] ∧
    d = m.load 64#256 + BitVec.ofNat 256 (32 * k) ∧ s = off + BitVec.ofNat 256 (32 * k) ∧
    k ≤ 8 ∧
    (∀ b, ¬(free m ≤ b ∧ b < free m + 256) → m'.byte b = m0.byte b) ∧
    ∀ j, j < k → m'.load (m.load 64#256 + BitVec.ofNat 256 (32 * j)) =
      cdw env (off.toNat + 32 * j)) ?_ ?_
  · exact ⟨0, _, _, rfl, (BitVec.add_zero _).symm, (BitVec.add_zero off).symm, Nat.zero_le _,
      fun _ _ => rfl, fun j hj => absurd hj (by omega)⟩
  rintro l m1 ⟨k, d, s, rfl, hd, hs', hk, hfr, hel⟩
  subst hd hs'
  have ts : (off + BitVec.ofNat 256 (32 * k)).toNat = off.toNat + 32 * k :=
    toNat_addLit (by omega)
  have td : (m.load 64#256 + BitVec.ofNat 256 (32 * k)).toNat = free m + 32 * k :=
    toNat_addLit (by omega)
  yul_run using henv
  all_goals yul_vars
  · rename_i w hex hw
    subst hw
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ts, t7] at hex
    have hkn : k = 8 := by omega
    subst hkn
    have hfree1 : free m1 = nf.toNat :=
      congrArg BitVec.toNat ((load_kept fun b b1 b2 => hfr b (by omega)).trans h0free)
    refine h m1 (by omega) hel (by omega) (by omega) fun b b1 b2 => ?_
    rw [hfr b (by omega)]
    exact h0kept b b1 b2
  rename_i w6 w8 hlt _ h6 h8
  subst h6 h8
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ts, t7] at hlt
  refine fun _ => ⟨k + 1, _, _, rfl, ?_, ?_, by omega, fun b b1 => ?_, fun j hj => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * k + 32 = 32 * (k + 1) by omega]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * k + 32 = 32 * (k + 1) by omega]
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact hfr b b1
  · by_cases hjk : j = k
    · subst hjk
      rw [Machine.load_store, ts]
      rfl
    · have tj : (m.load 64#256 + BitVec.ofNat 256 (32 * j)).toNat = free m + 32 * j :=
        toNat_addLit (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact hel j (by omega)

set_option maxHeartbeats 2000000 in
/-- 5 words of the calldata from `off`, as a new `uint256[5]`. -/
theorem abi_decode_available_length_array_uint256_spec (henv : env.self.funs = funs)
    {off e : Word} {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (ho : off.toNat < 2 ^ 128)
    (h : ∀ m', off.toNat + 160 ≤ e.toNat →
      (∀ j, j < 5 → m'.load (m.load 64#256 + BitVec.ofNat 256 (32 * j)) =
        cdw env (off.toNat + 32 * j)) →
      free m' = free m + 160 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env abi_decode_available_length_array_uint256 [off, e] m Q := by
  refine SCall.intro ?_
  simp only [abi_decode_available_length_array_uint256, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine allocate_memory_spec fun ha1 ha2 => ?_
  have hfm : free m = (m.load 64#256).toNat := rfl
  have n64 : (64#256 : Word).toNat = 64 := rfl
  rw [show ((5#256 : Word) <<< 5 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) = 160#256 from by decide] at ha1 ha2 ⊢
  have hnf : (m.load 64#256 + 160#256).toNat = free m + 160 := toNat_addLit (by omega)
  generalize hnfe : m.load 64#256 + 160#256 = nf at *
  have t7 : (off + 160#256).toNat = off.toNat + 160 := toNat_addLit (by omega)
  rw [one_one]
  intro w2 hw2
  subst hw2
  yul_run using henv
  yul_vars
  rename_i w4 w5 w6 h4 h5 hchk h6
  subst w4 w5 w6
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, t7] at hchk
  have h0free : (m.store 64#256 nf).load 64#256 = nf := Machine.load_store _ _ _
  have h0kept : ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) →
      (m.store 64#256 nf).byte b = m.byte b := fun b b1 b2 => by
    rw [Machine.byte_store_ne _ _ (by omega)]
  generalize m.store 64#256 nf = m0 at *
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (k : ℕ) (d s : Word),
    l = [off, e, m.load 64#256, (5#256 : Word) <<< 5, d, off + 160#256, s] ∧
    d = m.load 64#256 + BitVec.ofNat 256 (32 * k) ∧ s = off + BitVec.ofNat 256 (32 * k) ∧
    k ≤ 5 ∧
    (∀ b, ¬(free m ≤ b ∧ b < free m + 160) → m'.byte b = m0.byte b) ∧
    ∀ j, j < k → m'.load (m.load 64#256 + BitVec.ofNat 256 (32 * j)) =
      cdw env (off.toNat + 32 * j)) ?_ ?_
  · exact ⟨0, _, _, rfl, (BitVec.add_zero _).symm, (BitVec.add_zero off).symm, Nat.zero_le _,
      fun _ _ => rfl, fun j hj => absurd hj (by omega)⟩
  rintro l m1 ⟨k, d, s, rfl, hd, hs', hk, hfr, hel⟩
  subst hd hs'
  have ts : (off + BitVec.ofNat 256 (32 * k)).toNat = off.toNat + 32 * k :=
    toNat_addLit (by omega)
  have td : (m.load 64#256 + BitVec.ofNat 256 (32 * k)).toNat = free m + 32 * k :=
    toNat_addLit (by omega)
  yul_run using henv
  all_goals yul_vars
  · rename_i hex
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ts, t7] at hex
    have hkn : k = 5 := by omega
    subst hkn
    have hfree1 : free m1 = nf.toNat :=
      congrArg BitVec.toNat ((load_kept fun b b1 b2 => hfr b (by omega)).trans h0free)
    refine h m1 (by omega) hel (by omega) (by omega) fun b b1 b2 => ?_
    rw [hfr b (by omega)]
    exact h0kept b b1 b2
  rename_i w6 w8 hlt _ h6 h8
  subst h6 h8
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ts, t7] at hlt
  refine fun _ => ⟨k + 1, _, _, rfl, ?_, ?_, by omega, fun b b1 => ?_, fun j hj => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * k + 32 = 32 * (k + 1) by omega]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * k + 32 = 32 * (k + 1) by omega]
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact hfr b b1
  · by_cases hjk : j = k
    · subst hjk
      rw [Machine.load_store, ts]
      rfl
    · have tj : (m.load 64#256 + BitVec.ofNat 256 (32 * j)).toNat = free m + 32 * j :=
        toNat_addLit (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact hel j (by omega)

set_option maxHeartbeats 2000000 in
/-- `n` words of the calldata from `src`, as a new array (the allocation by `allocate_memory`). -/
theorem abi_decode_available_length_array_uint256_dyn_b_spec (henv : env.self.funs = funs)
    {src n e : Word} {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (hs : src.toNat < 2 ^ 128)
    (h : ∀ m', src.toNat + 32 * n.toNat ≤ e.toNat →
      Arr m' (m.load 64#256) ((List.range n.toNat).map fun j => cdw env (src.toNat + 32 * j)) →
      free m' = free m + 32 + 32 * n.toNat → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env abi_decode_available_length_array_uint256_dyn_b [src, n, e] m Q := by
  refine SCall.intro ?_
  simp only [abi_decode_available_length_array_uint256_dyn_b, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  refine array_allocation_size_array_struct_Round_dyn_spec fun hn => ?_
  refine allocate_memory_spec fun ha1 ha2 => ?_
  have hfm : free m = (m.load 64#256).toNat := rfl
  have n64 : (64#256 : Word).toNat = 64 := rfl
  have e5 : (n <<< 5).toNat = 32 * n.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hsz : (n <<< 5 + 32#256).toNat = 32 * n.toNat + 32 := by
    rw [toNat_addLit (by omega), e5]
  have hr : (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = 32 * n.toNat + 32 := by
    rw [round31 (by omega), hsz]
    omega
  have hnf : (m.load 64#256 + (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat =
      free m + 32 * n.toNat + 32 := by
    have e := BitVec.toNat_add (m.load 64#256) (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)
    rw [hr] at e
    omega
  generalize hnfe : m.load 64#256 + (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) = nf at *
  have t7 : (src + n <<< 5).toNat = src.toNat + 32 * n.toNat := by
    rw [BitVec.toNat_add, e5]
    omega
  rw [one_one]
  intro w3 hw3
  subst hw3
  yul_run using henv
  yul_vars
  rename_i w4a w4 w5 w6 h4a _ h4 h5 hchk h6
  subst w4a w4 w5 w6
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, t7] at hchk
  have h0len : ((m.store 64#256 nf).store (m.load 64#256) n).load (m.load 64#256) = n :=
    Machine.load_store _ _ _
  have h0free : ((m.store 64#256 nf).store (m.load 64#256) n).load 64#256 = nf := by
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  have h0kept : ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) →
      ((m.store 64#256 nf).store (m.load 64#256) n).byte b = m.byte b := fun b b1 b2 => by
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
  generalize (m.store 64#256 nf).store (m.load 64#256) n = m0 at *
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (k : ℕ) (d s : Word),
    l = [src, n, e, m.load 64#256, d, src + n <<< 5, s] ∧
    d = m.load 64#256 + BitVec.ofNat 256 (32 * k + 32) ∧ s = src + BitVec.ofNat 256 (32 * k) ∧
    k ≤ n.toNat ∧
    (∀ b, ¬(free m + 32 ≤ b ∧ b < free m + 32 + 32 * n.toNat) → m'.byte b = m0.byte b) ∧
    ∀ j, j < k → m'.load (m.load 64#256 + BitVec.ofNat 256 (32 * j + 32)) =
      cdw env (src.toNat + 32 * j)) ?_ ?_
  · exact ⟨0, _, _, rfl, rfl, (BitVec.add_zero src).symm, Nat.zero_le _, fun _ _ => rfl,
      fun j hj => absurd hj (by omega)⟩
  rintro l m1 ⟨k, d, s, rfl, hd, hs', hk, hfr, hel⟩
  subst hd hs'
  have ts : (src + BitVec.ofNat 256 (32 * k)).toNat = src.toNat + 32 * k :=
    toNat_addLit (by omega)
  have td : (m.load 64#256 + BitVec.ofNat 256 (32 * k + 32)).toNat = free m + 32 * k + 32 :=
    toNat_addLit (by omega)
  yul_run using henv
  all_goals yul_vars
  · rename_i hex
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ts, t7] at hex
    have hkn : k = n.toNat := by omega
    subst hkn
    have hfree1 : free m1 = nf.toNat :=
      congrArg BitVec.toNat ((load_kept fun b b1 b2 => hfr b (by omega)).trans h0free)
    refine h m1 (by omega) ⟨?_, ?_, fun j hj => ?_⟩ (by omega) (by omega) fun b b1 b2 => ?_
    · rw [load_kept fun b b1 b2 => hfr b (by omega), h0len, List.length_map, List.length_range]
    · rw [List.length_map, List.length_range]
      omega
    · rw [List.length_map, List.length_range] at hj
      rw [elemAddr, hel j hj, List.getD_eq_getElem _ _ (by
        rw [List.length_map, List.length_range]; exact hj), List.getElem_map, List.getElem_range]
    · rw [hfr b (by omega)]
      exact h0kept b b1 b2
  rename_i w6 w8 hlt _ h6 h8
  subst h6 h8
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ts, t7] at hlt
  refine fun _ => ⟨k + 1, _, _, rfl, ?_, ?_, by omega, fun b b1 => ?_, fun j hj => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * k + 32 + 32 = 32 * (k + 1) + 32 by omega]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * k + 32 = 32 * (k + 1) by omega]
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact hfr b b1
  · by_cases hjk : j = k
    · subst hjk
      rw [Machine.load_store, ts]
      rfl
    · have tj : (m.load 64#256 + BitVec.ofNat 256 (32 * j + 32)).toNat = free m + 32 * j + 32 :=
        toNat_addLit (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact hel j (by omega)

/-- A `uint256[]` of the calldata at `off` (its length, then its words), as a new array
(the allocation by `allocate_memory`). -/
theorem abi_decode_array_uint256_dyn_b_spec (henv : env.self.funs = funs)
    {off e : Word} {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (ho : off.toNat < 2 ^ 127)
    (h : ∀ m', off.toNat + 32 + 32 * (cdw env off.toNat).toNat ≤ e.toNat →
      Arr m' (m.load 64#256) (cdArr env off.toNat) →
      free m' = free m + 32 + 32 * (cdw env off.toNat).toNat → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env abi_decode_array_uint256_dyn_b [off, e] m Q := by
  refine SCall.intro ?_
  simp only [abi_decode_array_uint256_dyn_b, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  have t32 : (off + 32#256).toNat = off.toNat + 32 := toNat_addLit (by omega)
  yul_run using henv
  yul_vars
  refine abi_decode_available_length_array_uint256_dyn_b_spec henv hf (by omega) ?_
  rw [t32]
  intro m' h1 h2 h3 h4 h5
  rw [one_one]
  intro w hw
  subst hw
  yul_run using henv
  yul_vars
  exact h m' h1 h2 h3 h4 h5

set_option maxHeartbeats 4000000 in
/-- Five `uint256[]` of the calldata, their places listed at `off`, as new arrays. -/
theorem abi_decode_array_array_uint256_dyn_spec (henv : env.self.funs = funs)
    {off e : Word} {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (ho : off.toNat < 2 ^ 126)
    (h : ∀ m' (ps : List Word), ps.length = 5 →
      (∀ j, j < 5 → m'.load (m.load 64#256 + BitVec.ofNat 256 (32 * j)) = ps.getD j 0 ∧
        Arr m' (ps.getD j 0) (cdArr env (off.toNat + (cdw env (off.toNat + 32 * j)).toNat)) ∧
        free m + 160 ≤ (ps.getD j 0).toNat ∧
        (ps.getD j 0).toNat + 32 +
          32 * (cdArr env (off.toNat + (cdw env (off.toNat + 32 * j)).toNat)).length ≤ free m') →
      free m + 160 ≤ free m' → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env abi_decode_array_array_uint256_dyn [off, e] m Q := by
  refine SCall.intro ?_
  simp only [abi_decode_array_array_uint256_dyn, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine allocate_memory_spec fun ha1 ha2 => ?_
  have hfm : free m = (m.load 64#256).toNat := rfl
  have n64 : (64#256 : Word).toNat = 64 := rfl
  rw [show ((160#256 : Word) + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) = 160#256 from by decide] at ha1 ha2 ⊢
  have hnf : (m.load 64#256 + 160#256).toNat = free m + 160 := toNat_addLit (by omega)
  generalize hnfe : m.load 64#256 + 160#256 = nf at *
  have t7 : (off + 160#256).toNat = off.toNat + 160 := toNat_addLit (by omega)
  rw [one_one]
  intro w5 hw5
  subst hw5
  yul_run using henv
  yul_vars
  rename_i w6 w7 w8 h6 h7 hchk h8
  subst w6 w7 w8
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, t7] at hchk
  have h0free : free (m.store 64#256 nf) = nf.toNat :=
    congrArg BitVec.toNat (Machine.load_store _ _ _)
  have h0kept : ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) →
      (m.store 64#256 nf).byte b = m.byte b := fun b b1 b2 => by
    rw [Machine.byte_store_ne _ _ (by omega)]
  generalize m.store 64#256 nf = m0 at *
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (k : ℕ) (ps : List Word) (v9 : Word),
    l = [off, e, 0, 160#256, 0#256, m.load 64#256 + BitVec.ofNat 256 (32 * k), m.load 64#256,
      off + 160#256, off + BitVec.ofNat 256 (32 * k), v9] ∧
    ps.length = k ∧ k ≤ 5 ∧ free m + 160 ≤ free m' ∧ free m' < 2 ^ 64 ∧
    (∀ j, j < k → m'.load (m.load 64#256 + BitVec.ofNat 256 (32 * j)) = ps.getD j 0 ∧
      Arr m' (ps.getD j 0) (cdArr env (off.toNat + (cdw env (off.toNat + 32 * j)).toNat)) ∧
      free m + 160 ≤ (ps.getD j 0).toNat ∧
      (ps.getD j 0).toNat + 32 +
        32 * (cdArr env (off.toNat + (cdw env (off.toNat + 32 * j)).toNat)).length ≤ free m') ∧
    ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → m'.byte b = m.byte b) ?_ ?_
  · refine ⟨0, [], 0, ?_, rfl, by omega, by omega, by omega, fun j hj => absurd hj (by omega),
      h0kept⟩
    rw [show BitVec.ofNat 256 (32 * 0) = 0#256 from rfl, BitVec.add_zero, BitVec.add_zero]
  rintro l m1 ⟨k, ps, v9, rfl, hpl, hk, hfl, hfu, hel, hkept⟩
  have ts : (off + BitVec.ofNat 256 (32 * k)).toNat = off.toNat + 32 * k :=
    toNat_addLit (by omega)
  have td : (m.load 64#256 + BitVec.ofNat 256 (32 * k)).toNat = free m + 32 * k :=
    toNat_addLit (by omega)
  yul_run using henv
  all_goals yul_vars
  · rename_i w hex hw
    subst hw
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ts, t7] at hex
    have hkn : k = 5 := by omega
    subst hkn
    exact h m1 ps hpl hel hfl hfu hkept
  rename_i w9 hlt h9 hgt
  rw [ts] at h9
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ts, t7] at hlt
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at hgt
  have hw9 : w9 = cdw env (off.toNat + 32 * k) := h9
  have tow : (off + w9).toNat = off.toNat + w9.toNat := by
    rw [BitVec.toNat_add]
    omega
  clear h9
  have hfm1 : free m1 = (m1.load 64#256).toNat := rfl
  refine abi_decode_array_uint256_dyn_b_spec henv (by omega) (by omega) ?_
  intro m2 hb2 hA hfree2 hlt2 hkept2
  clear hb2
  rw [tow, hw9] at hA hfree2
  rw [one_one]
  yul_run using henv
  yul_vars
  rename_i w5 w8 _ h5 h8
  subst h5 h8
  refine fun _ => ⟨k + 1, ps ++ [m1.load 64#256], w9, ?_, by rw [List.length_append, hpl]; rfl,
    by omega, ?_, ?_, fun j hj => ?_, fun b b1 b2 => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 32 * k + 32 = 32 * (k + 1) by omega]
  · rw [show free (m2.store (m.load 64#256 + BitVec.ofNat 256 (32 * k)) (m1.load 64#256)) = free m2
      from congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))]
    omega
  · rw [show free (m2.store (m.load 64#256 + BitVec.ofNat 256 (32 * k)) (m1.load 64#256)) = free m2
      from congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))]
    exact hlt2
  · rw [show free (m2.store (m.load 64#256 + BitVec.ofNat 256 (32 * k)) (m1.load 64#256)) = free m2
      from congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))]
    by_cases hjk : j = k
    · subst hjk
      rw [List.getD_append_right _ _ _ _ (by omega), hpl, Nat.sub_self, List.getD_cons_zero,
        Machine.load_store]
      refine ⟨rfl, hA.same fun b b1 b2 => Machine.byte_store_ne _ _ (by omega), by omega, ?_⟩
      rw [cdArr_length]
      omega
    · have hj' : j < k := by omega
      obtain ⟨e1, e2, e3, e4⟩ := hel j hj'
      have tj : (m.load 64#256 + BitVec.ofNat 256 (32 * j)).toNat = free m + 32 * j :=
        toNat_addLit (by omega)
      rw [List.getD_append _ _ _ _ (by omega), Machine.load_store_ne _ _ (by omega),
        load_kept fun b b1 b2 => hkept2 b (by omega) (by omega)]
      refine ⟨e1, e2.same fun b b1 b2 => ?_, e3, by omega⟩
      rw [Machine.byte_store_ne _ _ (by omega)]
      exact hkept2 b (by omega) (by omega)
  · rw [Machine.byte_store_ne _ _ (by omega), hkept2 b (by omega) b2]
    exact hkept b b1 b2

set_option maxHeartbeats 2000000 in
/-- A `Round` of the calldata (eight words) as a new struct. -/
theorem abi_decode_struct_Round_spec (henv : env.self.funs = funs)
    {off e : Word} {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (ho : off.toNat < 2 ^ 128)
    (h : ∀ m', (m'.load (m.load 64#256) = cdw env off.toNat ∧
        m'.load (m.load 64#256 + 32#256) = cdw env (off.toNat + 32) ∧
        m'.load (m.load 64#256 + 64#256) = cdw env (off.toNat + 64) ∧
        m'.load (m.load 64#256 + 96#256) = cdw env (off.toNat + 96) ∧
        m'.load (m.load 64#256 + 128#256) = cdw env (off.toNat + 128) ∧
        m'.load (m.load 64#256 + 160#256) = cdw env (off.toNat + 160) ∧
        m'.load (m.load 64#256 + 192#256) = cdw env (off.toNat + 192) ∧
        m'.load (m.load 64#256 + 224#256) = cdw env (off.toNat + 224)) →
      free m' = free m + 256 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env abi_decode_struct_Round [off, e] m Q := by
  refine SCall.intro ?_
  simp only [abi_decode_struct_Round, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  have hfm : free m = (m.load 64#256).toNat := rfl
  have n64 : (64#256 : Word).toNat = 64 := rfl
  yul_run using henv
  yul_vars
  subst_vars
  refine finalize_allocation_47819_spec fun ha1 ha2 => ?_
  yul_run using henv
  yul_vars
  subst_vars
  have tp32 : (m.load 64#256 + 32#256).toNat = free m + 32 := toNat_addLit (by omega)
  have to32 : (off + 32#256).toNat = off.toNat + 32 := toNat_addLit (by omega)
  have tp64 : (m.load 64#256 + 64#256).toNat = free m + 64 := toNat_addLit (by omega)
  have to64 : (off + 64#256).toNat = off.toNat + 64 := toNat_addLit (by omega)
  have tp96 : (m.load 64#256 + 96#256).toNat = free m + 96 := toNat_addLit (by omega)
  have to96 : (off + 96#256).toNat = off.toNat + 96 := toNat_addLit (by omega)
  have tp128 : (m.load 64#256 + 128#256).toNat = free m + 128 := toNat_addLit (by omega)
  have to128 : (off + 128#256).toNat = off.toNat + 128 := toNat_addLit (by omega)
  have tp160 : (m.load 64#256 + 160#256).toNat = free m + 160 := toNat_addLit (by omega)
  have to160 : (off + 160#256).toNat = off.toNat + 160 := toNat_addLit (by omega)
  have tp192 : (m.load 64#256 + 192#256).toNat = free m + 192 := toNat_addLit (by omega)
  have to192 : (off + 192#256).toNat = off.toNat + 192 := toNat_addLit (by omega)
  have tp224 : (m.load 64#256 + 224#256).toNat = free m + 224 := toNat_addLit (by omega)
  have to224 : (off + 224#256).toNat = off.toNat + 224 := toNat_addLit (by omega)
  refine h _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ fun b b1 b2 => ?_
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store]
    rfl
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store, to32]
    rfl
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store, to64]
    rfl
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store, to96]
    rfl
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store, to128]
    rfl
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store, to160]
    rfl
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store, to192]
    rfl
  · rw [Machine.load_store, to224]
    rfl
  · show (Machine.load _ 64#256).toNat = _
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store]
    omega
  · show (Machine.load _ 64#256).toNat < _
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store]
    omega
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

end ZkEvm
