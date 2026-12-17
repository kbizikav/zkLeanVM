module

public import ZkEvm.Coefficients
public import ZkEvm.Abi

@[expose] public section

/-! Each validated claim contributes exactly five base-field words to a padded array. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


/-- A word rounded down to a multiple of eight. -/
theorem round8 (n : Word) : (n &&& 115792089237316195423570985008687907853269984665640564039457584007913129639928#256).toNat = n.toNat / 8 * 8 := by
  have e : (n &&& 115792089237316195423570985008687907853269984665640564039457584007913129639928#256).toNat = n.toNat &&& 115792089237316195423570985008687907853269984665640564039457584007913129639928 := by
    rw [BitVec.toNat_and]
    rfl
  rw [e, and_split 3, show 115792089237316195423570985008687907853269984665640564039457584007913129639928 % 2 ^ 3 = 0 from by norm_num,
    show 115792089237316195423570985008687907853269984665640564039457584007913129639928 / 2 ^ 3 = 2 ^ 253 - 1 from by norm_num, Nat.and_zero,
    Nat.and_two_pow_sub_one_eq_mod]
  have := n.isLt
  omega

/-- A part of the zeros after a list, replaced. -/
theorem splice_fill (A l : List Word) (k : ℕ) :
    (A ++ List.replicate k 0).take A.length ++ l ++
        (A ++ List.replicate k 0).drop (A.length + l.length) =
      A ++ l ++ List.replicate (k - l.length) 0 := by
  rw [List.take_left' rfl, List.drop_append, List.drop_replicate,
    List.drop_eq_nil_of_le (by omega), List.nil_append,
    show A.length + l.length - A.length = l.length from by omega]

/-- `splice_fill` for five words. -/
theorem splice_fill5 (A : List Word) (v0 v1 v2 v3 v4 : Word) (k : ℕ) {n : ℕ}
    (hn : A.length = n) :
    (A ++ List.replicate k 0).take n ++ [v0, v1, v2, v3, v4] ++
        (A ++ List.replicate k 0).drop (n + 5) =
      A ++ [v0, v1, v2, v3, v4] ++ List.replicate (k - 5) 0 := by
  subst hn
  exact splice_fill A [v0, v1, v2, v3, v4] k

/-- One more of a list's elements. -/
theorem take_succ_getD (l : List Word) {i : ℕ} (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i 0] := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.take_succ_eq_append_getElem h

def flatCount (n : ℕ) : ℕ := (5 * (n + 1) + 7) / 8 * 8

def ClaimPrefix (m M : Machine) (ws : List Word) (value : Word) (i : ℕ) : Prop :=
  ∃ els : List EF, els.length = i ∧ els.map packed = (ws ++ [value]).take i ∧
    Arr M (m.load 64#256) (els.flatMap coeffWords ++
      List.replicate (flatCount ws.length - 5 * i) 0) ∧
    free M = free m + 32 + 32 * flatCount ws.length ∧ free M < 2 ^ 64 ∧
    ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → M.byte b = m.byte b

variable {M : Machine} {ws : List Word} {value : Word} {i : ℕ}

set_option maxHeartbeats 700000 in
theorem ClaimPrefix.push (hf : 128 ≤ free m) (pre : ClaimPrefix m M ws value i)
    (hi : i ≤ ws.length) {e : EF} (he : (ws ++ [value]).getD i 0 = packed e) :
    let p := m.load 64#256 + BitVec.ofNat 256 i * 160#256
    ClaimPrefix m (((((M.store (p + 32#256) (packed e >>> 224)).store
      (p + 64#256) (packed e >>> 192 &&& 4294967295#256)).store
      (p + 96#256) (packed e >>> 160 &&& 4294967295#256)).store
      (p + 128#256) (packed e >>> 128 &&& 4294967295#256)).store
      (p + 160#256) (packed e >>> 96 &&& 4294967295#256)) ws value (i + 1) := by
  obtain ⟨els, hell, hmap, hArr, h64, fit, hk⟩ := pre
  have room : 5 * (ws.length + 1) ≤ flatCount ws.length := by unfold flatCount; omega
  have fm : free m = (m.load 64#256).toNat := rfl
  have e160 : BitVec.ofNat 256 i * 160#256 = BitVec.ofNat 256 (5 * i) <<< 5 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ofNat_toNat_lt (by omega),
      ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
    omega
  have hA5 : (els.flatMap coeffWords).length = 5 * i := by rw [length_flatMap_coeffWords, hell]
  have hXl : (els.flatMap coeffWords ++ List.replicate (flatCount ws.length - 5 * i) 0).length =
      flatCount ws.length := by
    rw [List.length_append, hA5, List.length_replicate]
    omega
  obtain ⟨q0, q1, q2, q3, q4⟩ := lanes_packed e
  dsimp only
  rw [q0, q1, q2, q3, q4, e160]
  have hst := hArr.store5 (pos := BitVec.ofNat 256 (5 * i)) (BitVec.ofNat 256 e.c0.val)
    (BitVec.ofNat 256 e.c1.val) (BitVec.ofNat 256 e.c2.val) (BitVec.ofNat 256 e.c3.val)
    (BitVec.ofNat 256 e.c4.val) (by rw [ofNat_toNat_lt (by omega), hXl]; omega)
  rw [ofNat_toNat_lt (by omega)] at hst
  obtain ⟨hArr', hk'⟩ := hst
  rw [splice_fill5 _ _ _ _ _ _ _ hA5] at hArr'
  generalize wrote : Machine.store _ _ _ = N at hk' hArr' ⊢
  have := c64
  have store : ∀ N : Machine,
      (∀ j, j < free m → N.byte j = M.byte j) → free N = free M :=
    fun N keep => congrArg BitVec.toNat (load_kept fun j _ _ => keep j (by omega))
  have next := store N (fun j hj => hk' j (by omega))
  refine ⟨els ++ [e], by rw [List.length_append, hell]; rfl, ?_, ?_, next.trans h64,
    lt_of_eq_of_lt next fit, fun b hb hn => (hk' b (by omega)).trans (hk b hb hn)⟩
  · rw [List.map_append, hmap, take_succ_getD _ (by rw [List.length_append, List.length_singleton]; omega), he]
    rfl
  · rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show flatCount ws.length - 5 * (i + 1) = flatCount ws.length - 5 * i - 5 by omega]
    exact hArr'

theorem ClaimPrefix.done (pre : ClaimPrefix m M ws value (ws.length + 1)) :
    ∃ (es : List EF) (e : EF), ws = es.map packed ∧ value = packed e ∧
      Arr M (m.load 64#256) ((es ++ [e]).flatMap coeffWords ++
        List.replicate (flatCount ws.length - 5 * (ws.length + 1)) 0) ∧
      free M = free m + 32 + 32 * flatCount ws.length ∧ free M < 2 ^ 64 ∧
      ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i := by
  obtain ⟨els, _, map, arr, fm, fit, keep⟩ := pre
  rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton])] at map
  obtain ⟨es, tail, rfl, hes, ht⟩ := List.map_eq_append_iff.mp map
  obtain ⟨e, rfl, hev⟩ := List.map_eq_singleton_iff.mp ht
  exact ⟨es, e, hes.symm, hev.symm, arr, fm, fit, keep⟩

end ZkEvm
