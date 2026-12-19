module

public import ZkEvm.Merkle
public import ZkLeanVM.Terminal.Bytes

@[expose] public section

/-!
# A path of words is an opening of the Lean verifier

The contracts hold a digest in a word with sixteen zero bits at the bottom; the Lean verifier
holds its first 30 bytes in eight limbs (`limbs`). The verifier's digest of a leaf and of two
children are the contracts' (`runK_leafDigest`, `runK_nodeDigest`), so a path of words that
climbs to the root is an opening `verifyPath` takes (`runK_verifyPath`). A row of the call's
data that `hashRows` passed is the bytes of field elements (`rowOk_scalars`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

/-- Four limbs of a number below `2^120`, put together. -/
theorem pack4_limbs4 {n : ℕ} (h : n < 2 ^ 120) : pack4 (limbs4 n) = n := by
  have key : ∀ x, x % 1073741824 % P = x % 1073741824 := fun x =>
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num)) (by rw [P_eq]; norm_num))
  simp only [limbs4, pack4, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, natToF, key, Nat.reduceSub,
    Nat.reduceMul, Nat.reducePow]
  omega

/-- Bytes as a number and back. -/
theorem beOfNat_natOfBE (bs : List UInt8) : beOfNat bs.length (natOfBE bs) = bs :=
  natOfBE_inj (length_beOfNat _ _) (by rw [natOfBE_beOfNat, Nat.mod_eq_of_lt (natOfBE_lt bs)])

/-- A digest's limbs decode to its first 30 bytes and two zeros. -/
theorem decode240_encode240_eq {d : List UInt8} (h : d.length = 32) :
    decode240 (encode240 d) = some (d.take 30 ++ [0, 0]) := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (decode240_encode240_isSome d)
  obtain ⟨-, -, e⟩ := decode240_eq hl
  have h1 : (d.take 15).length = 15 := by rw [List.length_take]; omega
  have h2 : ((d.drop 15).take 15).length = 15 := by rw [List.length_take, List.length_drop]; omega
  have la : (limbs4 (natOfBE (d.take 15))).length = 4 := by simp [limbs4]
  have lb : (limbs4 (natOfBE ((d.drop 15).take 15))).length = 4 := by simp [limbs4]
  have n1 : natOfBE (d.take 15) < 2 ^ 120 := by
    have := natOfBE_lt (d.take 15)
    rw [h1] at this
    exact lt_of_lt_of_eq this (by norm_num)
  have n2 : natOfBE ((d.drop 15).take 15) < 2 ^ 120 := by
    have := natOfBE_lt ((d.drop 15).take 15)
    rw [h2] at this
    exact lt_of_lt_of_eq this (by norm_num)
  have b1 := beOfNat_natOfBE (d.take 15)
  have b2 := beOfNat_natOfBE ((d.drop 15).take 15)
  rw [h1] at b1
  rw [h2] at b2
  rw [hl, e, encode240_eq, List.take_left' la, List.drop_left' la, List.take_of_length_le (le_of_eq lb),
    pack4_limbs4 n1, pack4_limbs4 n2, b1, b2, show 30 = 15 + 15 from rfl, List.take_add]

/-- A word with sixteen zero bits at the bottom ends in two zero bytes. -/
theorem low0_bytes {w : Word} (h : Low0 w) : (bytesOfWord w).take 30 ++ [0, 0] = bytesOfWord w := by
  have hw : w.toNat % 2 ^ 16 = 0 := by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_and, show (65535#256 : Word).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
  refine List.ext_getElem (by simp [bytesOfWord_length]) fun i h1 h2 => ?_
  rw [bytesOfWord_length] at h2
  by_cases hi : i < 30
  · rw [List.getElem_append_left (by rw [List.length_take, bytesOfWord_length]; omega),
      List.getElem_take]
  · have e := getD_bytesOfWord w i h2
    rw [List.getD_eq_getElem _ _ (by rw [bytesOfWord_length]; exact h2)] at e
    rw [List.getElem_append_right (by rw [List.length_take, bytesOfWord_length]; omega), e]
    have hi' : i = 30 ∨ i = 31 := by omega
    rcases hi' with rfl | rfl
    · exact (UInt8.toNat_inj.mp (by
        rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
        show 0 = _
        omega))
    · exact (UInt8.toNat_inj.mp (by
        rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
        show 0 = _
        omega))

/-- The mask as a number: the bottom sixteen bits go. -/
theorem dmask_toNat (w : Word) : (dmask w).toNat = 2 ^ 16 * (w.toNat / 2 ^ 16) := by
  have hw := w.isLt
  rw [dmask, BitVec.toNat_and,
    show (115792089237316195423570985008687907853269984665640564039457584007913129574400#256 :
      Word).toNat = 2 ^ 256 - 2 ^ 16 from rfl, and_split 16,
    show (2 ^ 256 - 2 ^ 16) % 2 ^ 16 = 0 from by norm_num, Nat.and_zero,
    show (2 ^ 256 - 2 ^ 16) / 2 ^ 16 = 2 ^ 240 - 1 from by norm_num,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The mask leaves a word's first 30 bytes. -/
theorem take30_dmask (w : Word) : (bytesOfWord (dmask w)).take 30 = (bytesOfWord w).take 30 := by
  refine List.ext_getElem (by simp [bytesOfWord_length]) fun i h1 h2 => ?_
  have hi : i < 30 := by
    rw [List.length_take, bytesOfWord_length] at h1
    omega
  have e1 := getD_bytesOfWord (dmask w) i (by omega)
  have e2 := getD_bytesOfWord w i (by omega)
  rw [List.getD_eq_getElem _ _ (by rw [bytesOfWord_length]; omega)] at e1 e2
  have e3 : (2 ^ 16 * (w.toNat / 2 ^ 16)) >>> 16 = w.toNat >>> 16 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [List.getElem_take, List.getElem_take, e1, e2, dmask_toNat,
    show 8 * (31 - i) = 16 + (8 * (31 - i) - 16) from by omega, Nat.shiftRight_add,
    Nat.shiftRight_add, e3]

/-- A digest's limbs are of its first 30 bytes. -/
theorem encode240_take (d : List UInt8) : encode240 (d.take 30) = encode240 d := by
  rw [encode240_eq, encode240_eq, List.take_take, List.drop_take, List.take_take]
  rfl

/-- A digest held in a word, as the Lean verifier's eight limbs. -/
def limbs (w : Word) : List F := encode240 (bytesOfWord w)

/-- The limbs do not see the bits the mask takes. -/
theorem limbs_dmask (w : Word) : limbs (dmask w) = limbs w := by
  rw [limbs, ← encode240_take, take30_dmask, encode240_take, limbs]

/-- The limbs of a masked word decode to the word's bytes. -/
theorem decode240_limbs {w : Word} (h : Low0 w) : decode240 (limbs w) = some (bytesOfWord w) := by
  rw [limbs, decode240_encode240_eq (bytesOfWord_length w), low0_bytes h]

/-- The Lean verifier's digest of two children is the contracts' node. -/
theorem runK_nodeDigest {l r : Word} (hl : Low0 l) (hr : Low0 r) (s : KState) :
    runK (nodeDigest khash (limbs l) (limbs r)) s = some (limbs (nodeW l r), s) := by
  rw [nodeDigest, decode240_limbs hl, decode240_limbs hr, nodeW, limbs_dmask, limbs,
    bytesOfWord_wordOfBytes (keccak256_length _)]
  rfl

/-- The Lean verifier's digest of a leaf is the contracts' leaf. -/
theorem runK_leafDigest (xs : List F) (s : KState) :
    runK (leafDigest khash xs) s = some (limbs (leafW (xs.flatMap beBytes)), s) := by
  rw [leafW, limbs_dmask, limbs, bytesOfWord_wordOfBytes (keccak256_length _)]
  rfl

/-- An odd index. -/
theorem odd_toNat {n : Word} (h : ¬n &&& 1#256 = 0#256) : ¬n.toNat % 2 = 0 := fun e =>
  h (BitVec.eq_of_toNat_eq (by rw [and_one_toNat, e]; rfl))

/-- The Lean verifier's walk up a path is the contracts' `climb`. -/
theorem runK_climb : ∀ (path : List Word) (d n : Word) (s : KState), Low0 d →
    (∀ x ∈ path, Low0 x) →
    runK (List.foldlM (fun (acc : List F × Nat) sibling =>
        if acc.2 % 2 = 0 then do
          let next ← nodeDigest khash acc.1 sibling
          pure (next, acc.2 / 2)
        else do
          let next ← nodeDigest khash sibling acc.1
          pure (next, acc.2 / 2)) (limbs d, n.toNat) (path.map limbs)) s =
      some ((limbs (climb d n path), n.toNat / 2 ^ path.length), s)
  | [], d, n, s, _, _ => by
    rw [List.map_nil, List.foldlM_nil, runK_pure, climb, List.length_nil, Nat.pow_zero, Nat.div_one]
  | x :: p, d, n, s, hd, hp => by
    have hx : Low0 x := hp x (by simp)
    have ih := runK_climb p (parentW n d x) (n >>> 1) s (low0_parentW _ _ _)
      (fun y hy => hp y (by simp [hy]))
    have e2 : (n >>> 1).toNat = n.toNat / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [e2] at ih
    have e3 : n.toNat / 2 / 2 ^ p.length = n.toNat / 2 ^ (p.length + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    rw [List.map_cons, List.foldlM_cons, runK_bind, climb, List.length_cons, ← e3, ← ih]
    by_cases hev : n &&& 1#256 = 0#256
    · simp only [runK_bind, even_toNat hev, ↓reduceIte, runK_nodeDigest hd hx, Option.bind_some,
        runK_pure, parentW, hev]
    · simp only [runK_bind, odd_toNat hev, ↓reduceIte, runK_nodeDigest hx hd, Option.bind_some,
        runK_pure, parentW, hev]

/-- **A path of words is an opening the Lean verifier takes.** -/
theorem runK_verifyPath {root idx : Word} {leaf : List F} {path : List Word} {h : ℕ}
    (hroot : Low0 root) (hpath : ∀ x ∈ path, Low0 x) (hlen : path.length = h)
    (hidx : idx.toNat < 2 ^ h) (hc : climb (leafW (leaf.flatMap beBytes)) idx path = root)
    (s : KState) :
    runK (verifyPath khash (limbs root) h idx.toNat ⟨leaf, path.map limbs⟩) s = some ((), s) := by
  have c1 : ((path.map limbs).length == h && decide (idx.toNat < 2 ^ h)) = true := by
    simp [hlen, hidx]
  have c2 : ((decode240 (limbs root)).isSome &&
      (path.map limbs).all fun digest => (decode240 digest).isSome) = true := by
    rw [decode240_limbs hroot, Option.isSome_some, Bool.true_and, List.all_eq_true]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [decode240_limbs (hpath x hx)]
    rfl
  simp only [verifyPath, runK_bind, c1, c2, runK_need, ↓reduceIte, Option.bind_some, runK_leafDigest,
    runK_climb path (leafW (leaf.flatMap beBytes)) idx s (low0_dmask _) hpath, hc, beq_self_eq_true]

/-- Four bytes that are a number below the prime are the bytes of an element. -/
theorem beBytes_u32be (cd : Array UInt8) (q : ℕ) (h : u32be cd q < 2130706433) :
    beBytes (natToF (u32be cd q)) = readBytes cd q 4 := by
  have h0 := (byteAt cd q).toNat_lt
  have h1 := (byteAt cd (q + 1)).toNat_lt
  have h2 := (byteAt cd (q + 2)).toNat_lt
  have h3 := (byteAt cd (q + 3)).toNat_lt
  have hv : (natToF (u32be cd q)).val = u32be cd q := Nat.mod_eq_of_lt (by rw [P_eq]; exact h)
  have e : ∀ (b : UInt8) (x : ℕ), x % 256 = b.toNat → UInt8.ofNat x = b := fun b x hx =>
    UInt8.toNat_inj.mp (by rw [UInt8.toNat_ofNat']; exact hx)
  simp only [beBytes, leBytes, hv, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, readBytes]
  have hu : u32be cd q = 2 ^ 24 * (byteAt cd q).toNat + 2 ^ 16 * (byteAt cd (q + 1)).toNat +
    2 ^ 8 * (byteAt cd (q + 2)).toNat + (byteAt cd (q + 3)).toNat := rfl
  rw [e (byteAt cd q) (u32be cd q / 256 ^ 3 % 256) (by rw [hu]; omega),
    e (byteAt cd (q + 1)) (u32be cd q / 256 ^ 2 % 256) (by rw [hu]; omega),
    e (byteAt cd (q + 2)) (u32be cd q / 256 ^ 1 % 256) (by rw [hu]; omega),
    e (byteAt cd (q + 3)) (u32be cd q / 256 ^ 0 % 256) (by rw [hu]; omega)]
  rfl

/-- A row of elements below the prime is the bytes of field elements. -/
theorem rowOk_scalars (cd : Array UInt8) (p : ℕ) : ∀ w, rowOk cd p w →
    ∃ xs : List F, xs.length = w ∧ xs.flatMap beBytes = readBytes cd p (4 * w)
  | 0, _ => ⟨[], rfl, rfl⟩
  | w + 1, h => by
    obtain ⟨xs, hl, hx⟩ := rowOk_scalars cd p w fun i hi => h i (Nat.lt_succ_of_lt hi)
    refine ⟨xs ++ [natToF (u32be cd (p + 4 * w))], by rw [List.length_append, hl]; rfl, ?_⟩
    rw [List.flatMap_append, hx, List.flatMap_singleton, beBytes_u32be _ _ (h w (Nat.lt_succ_self _)),
      Nat.mul_succ, readBytes_add]

end ZkEvm
