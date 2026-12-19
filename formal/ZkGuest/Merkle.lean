module

public import ZkGuest.Loop

@[expose] public section

/-!
# A Merkle opening, as the guest checks it

`decompose_and_verify_merkle_batch_const` (whir.py) and the query it inlines (utils.py): a
sampled value's low bits are an index, split into nibbles the guest checks; a leaf's chunks are
hashed from the last; the digest climbs the path by the index's bits, four levels a nibble, to
the root; and the nibbles give the power of the domain's generator at the index. Here are the
values, what the generated proofs chain (`tools/gen_guest.py`: the leaf's chunks, the levels and
the tables of a nibble's sixteen values are as many as a member has), and the lemmas they end
with.
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

variable (permute : List F → List F) (m : Memory)

/-! ## The path -/

/-- Two digests to one (the statement's `compress`). -/
def compress (l r : List F) : List F :=
  (List.zipWith (· + ·) (permute (l ++ r)) (l ++ r)).take 8

theorem pos_compress {a b c : F} (h : Pos permute m a b c false none false) :
    cells m c 8 = compress permute (cells m a 8) (cells m b 8) := by
  have h := h.2.2.2.2
  simp only [↓reduceIte, Bool.false_eq_true, prefixEq, beq_iff_eq, posInput, leftOf] at h
  rw [cells_add m c 8 8, List.take_left' (by simp [cells])] at h
  rw [h, cells_add m a 4 4]
  rfl

/-- A level of a path: the digest so far and its sibling, on the sides the index's low bit
says; the index's other bits are for the levels above. -/
def level (acc : List F × ℕ) (sib : List F) : List F × ℕ :=
  (if acc.2 % 2 = 0 then compress permute acc.1 sib else compress permute sib acc.1, acc.2 / 2)

theorem foldl_level_snd : ∀ (sibs : List (List F)) (s : List F) (i : ℕ),
    (sibs.foldl (level permute) (s, i)).2 = i / 2 ^ sibs.length
  | [], s, i => by simp
  | sib :: sibs, s, i => by
    simp only [List.foldl_cons, level, foldl_level_snd sibs, List.length_cons, pow_succ',
      Nat.div_div_eq_div_mul]

/-- The siblings at `path`, `L` digests in a row. -/
def siblings (path : F) (L : ℕ) : List (List F) :=
  (List.range L).map fun j => cells m (path + natToF (8 * j)) 8

theorem length_siblings (path : F) (L : ℕ) : (siblings m path L).length = L := by
  simp [siblings]

/-- **Levels climbed**: the digest at `sout` is what the one at `sin` becomes by `L` levels, the
siblings at `path`, on the sides `i`'s bits say (whatever the index is above them). -/
def Climbed (L i : ℕ) (sin path sout : F) : Prop :=
  i < 2 ^ L ∧ ∀ q, cells m sout 8
    = ((siblings m path L).foldl (level permute) (cells m sin 8, i + 2 ^ L * q)).1

/-- A level, the digest on the left. -/
theorem Climbed.z {s sib u : F} (p : Pos permute m s sib u false none false) :
    Climbed permute m 1 0 s sib u := by
  refine ⟨by decide, fun q => ?_⟩
  simp only [siblings, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, natToF_zero,
    add_zero, List.foldl_cons, List.foldl_nil, level, Nat.zero_add, pow_one,
    Nat.mul_mod_right, ↓reduceIte]
  exact pos_compress permute m p

/-- A level, the digest on the right. -/
theorem Climbed.o {s sib u : F} (p : Pos permute m sib s u false none false) :
    Climbed permute m 1 1 s sib u := by
  refine ⟨by decide, fun q => ?_⟩
  simp only [siblings, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, natToF_zero,
    add_zero, List.foldl_cons, List.foldl_nil, level, pow_one]
  rw [show (1 + 2 * q) % 2 = 1 by omega]
  exact pos_compress permute m p

/-- Levels, then the levels above them. -/
theorem Climbed.append {L1 L2 i1 i2 : ℕ} {s p t p2 u : F} (h1 : Climbed permute m L1 i1 s p t)
    (h2 : Climbed permute m L2 i2 t p2 u) (hp : p2 = p + natToF (8 * L1)) :
    Climbed permute m (L1 + L2) (i1 + 2 ^ L1 * i2) s p u := by
  subst hp
  refine ⟨?_, fun q => ?_⟩
  · calc i1 + 2 ^ L1 * i2 < 2 ^ L1 + 2 ^ L1 * i2 := Nat.add_lt_add_right h1.1 _
      _ = 2 ^ L1 * (i2 + 1) := by ring
      _ ≤ 2 ^ L1 * 2 ^ L2 := Nat.mul_le_mul_left _ h2.1
      _ = 2 ^ (L1 + L2) := (pow_add 2 L1 L2).symm
  · have e : i1 + 2 ^ L1 * i2 + 2 ^ (L1 + L2) * q = i1 + 2 ^ L1 * (i2 + 2 ^ L2 * q) := by
      rw [pow_add]
      ring
    have sp : siblings m p (L1 + L2)
        = siblings m p L1 ++ siblings m (p + natToF (8 * L1)) L2 := by
      simp only [siblings, List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp]
      rw [Nat.mul_add, natToF_add, add_assoc]
    have a2 := foldl_level_snd permute (siblings m p L1) (cells m s 8)
      (i1 + 2 ^ L1 * (i2 + 2 ^ L2 * q))
    rw [length_siblings, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1.1,
      Nat.zero_add] at a2
    rw [e, sp, List.foldl_append,
      show (siblings m p L1).foldl (level permute) (cells m s 8, i1 + 2 ^ L1 * (i2 + 2 ^ L2 * q))
        = (cells m t 8, i2 + 2 ^ L2 * q) from Prod.ext (h1.2 _).symm a2]
    exact h2.2 q

/-- **A stretch of a path, with the power its bits give**: the levels climbed, and `c` the
power of `w` by the index's bits there. -/
def Step (w : F) (L i : ℕ) (sin path sout c : F) : Prop :=
  Climbed permute m L i sin path sout ∧ c = w ^ i

/-- The first stretch's power, times the one the product starts from. -/
theorem Step.first {w : F} {L i : ℕ} {s p t c0 c2 c : F} (h : Step permute m w L i s p t c2)
    (h1 : 1 = c0) (hc : c = c0 * c2) : Step permute m w L i s p t c :=
  ⟨h.1, by rw [hc, ← h1, one_mul, h.2]⟩

/-- A stretch, then the one above it: its generator is the first's, raised as the levels
below say. -/
theorem Step.append {w w2 : F} {L1 L2 i1 i2 : ℕ} {s p t p2 u c1 c2 c : F}
    (h1 : Step permute m w L1 i1 s p t c1) (h2 : Step permute m w2 L2 i2 t p2 u c2)
    (hp : p2 = p + natToF (8 * L1)) (g : w2 = w ^ 2 ^ L1) (hc : c = c1 * c2) :
    Step permute m w (L1 + L2) (i1 + 2 ^ L1 * i2) s p u c :=
  ⟨h1.1.append permute m h2.1 hp, by rw [hc, h1.2, h2.2, g, ← pow_mul, ← pow_add]⟩

/-! ## The leaf -/

/-- A leaf's chunks from the last: `k` of its `n`. -/
def chunksRev (data : F) (n k : ℕ) : List F :=
  ((List.range k).map fun j => cells m (data + natToF (8 * (n - 1 - j))) 8).flatten

theorem chunksRev_succ (data : F) (n k : ℕ) : chunksRev m data n (k + 1)
    = chunksRev m data n k ++ cells m (data + natToF (8 * (n - 1 - k))) 8 := by
  simp [chunksRev, List.range_succ]

theorem length_chunksRev (data : F) (n : ℕ) : ∀ k, (chunksRev m data n k).length = 8 * k
  | 0 => rfl
  | k + 1 => by
    rw [chunksRev_succ, List.length_append, length_chunksRev data n k, length_cells]
    omega

/-- The sponge's half state after `k` of a leaf's chunks, from the last. -/
def RtlAbsorbed (n k : ℕ) (iv data st : F) : Prop :=
  cells m st 8 = absorbHalf permute k (cells m iv 8) (chunksRev m data n k)

theorem RtlAbsorbed.zero (n : ℕ) (iv data : F) : RtlAbsorbed permute m n 0 iv data iv := by
  rw [RtlAbsorbed, absorbHalf]

theorem RtlAbsorbed.snoc {n k : ℕ} {iv data st b st' : F}
    (h : RtlAbsorbed permute m n k iv data st) (p : Pos permute m st b st' true none true)
    (hb : b = data + natToF (8 * (n - 1 - k))) : RtlAbsorbed permute m n (k + 1) iv data st' := by
  subst hb
  have len := length_chunksRev m data n k
  rw [RtlAbsorbed, chunksRev_succ, absorbHalf_add permute k 1, List.take_left' len,
    List.drop_left' len, ← h, absorbHalf, absorbHalf,
    List.take_of_length_le (length_cells m _ 8).le]
  exact pos_half permute m p

/-- **A leaf's digest**: the sponge over its `n` chunks from the last, from the state `iv`. -/
def Leaf (n : ℕ) (iv : List F) (data digest : F) : Prop :=
  cells m digest 8 = sliceHash permute (n - 1) iv (chunksRev m data n n)

theorem RtlAbsorbed.leaf {n k : ℕ} {iv data st b out digest : F}
    (h : RtlAbsorbed permute m n k iv data st) (p : Pos permute m st b out false none true)
    (hb : b = data) (hn : n = k + 1) (hd : digest = out + 8) :
    Leaf permute m n (cells m iv 8) data digest := by
  subst hb hn hd
  have len := length_chunksRev m b (k + 1) k
  rw [Leaf, Nat.add_sub_cancel, sliceHash_eq, chunksRev_succ, List.take_left' len,
    List.drop_left' len, ← h, Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero, natToF_zero,
    add_zero, ← pos_full permute m p, cells_add m out 8 8, drop_cells_append]
  rfl

/-! ## The index -/

/-- **The guest's split of a value** into six nibbles and what is above them: `t` is the value
less the nibbles' sum, over `2^24` (the field's size is `127 * 2^24 + 1`, so `127` times the
difference); it is below `128`, and the nibbles are zero if it is `127`. So the nibbles are the
value's low 24 bits: the split is of the value itself, not of it and the field's size more. -/
theorem val_nibbles {a d t n0 n1 n2 n3 n4 n5 c1 c2 c3 c4 c5 s1 s2 s3 s4 s : F}
    (r0 : n0.val < 16) (r1 : n1.val < 16) (r2 : n2.val < 16) (r3 : n3.val < 16)
    (r4 : n4.val < 16) (r5 : n5.val < 16)
    (e1 : c1 = 16 * n1) (f1 : s1 = n0 + c1) (e2 : c2 = 256 * n2) (f2 : s2 = s1 + c2)
    (e3 : c3 = 4096 * n3) (f3 : s3 = s2 + c3) (e4 : c4 = 65536 * n4) (f4 : s4 = s3 + c4)
    (e5 : c5 = 1048576 * n5) (f5 : s = s4 + c5)
    (hd : s = d + a) (ht : t = 127 * d) (ht' : t.val < 128) (h127 : t.val = 127 → s.val = 0) :
    a.val = n0.val + 16 * n1.val + 256 * n2.val + 4096 * n3.val + 65536 * n4.val
      + 1048576 * n5.val + 2 ^ 24 * t.val := by
  have v1 := (congrArg Fin.val e1).trans (Fin.val_mul 16 n1)
  have v2 := (congrArg Fin.val e2).trans (Fin.val_mul 256 n2)
  have v3 := (congrArg Fin.val e3).trans (Fin.val_mul 4096 n3)
  have v4 := (congrArg Fin.val e4).trans (Fin.val_mul 65536 n4)
  have v5 := (congrArg Fin.val e5).trans (Fin.val_mul 1048576 n5)
  have w1 := (congrArg Fin.val f1).trans (Fin.val_add n0 c1)
  have w2 := (congrArg Fin.val f2).trans (Fin.val_add s1 c2)
  have w3 := (congrArg Fin.val f3).trans (Fin.val_add s2 c3)
  have w4 := (congrArg Fin.val f4).trans (Fin.val_add s3 c4)
  have w5 := (congrArg Fin.val f5).trans (Fin.val_add s4 c5)
  have vd := (congrArg Fin.val hd).trans (Fin.val_add d a)
  have vt := (congrArg Fin.val ht).trans (Fin.val_mul 127 d)
  have la := a.isLt
  have ld := d.isLt
  rw [show ((16 : F)).val = 16 from rfl] at v1
  rw [show ((256 : F)).val = 256 from rfl] at v2
  rw [show ((4096 : F)).val = 4096 from rfl] at v3
  rw [show ((65536 : F)).val = 65536 from rfl] at v4
  rw [show ((1048576 : F)).val = 1048576 from rfl] at v5
  rw [show ((127 : F)).val = 127 from rfl] at vt
  unfold P at v1 v2 v3 v4 v5 w1 w2 w3 w4 w5 vd vt la ld
  omega

/-! ## A query -/

/-- Each generated query frame checks the sibling offset for its leaf width. -/
def siblingStart (leaf : F) (width : ℕ) : F :=
  leaf + natToF (2 * width + 9)

/-- **A query, opened**: the leaf at `leaf` hashes, from the state `iv`, to a digest that climbs
`height` levels to the root, on the sides the low bits of the value `a` say; and `stir` is the
power of `w` by those bits. -/
def Opened (height n : ℕ) (w : F) (iv : List F) (root a leaf stir : F) : Prop :=
  ∃ digest, Leaf permute m n iv leaf digest
    ∧ Climbed permute m height (a.val % 2 ^ height) digest (siblingStart leaf (8 * n)) root
    ∧ stir = w ^ (a.val % 2 ^ height)

/-- **A round's queries, opened**: as many as `count`, the values sampled at `sampled`, the
points at `points` and the leaves at `leaves`; a leaf's hash starts from the state that says
how long it is. -/
def Batch (height n : ℕ) (w : F) (count sampled root points leaves : F) : Prop :=
  ∃ k, count = natToF k ∧ ∀ j < k,
    Opened permute m height n w (natToF (8 * n) :: List.replicate 7 0) root
      (cell m (sampled + natToF j)) (cell m (leaves + natToF j)) (cell m (points + natToF j))

namespace MerkleQuery

/-! ## A turn of a batch's loop

`for i in range(0, num_queries)`, of a member's `height` and count `n` of a leaf's chunks, the
first nibble's generator `w`. The frame has `i` at 2, the leaves' initial state at 3, the
leaves at 4, the count of queries at 5, the root at 6, the sampled values at 7 and the points
at 8; the next turn's is at `K`, a member's own. -/

/-- The loop leaves at the count of queries. -/
def Exit (_ : List F → List F) (m : Memory) (_ _ : ℕ) (_ _ : F) (fp : F) : Prop :=
  cell m (fp + 2) = cell m (fp + 5)

/-- Where the two sides of `if top7 == 2**7 - 1` meet: the nibbles' sum is zero if what is
above them is `127`. -/
def Met (_ : List F → List F) (m : Memory) (_ _ : ℕ) (_ _ : F) (fp : F) : Prop :=
  (cell m (fp + 51)).val = 127 → cell m (fp + 49) = 0

/-- **A turn**: the query is opened, and the next turn has the frame's values, one query on. -/
def Body (permute : List F → List F) (m : Memory) (height n : ℕ) (w K : F) (fp : F) : Prop :=
  Opened permute m height n w (cells m (cell m (fp + 3)) 8) (cell m (fp + 6))
      (cell m (cell m (fp + 7) + cell m (fp + 2))) (cell m (cell m (fp + 4) + cell m (fp + 2)))
      (cell m (cell m (fp + 8) + cell m (fp + 2)))
    ∧ cell m (cell m (fp + K) + 2) = cell m (fp + 2) + 1
    ∧ cell m (cell m (fp + K) + 3) = cell m (fp + 3)
    ∧ cell m (cell m (fp + K) + 4) = cell m (fp + 4)
    ∧ cell m (cell m (fp + K) + 5) = cell m (fp + 5)
    ∧ cell m (cell m (fp + K) + 6) = cell m (fp + 6)
    ∧ cell m (cell m (fp + K) + 7) = cell m (fp + 7)
    ∧ cell m (cell m (fp + K) + 8) = cell m (fp + 8)

/-- **What the loop leaves**: the queries from the frame's to the count, each opened. -/
def Spec (permute : List F → List F) (m : Memory) (height n : ℕ) (w _K : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 5) = cell m (fp + 2) + natToF k ∧ ∀ j < k,
    Opened permute m height n w (cells m (cell m (fp + 3)) 8) (cell m (fp + 6))
      (cell m (cell m (fp + 7) + (cell m (fp + 2) + natToF j)))
      (cell m (cell m (fp + 4) + (cell m (fp + 2) + natToF j)))
      (cell m (cell m (fp + 8) + (cell m (fp + 2) + natToF j)))

variable (height n : ℕ) (w K : F) {fp : F}

theorem exit_z
    (_hm : m.size ≤ 2 ^ 26)
    (c0x0 : cell m (fp + 2) = cell m (fp + 9) + cell m (fp + 5))
    (c0x1 : cell m (fp + 11) = cell m (fp + 9) * cell m (fp + 10))
    (c0x2 : 1 = cell m (fp + 12) + cell m (fp + 11))
    (c0x3 : 0 = cell m (fp + 12) * cell m (fp + 9))
    (cz : cell m (fp + 11) = 0) : Exit permute m height n w K fp :=
  eq_of_test c0x0 c0x1 c0x2 c0x3 cz

theorem met_z
    (_hm : m.size ≤ 2 ^ 26)
    (_ : cell m (fp + 51) = cell m (fp + 56) + 127)
    (_ : cell m (fp + 58) = cell m (fp + 56) * cell m (fp + 57))
    (_ : 1 = cell m (fp + 59) + cell m (fp + 58))
    (_ : 0 = cell m (fp + 59) * cell m (fp + 56))
    (_ : cell m (fp + 58) = 0)
    (z : 0 = cell m (fp + 49)) : Met permute m height n w K fp :=
  fun _ => z.symm

theorem met_o
    (_hm : m.size ≤ 2 ^ 26)
    (x1 : cell m (fp + 51) = cell m (fp + 56) + 127)
    (x2 : cell m (fp + 58) = cell m (fp + 56) * cell m (fp + 57))
    (_ : 1 = cell m (fp + 59) + cell m (fp + 58))
    (_ : 0 = cell m (fp + 59) * cell m (fp + 56))
    (o : cell m (fp + 58) = 1) : Met permute m height n w K fp := fun hv => by
  have e : cell m (fp + 51) = 127 := Fin.ext hv
  rw [x1, add_eq_right] at e
  rw [x2, e, zero_mul] at o
  exact absurd o zero_ne_one

theorem body_o {idx : ℕ} {digest pth p562 p563 p564 p565 : F}
    (_hm : m.size ≤ 2 ^ 26)
    (_ : cell m (fp + 2) = cell m (fp + 9) + cell m (fp + 5))
    (_ : cell m (fp + 11) = cell m (fp + 9) * cell m (fp + 10))
    (_ : 1 = cell m (fp + 12) + cell m (fp + 11))
    (_ : 0 = cell m (fp + 12) * cell m (fp + 9))
    (_ : cell m (fp + 11) = 1)
    (a0 : cell m (fp + 14) = cell m (fp + 7) + cell m (fp + 2))
    (a1 : cell m (cell m (fp + 14)) = cell m (fp + 13))
    (_ : In m (cell m (fp + 14)))
    (e1 : cell m (fp + 40) = 16 * cell m (fp + 16))
    (f1 : cell m (fp + 41) = cell m (fp + 15) + cell m (fp + 40))
    (e2 : cell m (fp + 42) = 256 * cell m (fp + 17))
    (f2 : cell m (fp + 43) = cell m (fp + 41) + cell m (fp + 42))
    (e3 : cell m (fp + 44) = 4096 * cell m (fp + 18))
    (f3 : cell m (fp + 45) = cell m (fp + 43) + cell m (fp + 44))
    (e4 : cell m (fp + 46) = 65536 * cell m (fp + 19))
    (f4 : cell m (fp + 47) = cell m (fp + 45) + cell m (fp + 46))
    (e5 : cell m (fp + 48) = 1048576 * cell m (fp + 20))
    (f5 : cell m (fp + 49) = cell m (fp + 47) + cell m (fp + 48))
    (hd : cell m (fp + 49) = cell m (fp + 50) + cell m (fp + 13))
    (ht : cell m (fp + 51) = 127 * cell m (fp + 50))
    (_ : cell m (fp + 51) = cell m (fp + 56) + 127)
    (_ : cell m (fp + 58) = cell m (fp + 56) * cell m (fp + 57))
    (_ : 1 = cell m (fp + 59) + cell m (fp + 58))
    (_ : 0 = cell m (fp + 59) * cell m (fp + 56))
    (met : Met permute m height n w K fp)
    (d0 : cell m (fp + 60) = fp + 61)
    (l0 : cell m p563 = cell m (fp + 4) + cell m (fp + 2))
    (l1 : cell m (cell m p563) = cell m (fp + 60))
    (_ : In m (cell m p563))
    (s0 : cell m p564 = cell m (fp + 8) + cell m (fp + 2))
    (s1 : cell m (cell m p564) = cell m p562)
    (_ : In m (cell m p564))
    (i1 : cell m p565 = cell m (fp + 2) + 1)
    (n2 : cell m (cell m (fp + K) + 2) = cell m p565)
    (_ : In m (cell m (fp + K) + 2))
    (n3 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (n4 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (n5 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (n6 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6))
    (n7 : cell m (cell m (fp + K) + 7) = cell m (fp + 7))
    (_ : In m (cell m (fp + K) + 7))
    (n8 : cell m (cell m (fp + K) + 8) = cell m (fp + 8))
    (_ : In m (cell m (fp + K) + 8))
    (r0 : (cell m (fp + 15)).val < 16)
    (r1 : (cell m (fp + 16)).val < 16)
    (r2 : (cell m (fp + 17)).val < 16)
    (r3 : (cell m (fp + 18)).val < 16)
    (r4 : (cell m (fp + 19)).val < 16)
    (r5 : (cell m (fp + 20)).val < 16)
    (rt : (cell m (fp + 51)).val < 128)
    (leaf : Leaf permute m n (cells m (cell m (fp + 3)) 8) (fp + 61) digest)
    (path : Step permute m w height idx digest pth (cell m (fp + 6)) (cell m p562))
    (layout : pth = siblingStart (fp + 61) (8 * n))
    (hidx : idx = ((cell m (fp + 15)).val + 16 * (cell m (fp + 16)).val
      + 256 * (cell m (fp + 17)).val + 4096 * (cell m (fp + 18)).val
      + 65536 * (cell m (fp + 19)).val + 1048576 * (cell m (fp + 20)).val) % 2 ^ height)
    (hh : height ≤ 24) : Body permute m height n w K fp := by
  have hv := val_nibbles r0 r1 r2 r3 r4 r5 e1 f1 e2 f2 e3 f3 e4 f4 e5 f5 hd ht rt
    fun h127 => congrArg Fin.val (met h127)
  have ha : (cell m (cell m (fp + 7) + cell m (fp + 2))).val % 2 ^ height = idx := by
    rw [← a0, a1, hv, hidx, show 2 ^ 24 = 2 ^ height * 2 ^ (24 - height) by
      rw [← pow_add, Nat.add_sub_cancel' hh], mul_assoc, Nat.add_mul_mod_self_left]
  refine ⟨⟨digest, ?_, ?_, ?_⟩, n2.trans i1, n3, n4, n5, n6, n7, n8⟩
  · rw [← l0, l1, d0]
    exact leaf
  · rw [ha, ← l0, l1, d0, ← layout]
    exact path.1
  · rw [ha, ← s0, s1]
    exact path.2

theorem spec (h : ∃ k, (∀ j < k, Body permute m height n w K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit permute m height n w K ((fun fp => cell m (fp + K))^[k] fp)) :
    Spec permute m height n w K fp := by
  obtain ⟨k, fr, h0, nx, hb, he⟩ := frames h
  subst h0
  have nx : ∀ j, cell m (fr j + K) = fr (j + 1) := nx
  have h2 : ∀ j ≤ k, cell m (fr j + 2) = cell m (fr 0 + 2) + natToF j :=
    iter_count (f := fun j => cell m (fr j + 2)) fun j hj => by
      show cell m (fr (j + 1) + 2) = cell m (fr j + 2) + 1
      rw [← nx]
      exact (hb j hj).2.1
  have hc : ∀ c : F, (∀ j < k, cell m (cell m (fr j + K) + c) = cell m (fr j + c)) →
      ∀ j ≤ k, cell m (fr j + c) = cell m (fr 0 + c) := fun c hc =>
    iter_const (f := fun j => cell m (fr j + c)) fun j hj => by
      show cell m (fr (j + 1) + c) = cell m (fr j + c)
      rw [← nx]
      exact hc j hj
  have h3 := hc 3 fun j hj => (hb j hj).2.2.1
  have h4 := hc 4 fun j hj => (hb j hj).2.2.2.1
  have h5 := hc 5 fun j hj => (hb j hj).2.2.2.2.1
  have h6 := hc 6 fun j hj => (hb j hj).2.2.2.2.2.1
  have h7 := hc 7 fun j hj => (hb j hj).2.2.2.2.2.2.1
  have h8 := hc 8 fun j hj => (hb j hj).2.2.2.2.2.2.2
  refine ⟨k, ?_, fun j hj => ?_⟩
  · rw [← h5 k le_rfl, ← h2 k le_rfl]
    exact he.symm
  · have h := (hb j hj).1
    rw [h2 j hj.le, h3 j hj.le, h4 j hj.le, h6 j hj.le, h7 j hj.le, h8 j hj.le] at h
    exact h

end MerkleQuery

namespace MerkleBatch

/-- **What a batch leaves** (`decompose_and_verify_merkle_batch_const`, of a member's `height`
and count `n` of a leaf's chunks): its queries opened. The frame has their count at 2, the
values sampled at 3, the root at 4, the points at 5 and the leaves at 6. -/
def Spec (permute : List F → List F) (m : Memory) (height n : ℕ) (w : F) (fp : F) : Prop :=
  Batch permute m height n w (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4))
    (cell m (fp + 5)) (cell m (fp + 6))

variable (height n : ℕ) (w : F) {fp : F}

theorem of {K : F}
    (_hm : m.size ≤ 2 ^ 26)
    (x0 : cell m (fp + 7) = fp + 8)
    (x1 : natToF (8 * n) = cell m (fp + 8))
    (x2 : 0 = cell m (fp + 9))
    (x3 : 0 = cell m (fp + 10))
    (x4 : 0 = cell m (fp + 11))
    (x5 : 0 = cell m (fp + 12))
    (x6 : 0 = cell m (fp + 13))
    (x7 : 0 = cell m (fp + 14))
    (x8 : 0 = cell m (fp + 15))
    (y2 : cell m (cell m (fp + 16) + 2) = 0)
    (_ : In m (cell m (fp + 16) + 2))
    (y3 : cell m (cell m (fp + 16) + 3) = cell m (fp + 7))
    (_ : In m (cell m (fp + 16) + 3))
    (y4 : cell m (cell m (fp + 16) + 4) = cell m (fp + 6))
    (_ : In m (cell m (fp + 16) + 4))
    (y5 : cell m (cell m (fp + 16) + 5) = cell m (fp + 2))
    (_ : In m (cell m (fp + 16) + 5))
    (y6 : cell m (cell m (fp + 16) + 6) = cell m (fp + 4))
    (_ : In m (cell m (fp + 16) + 6))
    (y7 : cell m (cell m (fp + 16) + 7) = cell m (fp + 3))
    (_ : In m (cell m (fp + 16) + 7))
    (y8 : cell m (cell m (fp + 16) + 8) = cell m (fp + 5))
    (_ : In m (cell m (fp + 16) + 8))
    (turns : MerkleQuery.Spec permute m height n w K (cell m (fp + 16))) :
    Spec permute m height n w fp := by
  have iv : cells m (fp + 8) 8 = natToF (8 * n) :: List.replicate 7 0 := by
    rw [cells_eight]
    simp only [guest_code]
    rw [← x1, ← x2, ← x3, ← x4, ← x5, ← x6, ← x7, ← x8]
    rfl
  obtain ⟨k, hk, ho⟩ := turns
  rw [y5, y2, zero_add] at hk
  refine ⟨k, hk, fun j hj => ?_⟩
  have h := ho j hj
  rw [y2, zero_add, y3, y4, y6, y7, y8, x0, iv] at h
  exact h

end MerkleBatch

namespace MerkleHeight

/-- **What a height's batch leaves** (`decompose_and_verify_merkle_batch_with_height`): the
count of a leaf's chunks, at 5, is one of the two the schedule has, and the queries are opened
with it. The frame has their count at 2, the values sampled at 3, the root at 4, the points at
6 and the leaves at 7. -/
def Spec (permute : List F → List F) (m : Memory) (height a b : ℕ) (w : F) (fp : F) : Prop :=
  ∃ n, (n = a ∨ n = b) ∧ cell m (fp + 5) = natToF n
    ∧ Batch permute m height n w (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4))
      (cell m (fp + 6)) (cell m (fp + 7))

variable (height a b : ℕ) (w : F) {fp : F}

/-- The batch a frame at `f` is called with, as this one's. -/
theorem batch_of {n : ℕ} {f : F} (y2 : cell m (f + 2) = cell m (fp + 2))
    (y3 : cell m (f + 3) = cell m (fp + 3)) (y4 : cell m (f + 4) = cell m (fp + 4))
    (y5 : cell m (f + 5) = cell m (fp + 6)) (y6 : cell m (f + 6) = cell m (fp + 7))
    (batch : MerkleBatch.Spec permute m height n w f) :
    Batch permute m height n w (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4))
      (cell m (fp + 6)) (cell m (fp + 7)) := by
  rw [MerkleBatch.Spec, y2, y3, y4, y5, y6] at batch
  exact batch

theorem of_z {f : F}
    (_hm : m.size ≤ 2 ^ 26)
    (x0 : cell m (fp + 5) = cell m (fp + 8) + natToF a)
    (x1 : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (x2 : 1 = cell m (fp + 11) + cell m (fp + 10))
    (x3 : 0 = cell m (fp + 11) * cell m (fp + 8))
    (z : cell m (fp + 10) = 0)
    (y2 : cell m (f + 2) = cell m (fp + 2))
    (_ : In m (f + 2))
    (y3 : cell m (f + 3) = cell m (fp + 3))
    (_ : In m (f + 3))
    (y4 : cell m (f + 4) = cell m (fp + 4))
    (_ : In m (f + 4))
    (y5 : cell m (f + 5) = cell m (fp + 6))
    (_ : In m (f + 5))
    (y6 : cell m (f + 6) = cell m (fp + 7))
    (_ : In m (f + 6))
    (batch : MerkleBatch.Spec permute m height a w f) : Spec permute m height a b w fp :=
  ⟨a, Or.inl rfl, by rw [x0, zero_of_test x1 x2 x3 z, zero_add],
    batch_of permute m height w y2 y3 y4 y5 y6 batch⟩

theorem of_oz {f : F}
    (_hm : m.size ≤ 2 ^ 26)
    (_ : cell m (fp + 5) = cell m (fp + 8) + natToF a)
    (_ : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (_ : 1 = cell m (fp + 11) + cell m (fp + 10))
    (_ : 0 = cell m (fp + 11) * cell m (fp + 8))
    (_ : cell m (fp + 10) = 1)
    (x0 : cell m (fp + 5) = cell m (fp + 13) + natToF b)
    (x1 : cell m (fp + 15) = cell m (fp + 13) * cell m (fp + 14))
    (x2 : 1 = cell m (fp + 16) + cell m (fp + 15))
    (x3 : 0 = cell m (fp + 16) * cell m (fp + 13))
    (z : cell m (fp + 15) = 0)
    (y2 : cell m (f + 2) = cell m (fp + 2))
    (_ : In m (f + 2))
    (y3 : cell m (f + 3) = cell m (fp + 3))
    (_ : In m (f + 3))
    (y4 : cell m (f + 4) = cell m (fp + 4))
    (_ : In m (f + 4))
    (y5 : cell m (f + 5) = cell m (fp + 6))
    (_ : In m (f + 5))
    (y6 : cell m (f + 6) = cell m (fp + 7))
    (_ : In m (f + 6))
    (batch : MerkleBatch.Spec permute m height b w f) : Spec permute m height a b w fp :=
  ⟨b, Or.inr rfl, by rw [x0, zero_of_test x1 x2 x3 z, zero_add],
    batch_of permute m height w y2 y3 y4 y5 y6 batch⟩

end MerkleHeight

end ZkGuest
