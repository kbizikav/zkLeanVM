module

public import ZkEvm.Walk3
public import ZkEvm.Sorted
public import ZkEvm.MerkleRows

@[expose] public section

/-!
# From packed query indices to the initial frontier

Each row hash pass fills a single column, preserving the node number and every digest
already written. The high bits of a sort key and the digest mask respectively rule out a
sentinel collision and stale bytes after a 30-byte sibling copy.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {m m' m'' : Machine} {first : Word} {stride n j : ℕ}

/-- The active entries are below the free pointer, including on duplicate queries. -/
structure EntrySpace (m : Machine) (first : Word) (stride n : ℕ) : Prop where
  above : 96 ≤ first.toNat
  fits : first.toNat + stride * n ≤ free m
  bounded : free m + 96 < 2 ^ 256
  indices : ∀ k, k < n → (m.load (slotAt first stride k)).toNat < 2 ^ 240

theorem SortedRows.entrySpace {indices rows height unique rb rs : Word}
    (hs : SortedRows m m' indices rows height first unique rb rs stride) (size : stride ≤ 128) :
    EntrySpace m' first stride unique.toNat := by
  have := hs.memory
  have := hs.count
  have := hs.start
  have := hs.after
  have := Nat.mul_le_mul_left stride hs.positions.bound
  have := Nat.mul_le_mul_right (m.load indices).toNat size
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro k hk
  obtain ⟨t, ht, e⟩ := hs.positions.source k hk
  rw [e]
  exact lt_of_lt_of_le (hs.valid t ht) (Nat.pow_le_pow_right (by decide) hs.heightBound)

/-- A digest column for the rows starting at a calldata address. -/
def rowDigest (cd : Array UInt8) (row width : Word) (k : ℕ) : Word :=
  leafW (readBytes cd (row.toNat + 4 * width.toNat * k) (4 * width.toNat))

/-- Placing one digest at offset `j` leaves the earlier fields in each entry intact. -/
structure HashColumn (m m' : Machine) (first : Word) (stride n j : ℕ) (d : ℕ → Word) : Prop where
  value : ∀ k, k < n → m'.load (slotAt first stride k + BitVec.ofNat 256 j) = d k
  padded : ∀ k, k < n → Low0 (d k)
  earlier : ∀ k, k < n → ∀ i, i + 32 ≤ j →
    m'.load (slotAt first stride k + BitVec.ofNat 256 i) =
      m.load (slotAt first stride k + BitVec.ofNat 256 i)
  below : ∀ b, b < first.toNat → m'.byte b = m.byte b

private theorem EntrySpace.out (hs : EntrySpace m first stride n) (hj : j + 32 ≤ stride)
    (hstride : stride ≤ 128) :
    (first + BitVec.ofNat 256 j).toNat = first.toNat + j ∧
    (first + BitVec.ofNat 256 j).toNat + stride * n < 2 ^ 256 ∧
    ∀ k, k < n → (first + BitVec.ofNat 256 j).toNat + stride * k + 32 ≤ free m := by
  have := hs.fits
  have := hs.bounded
  rw [toNat_addLit (by omega)]
  refine ⟨rfl, by omega, fun k hk => ?_⟩
  have := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hk)
  rw [Nat.mul_succ] at this
  omega

theorem EntrySpace.column {cd : Array UInt8} {row width : Word}
    (hs : EntrySpace m first stride n) (hj : j + 32 ≤ stride) (hstride : stride ≤ 128)
    (hv : ∀ k, k < n → m'.load (first + BitVec.ofNat 256 j + BitVec.ofNat 256 (stride * k)) =
      rowDigest cd row width k)
    (hf : HFrame m m' (m.load 64#256) (first + BitVec.ofNat 256 j) width.toNat stride n) :
    HashColumn m m' first stride n j (rowDigest cd row width) := by
  obtain ⟨eo, -, _⟩ := hs.out hj hstride
  have := hs.fits
  have := hs.bounded
  have ep : (m.load 64#256).toNat = free m := rfl
  refine ⟨?_, fun _ _ => low0_dmask _, ?_, ?_⟩
  · intro k hk
    rw [slotAt, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 256 (stride * k)),
      ← BitVec.add_assoc, hv k hk]
  · intro k hk i hi
    have nk := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at nk
    have ns := slotAt_toNat (p := first) (s := stride) (k := k) (by omega)
    have ni : (slotAt first stride k + BitVec.ofNat 256 i).toNat =
        first.toNat + stride * k + i := by rw [toNat_addLit (by omega), ns]
    refine Machine.load_congr fun b hb => hf _ (Or.inl (by omega)) ?_
    intro t _
    by_cases ht : t < k
    · have := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at this
      omega
    · have := Nat.mul_le_mul_left stride (Nat.le_of_not_lt ht)
      omega
  · intro b hb
    exact hf b (Or.inl (by omega)) fun k _ => Or.inl (by omega)

variable {R : Array UInt8 → Prop} {env : Env} {row width count : Word}
  {Q : List Word → Machine → Prop}

/-- The single-tree hash pass fills the only digest column. -/
theorem EntrySpace.hashOne_spec (hs : EntrySpace m first 64 count.toNat)
    (hc : row.toNat + 4 * width.toNat * count.toNat < 2 ^ 256)
    (hw : free m + 1 + 4 * width.toNat ≤ 2 ^ 32)
    (h : ∀ M bad, (bad = 0#256 → ∀ k, k < count.toNat →
        rowOk env.calldata (row.toNat + 4 * width.toNat * k) width.toNat) →
      HashColumn m M first 64 count.toNat 32 (rowDigest env.calldata row width) → Q [bad] M) :
    SCall R env usr_hashRows_40804 [row, width, first + 32#256, count] m Q := by
  obtain ⟨-, ho, sep⟩ := hs.out (j := 32) (by decide) (by decide)
  refine usr_hashRows_40804_spec rfl ho hc hw (fun k hk => Or.inr (sep k hk)) ?_
  exact fun M bad ok hv hf => h M bad ok (hs.column (by decide) (by decide) hv hf)

/-- The same code fills each of the three columns, at offsets 32, 64 and 96. -/
theorem EntrySpace.hashThree_spec (hs : EntrySpace m first 128 count.toNat)
    (hj : j + 32 ≤ 128)
    (hc : row.toNat + 4 * width.toNat * count.toNat < 2 ^ 256)
    (hw : free m + 1 + 4 * width.toNat ≤ 2 ^ 32)
    (h : ∀ M bad, (bad = 0#256 → ∀ k, k < count.toNat →
        rowOk env.calldata (row.toNat + 4 * width.toNat * k) width.toNat) →
      HashColumn m M first 128 count.toNat j (rowDigest env.calldata row width) → Q [bad] M) :
    SCall R env usr_hashRows [row, width, first + BitVec.ofNat 256 j, count] m Q := by
  obtain ⟨-, ho, sep⟩ := hs.out hj (by decide)
  refine usr_hashRows_spec rfl ho hc hw (fun k hk => Or.inr (sep k hk)) ?_
  exact fun M bad ok hv hf => h M bad ok (hs.column hj (by decide) hv hf)

variable {d d0 d1 d2 : ℕ → Word}

theorem HashColumn.index (hc : HashColumn m m' first stride n j d) (hj : 32 ≤ j)
    (k : ℕ) (hk : k < n) : m'.load (slotAt first stride k) = m.load (slotAt first stride k) := by
  simpa using hc.earlier k hk 0 hj

theorem HashColumn.load (hc : HashColumn m m' first stride n j d) {q : Word}
    (hq : q.toNat + 32 ≤ first.toNat) : m'.load q = m.load q :=
  Machine.load_congr fun b hb => hc.below _ (by omega)

theorem HashColumn.space (hc : HashColumn m m' first stride n j d) (hj : 32 ≤ j)
    (hs : EntrySpace m first stride n) : EntrySpace m' first stride n := by
  have ef : free m' = free m := congrArg BitVec.toNat (hc.load hs.above)
  refine ⟨hs.above, ef.symm ▸ hs.fits, by rw [ef]; exact hs.bounded, ?_⟩
  intro k hk
  rw [hc.index hj k hk]
  exact hs.indices k hk

/-- Logical leaves retain the node number from the original query buffer. -/
def indexedLeaves {D : Type} (m : Machine) (first : Word) (stride n : ℕ) (digest : ℕ → D) :
    List (Word × D) :=
  List.ofFn fun k : Fin n => (m.load (slotAt first stride k.val), digest k.val)

theorem indexedLeaves_length {D : Type} (digest : ℕ → D) :
    (indexedLeaves m first stride n digest).length = n := List.length_ofFn

theorem indexedLeaves_get {D : Type} [Inhabited D] (digest : ℕ → D) (k : ℕ) (hk : k < n) :
    (indexedLeaves m first stride n digest).getD k (0, default) =
      (m.load (slotAt first stride k), digest k) := by
  rw [List.getD_eq_getElem _ _ (by rw [indexedLeaves_length]; exact hk)]
  simp [indexedLeaves]

/-- Everything the walk needs from sorting and hashing. The caller's final store to the
hash buffer supplies the stronger 32-bit memory bound on non-reverting executions. -/
structure WalkInput {D : Type} [Inhabited D] (P : Machine → Word → Word × D → Prop)
    (stride : ℕ) (m : Machine) (first : Word) (fr : List (Word × D)) : Prop where
  front : Frontier P stride m first fr
  fits : first.toNat + stride * fr.length ≤ free m
  bounded : free m + 96 < 2 ^ 256

theorem EntrySpace.front (hs : EntrySpace m first 64 n)
    (hc : HashColumn m m' first 64 n 32 d) :
    WalkInput AtNode 64 m' first (indexedLeaves m first 64 n d) := by
  have endSpace := hc.space (by decide) hs
  refine ⟨?_, by rw [indexedLeaves_length]; exact endSpace.fits, endSpace.bounded⟩
  intro k hk
  rw [indexedLeaves_length] at hk
  rw [indexedLeaves_get d k hk]
  exact ⟨hc.index (by decide) k hk, hc.value k hk, hs.indices k hk, hc.padded k hk⟩

theorem EntrySpace.front3 {M : Machine} (hs : EntrySpace m first 128 n)
    (h0 : HashColumn m m' first 128 n 32 d0)
    (h1 : HashColumn m' m'' first 128 n 64 d1)
    (h2 : HashColumn m'' M first 128 n 96 d2) :
    WalkInput At3 128 M first (indexedLeaves m first 128 n (fun k => (d0 k, d1 k, d2 k))) := by
  have endSpace := h2.space (by decide) (h1.space (by decide) (h0.space (by decide) hs))
  refine ⟨?_, by rw [indexedLeaves_length]; exact endSpace.fits, endSpace.bounded⟩
  intro k hk
  rw [indexedLeaves_length] at hk
  rw [indexedLeaves_get _ k hk]
  refine ⟨?_, ?_, ?_, h2.value k hk, hs.indices k hk,
    h0.padded k hk, h1.padded k hk, h2.padded k hk⟩
  · rw [h2.index (by decide) k hk, h1.index (by decide) k hk, h0.index (by decide) k hk]
  · rw [h2.earlier k hk 32 (by decide), h1.earlier k hk 32 (by decide), h0.value k hk]
  · rw [h2.earlier k hk 64 (by decide), h1.value k hk]

/-- A common root result projects to a singleton root for each column, with the same
initial node numbers. -/
theorem levels3_root_proj {sib : Word → D3} {d : ℕ → D3} {root : D3} {cur : Word} {height : ℕ}
    (π : D3 → Word) (hπ : ∀ i x y, π (par3 i x y) = parentW i (π x) (π y))
    (he : (levels3 sib height (indexedLeaves m first 128 n d, cur)).1 = [(0#256, root)]) :
    (levels (fun c => π (sib c)) height
      (indexedLeaves m first 128 n (fun k => π (d k)), cur)).1 = [(0#256, π root)] := by
  have em : indexedLeaves m first 128 n (fun k => π (d k)) =
      (indexedLeaves m first 128 n d).map fun x => (x.1, π x.2) := by
    simp [indexedLeaves, List.map_ofFn, Function.comp_def]
  rw [em, levels3_proj sib π hπ, he]
  rfl

/-- If a checked column reduces to the expected root alone, the recorded row for every
original query has a path accepted by the Lean verifier, including duplicate queries. -/
theorem SortedRows.queryPath {indices rows height unique rb rs cur root : Word}
    {sib : Word → Word} {cd : Array UInt8}
    (hs : SortedRows m m' indices rows height first unique rb rs stride)
    (ok : ∀ k, k < unique.toNat → rowOk cd (row.toNat + 4 * width.toNat * k) width.toNat)
    (hsib : ∀ c, Low0 (sib c)) (hroot : Low0 root)
    (he : (levels sib height.toNat
      (indexedLeaves m' first stride unique.toNat (rowDigest cd row width), cur)).1 = [(0#256, root)])
    (t : ℕ) (ht : t < (m.load indices).toNat) :
    ∃ k, k < unique.toNat ∧ m'.load (slotAt (rows + 32#256) 32 t) = rowAt rb rs k ∧
      ∃ (leaf : List F) (path : List Word), leaf.length = width.toNat ∧
        leaf.flatMap beBytes = readBytes cd (row.toNat + 4 * width.toNat * k) (4 * width.toNat) ∧
        ∀ s : KState, runK (verifyPath khash (limbs root) height.toNat (queryIndex m indices t).toNat
          ⟨leaf, path.map limbs⟩) s = some ((), s) := by
  obtain ⟨k, hk, er, eq⟩ := hs.positions.lookup t ht
  obtain ⟨leaf, hl, bytes⟩ := rowOk_scalars _ _ _ (ok k hk)
  have result := levels_opens sib hsib root _ _ _ (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact low0_dmask _) he (queryIndex m indices t, rowDigest cd row width k)
    (List.mem_ofFn.mpr ⟨⟨k, hk⟩, Prod.ext eq rfl⟩)
  obtain ⟨hi, path, len, hp, hc⟩ := result
  refine ⟨k, hk, er, leaf, path, hl, bytes, runK_verifyPath hroot hp len hi ?_⟩
  rw [bytes]
  exact hc

end ZkEvm
