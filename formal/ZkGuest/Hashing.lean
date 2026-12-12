module

public import ZkGuest.Loop

@[expose] public section

/-!
# The hash of a slice whose length is the caller's

`slice_hash_range` (hashing.py): the sponge over the chunks of a slice, the count of chunks a
value the caller gives. What its loop and it leave, from the facts their instructions leave:
the lemmas the generated proofs end with (`tools/gen_guest.py`, `fn` and `loop`).
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

/-- The state a slice's hash starts from (`build_iv`): its length, and zeros. -/
theorem iv_eq (m : Memory) {fp : F} (x0 : cell m (fp + 5) = 8 * cell m (fp + 3))
    (x1 : cell m (fp + 6) = fp + 7) (x2 : cell m (fp + 7) = cell m (fp + 5))
    (x3 : 0 = cell m (fp + 8)) (x4 : 0 = cell m (fp + 9)) (x5 : 0 = cell m (fp + 10))
    (x6 : 0 = cell m (fp + 11)) (x7 : 0 = cell m (fp + 12)) (x8 : 0 = cell m (fp + 13))
    (x9 : 0 = cell m (fp + 14)) :
    cells m (cell m (fp + 6)) 8 = 8 * cell m (fp + 3) :: List.replicate 7 0 := by
  rw [x1, cells_eight]
  simp only [guest_code]
  rw [x2, x0, ← x3, ← x4, ← x5, ← x6, ← x7, ← x8, ← x9]
  rfl

namespace SliceHashRange

namespace Loop

/-- **A turn** (`for j in range(1, num_chunks - 1)`): the state after chunk `j - 1` and chunk
`j`, into the state after it. The frame has `j` at 2, the data at 3, the states at 5 and the
end at 6; the next turn's is at 18. -/
def Body (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  Pos permute m (cell m (fp + 5) + 8 * (cell m (fp + 2) - 1))
      (cell m (fp + 3) + 8 * cell m (fp + 2)) (cell m (fp + 5) + 8 * cell m (fp + 2))
      true none true
    ∧ cell m (cell m (fp + 18) + 2) = cell m (fp + 2) + 1
    ∧ cell m (cell m (fp + 18) + 3) = cell m (fp + 3)
    ∧ cell m (cell m (fp + 18) + 5) = cell m (fp + 5)
    ∧ cell m (cell m (fp + 18) + 6) = cell m (fp + 6)

/-- The loop leaves at the end. -/
def Exit (_ : List F → List F) (m : Memory) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 6)

/-- **What the loop leaves**: some count of turns from the first chunk to the end, each chunk
absorbed into the state before it. -/
def Spec (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  ∃ k, cell m (fp + 6) = cell m (fp + 2) + natToF k ∧ ∀ j < k,
    Pos permute m (cell m (fp + 5) + 8 * (cell m (fp + 2) + natToF j - 1))
      (cell m (fp + 3) + 8 * (cell m (fp + 2) + natToF j))
      (cell m (fp + 5) + 8 * (cell m (fp + 2) + natToF j)) true none true

variable (permute : List F → List F) (m : Memory) {fp : F}

theorem exit_z (h0 : cell m (fp + 2) = cell m (fp + 7) + cell m (fp + 6))
    (h1 : cell m (fp + 9) = cell m (fp + 7) * cell m (fp + 8))
    (h2 : 1 = cell m (fp + 10) + cell m (fp + 9)) (h3 : 0 = cell m (fp + 10) * cell m (fp + 7))
    (hz : cell m (fp + 9) = 0) : Exit permute m fp :=
  eq_of_test h0 h1 h2 h3 hz

theorem body_o (_ : cell m (fp + 2) = cell m (fp + 7) + cell m (fp + 6))
    (_ : cell m (fp + 9) = cell m (fp + 7) * cell m (fp + 8))
    (_ : 1 = cell m (fp + 10) + cell m (fp + 9)) (_ : 0 = cell m (fp + 10) * cell m (fp + 7))
    (_ : cell m (fp + 9) = 1)
    (x0 : cell m (fp + 2) = cell m (fp + 11) + 1) (x1 : cell m (fp + 12) = 8 * cell m (fp + 11))
    (x2 : cell m (fp + 13) = cell m (fp + 5) + cell m (fp + 12))
    (x3 : cell m (fp + 14) = 8 * cell m (fp + 2))
    (x4 : cell m (fp + 15) = cell m (fp + 3) + cell m (fp + 14))
    (x5 : cell m (fp + 16) = cell m (fp + 5) + cell m (fp + 14))
    (x6 : Pos permute m (cell m (fp + 13)) (cell m (fp + 15)) (cell m (fp + 16)) true none true)
    (x7 : cell m (fp + 17) = cell m (fp + 2) + 1)
    (x8 : cell m (cell m (fp + 18) + 2) = cell m (fp + 17))
    (x9 : cell m (cell m (fp + 18) + 3) = cell m (fp + 3))
    (_ : cell m (cell m (fp + 18) + 4) = cell m (fp + 4))
    (x11 : cell m (cell m (fp + 18) + 5) = cell m (fp + 5))
    (x12 : cell m (cell m (fp + 18) + 6) = cell m (fp + 6)) : Body permute m fp := by
  rw [x2, x1, x4, x5, x3, eq_sub_of_add_eq x0.symm] at x6
  exact ⟨x6, x8.trans x7, x9, x11, x12⟩

theorem spec (h : ∃ k, (∀ j < k, Body permute m ((fun fp => cell m (fp + 18))^[j] fp))
    ∧ Exit permute m ((fun fp => cell m (fp + 18))^[k] fp)) : Spec permute m fp := by
  obtain ⟨k, fr, h0, nx, hb, he⟩ := frames h
  subst h0
  have nx : ∀ j, cell m (fr j + 18) = fr (j + 1) := nx
  have h2 : ∀ j ≤ k, cell m (fr j + 2) = cell m (fr 0 + 2) + natToF j :=
    iter_count (f := fun j => cell m (fr j + 2)) fun j hj => by
      show cell m (fr (j + 1) + 2) = cell m (fr j + 2) + 1
      rw [← nx]
      exact (hb j hj).2.1
  have h3 : ∀ j ≤ k, cell m (fr j + 3) = cell m (fr 0 + 3) :=
    iter_const (f := fun j => cell m (fr j + 3)) fun j hj => by
      show cell m (fr (j + 1) + 3) = cell m (fr j + 3)
      rw [← nx]
      exact (hb j hj).2.2.1
  have h5 : ∀ j ≤ k, cell m (fr j + 5) = cell m (fr 0 + 5) :=
    iter_const (f := fun j => cell m (fr j + 5)) fun j hj => by
      show cell m (fr (j + 1) + 5) = cell m (fr j + 5)
      rw [← nx]
      exact (hb j hj).2.2.2.1
  have h6 : ∀ j ≤ k, cell m (fr j + 6) = cell m (fr 0 + 6) :=
    iter_const (f := fun j => cell m (fr j + 6)) fun j hj => by
      show cell m (fr (j + 1) + 6) = cell m (fr j + 6)
      rw [← nx]
      exact (hb j hj).2.2.2.2
  refine ⟨k, ?_, fun j hj => ?_⟩
  · rw [← h6 k le_rfl, ← h2 k le_rfl]
    exact he.symm
  · have h := (hb j hj).1
    rw [h2 j hj.le, h3 j hj.le, h5 j hj.le] at h
    exact h

end Loop

/-- **What `slice_hash_range` leaves**: the count of chunks is two and some more, no more than
the memory has cells, and the eight cells where the digest was asked are the sponge's digest
of the chunks, from the state that says how long the slice is. -/
def Spec (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  ∃ k, cell m (fp + 3) = natToF k + 2 ∧ k ≤ m.size ∧ cells m (cell m (fp + 4)) 8
    = sliceHash permute (k + 1) (8 * cell m (fp + 3) :: List.replicate 7 0)
      (cells m (cell m (fp + 2)) (8 + (8 * k + 8)))

variable (permute : List F → List F) (m : Memory) {fp : F}

theorem of (hm : m.size ≤ 2 ^ 26) (h32 : ef m 32 = 1)
    (x0 : cell m (fp + 5) = 8 * cell m (fp + 3)) (x1 : cell m (fp + 6) = fp + 7)
    (x2 : cell m (fp + 7) = cell m (fp + 5)) (x3 : 0 = cell m (fp + 8))
    (x4 : 0 = cell m (fp + 9)) (x5 : 0 = cell m (fp + 10)) (x6 : 0 = cell m (fp + 11))
    (x7 : 0 = cell m (fp + 12)) (x8 : 0 = cell m (fp + 13)) (x9 : 0 = cell m (fp + 14))
    (x10 : cell m (fp + 3) = cell m (fp + 15) + 1)
    (x11 : cell m (fp + 16) = 8 * cell m (fp + 15))
    (p0 : Pos permute m (cell m (fp + 6)) (cell m (fp + 2)) (cell m (fp + 17)) true none true)
    (a2 : cell m (cell m (fp + 18) + 2) = 1)
    (a3 : cell m (cell m (fp + 18) + 3) = cell m (fp + 2))
    (_ : cell m (cell m (fp + 18) + 4) = cell m (fp + 3))
    (a5 : cell m (cell m (fp + 18) + 5) = cell m (fp + 17))
    (a6 : cell m (cell m (fp + 18) + 6) = cell m (fp + 15))
    (lp : Loop.Spec permute m (cell m (fp + 18)))
    (y0 : cell m (fp + 3) = cell m (fp + 20) + 2) (y1 : cell m (fp + 21) = 8 * cell m (fp + 20))
    (y2 : cell m (fp + 19) = cell m (fp + 17) + cell m (fp + 21))
    (y3 : cell m (fp + 22) = cell m (fp + 2) + cell m (fp + 16))
    (y4 : cell m (fp + 23) = fp + 24)
    (p1 : Pos permute m (cell m (fp + 19)) (cell m (fp + 22)) (fp + 24) false none true)
    (y6 : cell m (fp + 40) = cell m (fp + 23) + 8)
    (y7 : ef m (cell m (fp + 4)) = ef m (cell m (fp + 40)) * ef m 32)
    (y8 : cell m (fp + 41) = cell m (fp + 40) + 3) (y9 : cell m (fp + 42) = cell m (fp + 4) + 3)
    (y10 : ef m (cell m (fp + 42)) = ef m (cell m (fp + 41)) * ef m 32) : Spec permute m fp := by
  obtain ⟨k, hend, hpos⟩ := lp
  rw [a6, a2] at hend
  simp only [a2, a3, a5] at hpos
  have hnc : cell m (fp + 3) = natToF k + 2 := by
    rw [x10, hend, add_comm 1, add_assoc]
    rfl
  have h20 : cell m (fp + 20) = natToF k := by
    have h := y0
    rw [hnc] at h
    exact (add_right_cancel h).symm
  have c8 : ∀ j : ℕ, natToF (8 * j) = 8 * natToF j := fun j => by
    rw [natToF_eq, natToF_eq, Nat.cast_mul]
    rfl
  refine ⟨k, hnc, ?_, ?_⟩
  · refine count_le (a := cell m (fp + 17) + 8) (c := 8) (by decide)
      (lt_of_le_of_lt hm (by decide)) fun j hj => ?_
    have h := (hpos j hj).2.2.2.1 0 (by decide)
    rw [natToF_zero, add_zero, show cell m (fp + 17) + 8 * (1 + natToF j)
      = cell m (fp + 17) + 8 + 8 * natToF j from by ring] at h
    exact h
  · have iv := iv_eq m x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    have copy : cells m (cell m (fp + 4)) 8 = cells m (fp + 24 + 8) 8 :=
      cells_eight_of_ef m (c' := cell m (fp + 42)) (a' := cell m (fp + 41)) y9
        (by rw [y8, y6, y4]) (by rw [y7, h32, mul_one, y6, y4]) (by rw [y10, h32, mul_one])
    rw [copy, sliceHash, cells_add m _ 8 (8 * k + 8), take_cells_append, drop_cells_append,
      ← iv, ← pos_half permute m p0]
    refine (sliceHash_pos permute m k (cell m (fp + 17)) (cell m (fp + 2) + natToF 8) (fp + 24)
      (fun j hj => ?_) ?_).symm
    · have h := hpos j hj
      rw [show cell m (fp + 17) + 8 * (1 + natToF j - 1) = cell m (fp + 17) + 8 * natToF j
          from by ring,
        show cell m (fp + 2) + 8 * (1 + natToF j)
          = cell m (fp + 2) + 8 + 8 * natToF j from by ring,
        show cell m (fp + 17) + 8 * (1 + natToF j)
          = cell m (fp + 17) + 8 * (natToF j + 1) from by ring] at h
      rw [c8, c8, show natToF 8 = (8 : F) from rfl, ← natToF_succ j]
      exact h
    · rw [y2, y1, h20, y3, x11, hend] at p1
      rw [c8, show natToF 8 = (8 : F) from rfl, show cell m (fp + 2) + 8 + 8 * natToF k
        = cell m (fp + 2) + 8 * (1 + natToF k) from by ring]
      exact p1

end SliceHashRange

namespace SliceHashRuntime

namespace Loop

/-- **A turn** (`for c in range(0, n_chunks_outer)`): sixty-four chunks absorbed, from where the
carried pointers say, and the pointers after them carried on. The frame has the turn at 2, the
carried pointers at 3 and the end at 4; the next turn's is at 143. -/
def Body (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  In m (cell m (fp + 3) + 2 * cell m (fp + 2))
    ∧ HalfAbsorbed permute m 64 (cell m (cell m (fp + 3) + 2 * cell m (fp + 2)))
      (cell m (cell m (fp + 3) + 2 * cell m (fp + 2) + 1))
      (cell m (cell m (fp + 3) + 2 * cell m (fp + 2) + 2))
    ∧ cell m (cell m (fp + 3) + 2 * cell m (fp + 2) + 3)
      = cell m (cell m (fp + 3) + 2 * cell m (fp + 2) + 1) + 512
    ∧ cell m (cell m (fp + 143) + 2) = cell m (fp + 2) + 1
    ∧ cell m (cell m (fp + 143) + 3) = cell m (fp + 3)
    ∧ cell m (cell m (fp + 143) + 4) = cell m (fp + 4)

/-- The loop leaves at the end. -/
def Exit (_ : List F → List F) (m : Memory) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 4)

/-- **What the loop leaves**: some count of turns to the end, each of sixty-four chunks. -/
def Spec (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  ∃ k, cell m (fp + 4) = cell m (fp + 2) + natToF k ∧ ∀ j < k,
    In m (cell m (fp + 3) + 2 * (cell m (fp + 2) + natToF j))
      ∧ HalfAbsorbed permute m 64 (cell m (cell m (fp + 3) + 2 * (cell m (fp + 2) + natToF j)))
        (cell m (cell m (fp + 3) + 2 * (cell m (fp + 2) + natToF j) + 1))
        (cell m (cell m (fp + 3) + 2 * (cell m (fp + 2) + natToF j) + 2))
      ∧ cell m (cell m (fp + 3) + 2 * (cell m (fp + 2) + natToF j) + 3)
        = cell m (cell m (fp + 3) + 2 * (cell m (fp + 2) + natToF j) + 1) + 512

variable (permute : List F → List F) (m : Memory) {fp : F}

theorem exit_z
    (c0x0 : cell m (fp + 2) = cell m (fp + 5) + cell m (fp + 4))
    (c0x1 : cell m (fp + 7) = cell m (fp + 5) * cell m (fp + 6))
    (c0x2 : 1 = cell m (fp + 8) + cell m (fp + 7))
    (c0x3 : 0 = cell m (fp + 8) * cell m (fp + 5))
    (cz : cell m (fp + 7) = 0) : Exit permute m fp :=
  eq_of_test c0x0 c0x1 c0x2 c0x3 cz

theorem body_o
    (_ : cell m (fp + 2) = cell m (fp + 5) + cell m (fp + 4))
    (_ : cell m (fp + 7) = cell m (fp + 5) * cell m (fp + 6))
    (_ : 1 = cell m (fp + 8) + cell m (fp + 7))
    (_ : 0 = cell m (fp + 8) * cell m (fp + 5))
    (_ : cell m (fp + 7) = 1)
    (co0x0 : cell m (fp + 9) = 2 * cell m (fp + 2))
    (co0x1 : cell m (fp + 10) = cell m (fp + 3) + cell m (fp + 9))
    (co0x2 : cell m (cell m (fp + 10)) = cell m (fp + 11))
    (co0x2m : In m (cell m (fp + 10)))
    (co0x3 : cell m (cell m (fp + 10) + 1) = cell m (fp + 12))
    (_ : In m (cell m (fp + 10) + 1))
    (ha : HalfAbsorbed permute m 64 (cell m (fp + 11)) (cell m (fp + 12)) (cell m (fp + 139)))
    (e138 : cell m (fp + 138) = cell m (fp + 12) + 504)
    (co16x3 : cell m (fp + 140) = cell m (fp + 139))
    (co16x4 : cell m (fp + 141) = cell m (fp + 138) + 8)
    (co16x5 : cell m (cell m (fp + 10) + 2) = cell m (fp + 140))
    (_ : In m (cell m (fp + 10) + 2))
    (co16x6 : cell m (cell m (fp + 10) + 3) = cell m (fp + 141))
    (_ : In m (cell m (fp + 10) + 3))
    (co16x7 : cell m (fp + 142) = cell m (fp + 2) + 1)
    (co16x10 : cell m (cell m (fp + 143) + 2) = cell m (fp + 142))
    (_ : In m (cell m (fp + 143) + 2))
    (co16x11 : cell m (cell m (fp + 143) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 143) + 3))
    (co17x0 : cell m (cell m (fp + 143) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + 143) + 4)) : Body permute m fp := by
  have h10 : cell m (fp + 10) = cell m (fp + 3) + 2 * cell m (fp + 2) := by rw [co0x1, co0x0]
  have h3 : cell m (cell m (fp + 10) + 3) = cell m (cell m (fp + 10) + 1) + 512 := by
    rw [co16x6, co16x4, e138, co0x3, add_assoc]
    rfl
  rw [← co0x2, ← co0x3, ← co16x3, ← co16x5, h10] at ha
  rw [h10] at h3 co0x2m
  exact ⟨co0x2m, ha, h3, co16x10.trans co16x7, co16x11, co17x0⟩

theorem spec (h : ∃ k, (∀ j < k, Body permute m ((fun fp => cell m (fp + 143))^[j] fp))
    ∧ Exit permute m ((fun fp => cell m (fp + 143))^[k] fp)) : Spec permute m fp := by
  obtain ⟨k, fr, h0, nx, hb, he⟩ := frames h
  subst h0
  have nx : ∀ j, cell m (fr j + 143) = fr (j + 1) := nx
  have h2 : ∀ j ≤ k, cell m (fr j + 2) = cell m (fr 0 + 2) + natToF j :=
    iter_count (f := fun j => cell m (fr j + 2)) fun j hj => by
      show cell m (fr (j + 1) + 2) = cell m (fr j + 2) + 1
      rw [← nx]
      exact (hb j hj).2.2.2.1
  have h3 : ∀ j ≤ k, cell m (fr j + 3) = cell m (fr 0 + 3) :=
    iter_const (f := fun j => cell m (fr j + 3)) fun j hj => by
      show cell m (fr (j + 1) + 3) = cell m (fr j + 3)
      rw [← nx]
      exact (hb j hj).2.2.2.2.1
  have h4 : ∀ j ≤ k, cell m (fr j + 4) = cell m (fr 0 + 4) :=
    iter_const (f := fun j => cell m (fr j + 4)) fun j hj => by
      show cell m (fr (j + 1) + 4) = cell m (fr j + 4)
      rw [← nx]
      exact (hb j hj).2.2.2.2.2
  refine ⟨k, ?_, fun j hj => ?_⟩
  · rw [← h4 k le_rfl, ← h2 k le_rfl]
    exact he.symm
  · have h := hb j hj
    rw [Body, h2 j hj.le, h3 j hj.le] at h
    exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- The turns' chunks, all together: from the first carried pointers to those after `j` turns. -/
theorem chunks {carry : F} {k : ℕ}
    (h : ∀ j < k, HalfAbsorbed permute m 64 (cell m (carry + 2 * natToF j))
        (cell m (carry + 2 * natToF j + 1)) (cell m (carry + 2 * natToF j + 2))
      ∧ cell m (carry + 2 * natToF j + 3) = cell m (carry + 2 * natToF j + 1) + 512) :
    ∀ j ≤ k, HalfAbsorbed permute m (64 * j) (cell m carry) (cell m (carry + 1))
        (cell m (carry + 2 * natToF j))
      ∧ cell m (carry + 2 * natToF j + 1) = cell m (carry + 1) + natToF (8 * (64 * j))
  | 0, _ => by
    rw [Nat.mul_zero, natToF_zero, mul_zero, add_zero, add_zero]
    exact ⟨HalfAbsorbed.zero permute m _ _, rfl⟩
  | j + 1, hj => by
    obtain ⟨h1, h2⟩ := chunks h j (by omega)
    obtain ⟨h3, h4⟩ := h j (by omega)
    have e : carry + 2 * natToF (j + 1) = carry + 2 * natToF j + 2 := by
      rw [← natToF_succ, mul_add, mul_one, add_assoc]
    rw [h2] at h3
    refine ⟨by rw [e, Nat.mul_add, Nat.mul_one]; exact h1.append permute m h3, ?_⟩
    rw [e, add_assoc _ 2 1, show (2 + 1 : F) = 3 from rfl, h4, h2, add_assoc,
      show 8 * (64 * (j + 1)) = 8 * (64 * j) + 512 by omega, natToF_add]
    rfl

end Loop

/-- **What `slice_hash_runtime` leaves**: the count of chunks is one and some more, fewer than
`2^23`, and where it says are the eight cells of the sponge's digest of the chunks, from the
state that says how long the slice is. -/
def Spec (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  ∃ K, cell m (fp + 3) = natToF K + 1 ∧ K < 2 ^ 23 ∧ cells m (cell m (fp + 4)) 8
    = sliceHash permute K (8 * cell m (fp + 3) :: List.replicate 7 0)
      (cells m (cell m (fp + 2)) (8 * K + 8))

variable (permute : List F → List F) (m : Memory) {fp : F}

theorem of_z
    (_ : m.size ≤ 2 ^ 26)
    (c0x0 : cell m (fp + 5) = 8 * cell m (fp + 3))
    (c0x1 : cell m (fp + 6) = fp + 7)
    (c0x2 : cell m (fp + 7) = cell m (fp + 5))
    (c0x3 : 0 = cell m (fp + 8))
    (c0x4 : 0 = cell m (fp + 9))
    (c0x5 : 0 = cell m (fp + 10))
    (c0x6 : 0 = cell m (fp + 11))
    (c0x7 : 0 = cell m (fp + 12))
    (c0x8 : 0 = cell m (fp + 13))
    (c0x9 : 0 = cell m (fp + 14))
    (c0x10 : cell m (fp + 3) = cell m (fp + 15) + 1)
    (c0x11 : cell m (fp + 17) = cell m (fp + 15) * cell m (fp + 16))
    (c1x0 : 1 = cell m (fp + 18) + cell m (fp + 17))
    (c1x1 : 0 = cell m (fp + 18) * cell m (fp + 15))
    (cz : cell m (fp + 17) = 0)
    (cz0x0 : cell m (fp + 20) = fp + 21)
    (cz0x1 : Pos permute m (cell m (fp + 6)) (cell m (fp + 2)) (fp + 21) false none true)
    (cz0x2 : cell m (fp + 19) = cell m (fp + 20) + 8)
    (cz0x3 : cell m (fp + 19) = cell m (fp + 4)) : Spec permute m fp := by
  have h15 := zero_of_test c0x11 c1x0 c1x1 cz
  refine ⟨0, by rw [c0x10, h15, natToF_zero], by decide, ?_⟩
  rw [← cz0x3, cz0x2, cz0x0, ← iv_eq m c0x0 c0x1 c0x2 c0x3 c0x4 c0x5 c0x6 c0x7 c0x8 c0x9]
  exact (sliceHash_pos permute m 0 (cell m (fp + 6)) (cell m (fp + 2)) (fp + 21)
    (fun j hj => absurd hj (Nat.not_lt_zero j))
    (by rw [Nat.mul_zero, natToF_zero, add_zero, add_zero]; exact cz0x1)).symm

theorem index
    (hm : m.size ≤ 2 ^ 26)
    (_ : cell m (fp + 5) = 8 * cell m (fp + 3))
    (_ : cell m (fp + 6) = fp + 7)
    (_ : cell m (fp + 7) = cell m (fp + 5))
    (_ : 0 = cell m (fp + 8))
    (_ : 0 = cell m (fp + 9))
    (_ : 0 = cell m (fp + 10))
    (_ : 0 = cell m (fp + 11))
    (_ : 0 = cell m (fp + 12))
    (_ : 0 = cell m (fp + 13))
    (_ : 0 = cell m (fp + 14))
    (_ : cell m (fp + 3) = cell m (fp + 15) + 1)
    (_ : cell m (fp + 17) = cell m (fp + 15) * cell m (fp + 16))
    (_ : 1 = cell m (fp + 18) + cell m (fp + 17))
    (_ : 0 = cell m (fp + 18) * cell m (fp + 15))
    (_ : cell m (fp + 17) = 1)
    (_ : cell m (fp + 37) = 8 * cell m (fp + 15))
    (_ : Pos permute m (cell m (fp + 6)) (cell m (fp + 2)) (cell m (fp + 38)) true none true)
    (_ : cell m (fp + 3) = cell m (fp + 39) + 2)
    (co0x3 : 64 = cell m (fp + 42) + 1)
    (_ : cell m (cell m (fp + 41)) = cell m (fp + 43))
    (co0x4m : In m (cell m (fp + 41)))
    (co0x5 : cell m (fp + 42) = cell m (fp + 41) + cell m (fp + 44))
    (_ : cell m (cell m (fp + 44)) = cell m (fp + 45))
    (co0x6m : In m (cell m (fp + 44)))
    (_ : 65536 = cell m (fp + 46) + 1)
    (_ : cell m (cell m (fp + 40)) = cell m (fp + 47))
    (_ : In m (cell m (fp + 40)))
    (_ : cell m (fp + 46) = cell m (fp + 40) + cell m (fp + 48))
    (_ : cell m (cell m (fp + 48)) = cell m (fp + 49))
    (_ : In m (cell m (fp + 48)))
    (_ : cell m (fp + 50) = 64 * cell m (fp + 40))
    (_ : cell m (fp + 51) = cell m (fp + 50) + cell m (fp + 41))
    (_ : cell m (fp + 39) = cell m (fp + 51))
    (_ : cell m (fp + 52) = cell m (fp + 40) + 1)
    (_ : cell m (fp + 53) = 2 * cell m (fp + 52))
    (_ : cell m (cell m (fp + 54)) = cell m (fp + 38))
    (_ : In m (cell m (fp + 54)))
    (_ : cell m (fp + 55) = cell m (fp + 2) + 8)
    (_ : cell m (cell m (fp + 54) + 1) = cell m (fp + 55))
    (_ : In m (cell m (fp + 54) + 1))
    (_ : cell m (cell m (fp + 56) + 2) = 0)
    (_ : In m (cell m (fp + 56) + 2))
    (_ : cell m (cell m (fp + 56) + 3) = cell m (fp + 54))
    (_ : In m (cell m (fp + 56) + 3))
    (_ : cell m (cell m (fp + 56) + 4) = cell m (fp + 40))
    (_ : In m (cell m (fp + 56) + 4))
    (_ : Loop.Spec permute m (cell m (fp + 56)))
    (_ : cell m (fp + 57) = 2 * cell m (fp + 40))
    (_ : cell m (fp + 59) = cell m (fp + 54) + cell m (fp + 57))
    (_ : cell m (cell m (fp + 59)) = cell m (fp + 58))
    (_ : In m (cell m (fp + 59)))
    (_ : cell m (cell m (fp + 59) + 1) = cell m (fp + 60))
    (_ : In m (cell m (fp + 59) + 1))
    (_ : cell m (fp + 63) = 5 * cell m (fp + 41)) :
    ∃ k, k < 64 ∧ cell m (fp + 41) = natToF k :=
  ⟨_, lt_of_in m hm co0x4m co0x6m co0x5 co0x3 (by decide), (natToF_val_self _).symm⟩

theorem of_o
    (hm : m.size ≤ 2 ^ 26)
    (c0x0 : cell m (fp + 5) = 8 * cell m (fp + 3))
    (c0x1 : cell m (fp + 6) = fp + 7)
    (c0x2 : cell m (fp + 7) = cell m (fp + 5))
    (c0x3 : 0 = cell m (fp + 8))
    (c0x4 : 0 = cell m (fp + 9))
    (c0x5 : 0 = cell m (fp + 10))
    (c0x6 : 0 = cell m (fp + 11))
    (c0x7 : 0 = cell m (fp + 12))
    (c0x8 : 0 = cell m (fp + 13))
    (c0x9 : 0 = cell m (fp + 14))
    (c0x10 : cell m (fp + 3) = cell m (fp + 15) + 1)
    (_ : cell m (fp + 17) = cell m (fp + 15) * cell m (fp + 16))
    (_ : 1 = cell m (fp + 18) + cell m (fp + 17))
    (_ : 0 = cell m (fp + 18) * cell m (fp + 15))
    (_ : cell m (fp + 17) = 1)
    (co0x0 : cell m (fp + 37) = 8 * cell m (fp + 15))
    (co0x1 : Pos permute m (cell m (fp + 6)) (cell m (fp + 2)) (cell m (fp + 38)) true none true)
    (co0x2 : cell m (fp + 3) = cell m (fp + 39) + 2)
    (_ : 64 = cell m (fp + 42) + 1)
    (_ : cell m (cell m (fp + 41)) = cell m (fp + 43))
    (_ : In m (cell m (fp + 41)))
    (_ : cell m (fp + 42) = cell m (fp + 41) + cell m (fp + 44))
    (_ : cell m (cell m (fp + 44)) = cell m (fp + 45))
    (_ : In m (cell m (fp + 44)))
    (co0x7 : 65536 = cell m (fp + 46) + 1)
    (_ : cell m (cell m (fp + 40)) = cell m (fp + 47))
    (co0x8m : In m (cell m (fp + 40)))
    (co0x9 : cell m (fp + 46) = cell m (fp + 40) + cell m (fp + 48))
    (_ : cell m (cell m (fp + 48)) = cell m (fp + 49))
    (co0x10m : In m (cell m (fp + 48)))
    (co1x0 : cell m (fp + 50) = 64 * cell m (fp + 40))
    (co1x1 : cell m (fp + 51) = cell m (fp + 50) + cell m (fp + 41))
    (co1x2 : cell m (fp + 39) = cell m (fp + 51))
    (_ : cell m (fp + 52) = cell m (fp + 40) + 1)
    (_ : cell m (fp + 53) = 2 * cell m (fp + 52))
    (co1x5 : cell m (cell m (fp + 54)) = cell m (fp + 38))
    (_ : In m (cell m (fp + 54)))
    (co1x6 : cell m (fp + 55) = cell m (fp + 2) + 8)
    (co1x7 : cell m (cell m (fp + 54) + 1) = cell m (fp + 55))
    (_ : In m (cell m (fp + 54) + 1))
    (co1x10 : cell m (cell m (fp + 56) + 2) = 0)
    (_ : In m (cell m (fp + 56) + 2))
    (co1x11 : cell m (cell m (fp + 56) + 3) = cell m (fp + 54))
    (_ : In m (cell m (fp + 56) + 3))
    (co2x0 : cell m (cell m (fp + 56) + 4) = cell m (fp + 40))
    (_ : In m (cell m (fp + 56) + 4))
    (co2k : Loop.Spec permute m (cell m (fp + 56)))
    (co3x0 : cell m (fp + 57) = 2 * cell m (fp + 40))
    (co3x1 : cell m (fp + 59) = cell m (fp + 54) + cell m (fp + 57))
    (co3x2 : cell m (cell m (fp + 59)) = cell m (fp + 58))
    (_ : In m (cell m (fp + 59)))
    (co3x3 : cell m (cell m (fp + 59) + 1) = cell m (fp + 60))
    (_ : In m (cell m (fp + 59) + 1))
    (_ : cell m (fp + 63) = 5 * cell m (fp + 41))
    (r : ℕ)
    (hr : r < 64)
    (ha : cell m (fp + 41) = natToF r)
    (ht : HalfAbsorbed permute m r (cell m (fp + 58)) (cell m (fp + 60)) (cell m (fp + 61)))
    (u0 : cell m (fp + 66) = cell m (fp + 2) + cell m (fp + 37))
    (u1 : cell m (fp + 67) = fp + 68)
    (p1 : Pos permute m (cell m (fp + 61)) (cell m (fp + 66)) (fp + 68) false none true)
    (u3 : cell m (fp + 65) = cell m (fp + 67) + 8)
    (u4 : cell m (fp + 65) = cell m (fp + 4)) : Spec permute m fp := by
  obtain ⟨k, hend, hl⟩ := co2k
  rw [co2x0, co1x10, zero_add] at hend
  simp only [co1x10, co1x11, zero_add] at hl
  have hk : k ≤ m.size := count_le (a := cell m (fp + 54)) (c := 2) (by decide)
    (lt_of_le_of_lt hm (by decide)) fun j hj => (hl j hj).1
  have hq : (cell m (fp + 40)).val < 65536 :=
    lt_of_in m hm co0x8m co0x10m co0x9 co0x7 (by decide)
  have hkq : k = (cell m (fp + 40)).val :=
    natToF_inj (lt_of_le_of_lt (hk.trans hm) (by decide)) (cell m (fp + 40)).isLt
      (hend.symm.trans (natToF_val_self _).symm)
  obtain ⟨c1, c2⟩ := Loop.chunks permute m (fun j hj => (hl j hj).2) k le_rfl
  have e59 : cell m (fp + 59) = cell m (fp + 54) + 2 * natToF k := by rw [co3x1, co3x0, hend]
  rw [e59] at co3x2 co3x3
  rw [← co3x2, ← co3x3, c2] at ht
  have all := c1.append permute m ht
  rw [co1x5, co1x7, co1x6] at all
  have hst : cells m (cell m (fp + 61)) 8 = absorbHalf permute (1 + (64 * k + r))
      (cells m (cell m (fp + 6)) 8) (cells m (cell m (fp + 2)) (8 * (1 + (64 * k + r)))) := by
    rw [absorbHalf_add permute 1 (64 * k + r), Nat.mul_add 8 1, Nat.mul_one, cells_add,
      take_cells_append, drop_cells_append, absorbHalf, absorbHalf,
      List.take_of_length_le (length_cells m _ 8).le, ← pos_half permute m co0x1]
    exact all.2
  have h15 : cell m (fp + 15) = natToF (1 + (64 * k + r)) := by
    have e : cell m (fp + 15) + 1 = cell m (fp + 39) + 1 + 1 := by
      rw [← c0x10, co0x2, add_assoc]
      rfl
    rw [add_right_cancel e, co1x2, co1x1, co1x0, hend, ha, natToF_add, natToF_add, natToF_mul,
      add_comm]
    rfl
  have h66 : cell m (fp + 66) = cell m (fp + 2) + natToF (8 * (1 + (64 * k + r))) := by
    rw [u0, co0x0, h15, natToF_mul]
    rfl
  refine ⟨1 + (64 * k + r), by rw [c0x10, h15], by omega, ?_⟩
  rw [sliceHash_eq, cells_add m _ (8 * (1 + (64 * k + r))) 8, take_cells_append,
    drop_cells_append, ← iv_eq m c0x0 c0x1 c0x2 c0x3 c0x4 c0x5 c0x6 c0x7 c0x8 c0x9, ← hst,
    ← h66, ← pos_full permute m p1, cells_add m (fp + 68) 8 8, drop_cells_append, ← u4, u3, u1]
  rfl

end SliceHashRuntime

end ZkGuest
