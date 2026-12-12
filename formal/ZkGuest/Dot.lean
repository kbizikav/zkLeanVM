module

public import ZkGuest.Arith
public import ZkGuest.Loop

@[expose] public section

/-!
# A dot product whose count is the caller's

`dot_product_ee_dynamic` (utils.py): the dot product of two rows of extension elements, by one
precompile; the count is 512, or one a table of 399 has (`tools/gen_guest.py`, `dots`). And the
loops of `sample_stir_indexes_and_fold` (whir.py) that fold a round's leaves by it, a query a
turn: of extension elements by the function, of base elements by the same table read inline.
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

variable (m : Memory)

/-- **A dot product** of two rows, the first of base or of extension elements, as the precompile
takes it: a sum. -/
def dotSum (baseA : Bool) (a b : F) (n : ℕ) : EF :=
  ((List.range n).map fun j =>
    ExtensionOp.term .dotProduct (extA m baseA a (0 + j)) (ef m (b + natToF (5 * (0 + j))))).sum

theorem extVal_dot (baseA : Bool) (a b : F) : ∀ (n i : ℕ), 0 < n →
    extVal m .dotProduct baseA a b i n = ((List.range n).map fun j =>
      ExtensionOp.term .dotProduct (extA m baseA a (i + j))
        (ef m (b + natToF (5 * (i + j))))).sum
  | 0, _, h0 => absurd h0 (lt_irrefl 0)
  | 1, i, _ => by
    simp only [extVal, List.range_one, List.map_cons, List.map_nil, List.sum_singleton,
      Nat.add_zero]
  | n + 2, i, _ => by
    have e : extVal m .dotProduct baseA a b i (n + 2)
        = ExtensionOp.term .dotProduct (extA m baseA a (i + 0)) (ef m (b + natToF (5 * (i + 0))))
          + extVal m .dotProduct baseA a b (i + 1) (n + 1) := rfl
    rw [e, extVal_dot baseA a b (n + 1) (i + 1) (by omega),
      List.range_succ_eq_map (n := n + 1), List.map_cons, List.sum_cons, List.map_map]
    congr 2
    exact List.map_congr_left fun j _ => by
      rw [Function.comp_apply, show i + 1 + j = i + (j + 1) by omega]

theorem dotSum_of {n : ℕ} (hn : 0 < n) {baseA : Bool} {a b res : F}
    (h : ef m res = extVal m .dotProduct baseA a b 0 n) : ef m res = dotSum m baseA a b n :=
  h.trans (extVal_dot m baseA a b n 0 hn)

namespace DotEE

/-- **What `dot_product_ee_dynamic` leaves**: where the cell at 4 says, the dot product of the
rows at the cells at 2 and 3, as many elements as the cell at 5 says. -/
def Spec (m : Memory) (fp : F) : Prop :=
  ∃ n, n ≤ 512 ∧ cell m (fp + 5) = natToF n
    ∧ ef m (cell m (fp + 4)) = dotSum m false (cell m (fp + 2)) (cell m (fp + 3)) n

variable {fp : F}

theorem of_z
    (_hn : cell m (fp + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 5) = natToF k)
    (x0 : cell m (fp + 5) = cell m (fp + 6) + 512)
    (x1 : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (x2 : 1 = cell m (fp + 9) + cell m (fp + 8))
    (x3 : 0 = cell m (fp + 9) * cell m (fp + 6))
    (z : cell m (fp + 8) = 0)
    (e : ef m (cell m (fp + 4))
      = extVal m .dotProduct false (cell m (fp + 2)) (cell m (fp + 3)) 0 512) : Spec m fp :=
  ⟨512, le_rfl, by rw [x0, zero_of_test x1 x2 x3 z, zero_add]; rfl, dotSum_of m (by decide) e⟩

/-- The count is one the table has, when it is not 512: the caller's to show (the guest only
asserts it where it is debugged). -/
theorem index
    (hn : cell m (fp + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 5) = natToF k)
    (x0 : cell m (fp + 5) = cell m (fp + 6) + 512)
    (x1 : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (_ : 1 = cell m (fp + 9) + cell m (fp + 8))
    (_ : 0 = cell m (fp + 9) * cell m (fp + 6))
    (o : cell m (fp + 8) = 1)
    (_ : cell m (fp + 10) = 2 * cell m (fp + 5)) :
    ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 5) = natToF k := by
  rcases hn with h | h
  · rw [x0, add_eq_right] at h
    rw [x1, h, zero_mul] at o
    exact absurd o zero_ne_one
  · exact h

theorem of_o
    (_hn : cell m (fp + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 5) = natToF k)
    (_ : cell m (fp + 5) = cell m (fp + 6) + 512)
    (_ : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (_ : 1 = cell m (fp + 9) + cell m (fp + 8))
    (_ : 0 = cell m (fp + 9) * cell m (fp + 6))
    (_ : cell m (fp + 8) = 1)
    (_ : cell m (fp + 10) = 2 * cell m (fp + 5))
    (k : ℕ) (_ : 1 ≤ k) (lt : k < 400) (a : cell m (fp + 5) = natToF k)
    (t : ef m (cell m (fp + 4)) = dotSum m false (cell m (fp + 2)) (cell m (fp + 3)) k) :
    Spec m fp :=
  ⟨k, by omega, a, t⟩

end DotEE

namespace Fold

/-! ## The folds of a round's leaves

A loop's frame has the query at 2, the folds at 3, the leaves at 4, the count of queries at 5,
the row the leaves are folded by at 6 and the count of a leaf's elements at 7; the next turn's
is at `K`. -/

/-- The count of a leaf's elements is one the dot product takes: the caller's to show. -/
def Inv (m : Memory) (_ : Bool) (_ : F) (fp : F) : Prop :=
  cell m (fp + 7) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 7) = natToF k

/-- The loop leaves at the count of queries. -/
def Exit (m : Memory) (_ : Bool) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 5)

/-- **A leaf folded**: the fold of query `i` is the dot product of its leaf, of base or of
extension elements, and the row `row`, over `count` elements, 512 at most. -/
def Folded (m : Memory) (be : Bool) (folds leaves row count i : F) : Prop :=
  ∃ n, n ≤ 512 ∧ count = natToF n ∧ ef m (folds + 5 * i) = dotSum m be (cell m (leaves + i)) row n

/-- **A turn**: the query's leaf is folded, and the next turn has the frame's values, one query
on. -/
def Body (m : Memory) (be : Bool) (K : F) (fp : F) : Prop :=
  Folded m be (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 6)) (cell m (fp + 7))
      (cell m (fp + 2))
    ∧ cell m (cell m (fp + K) + 2) = cell m (fp + 2) + 1
    ∧ cell m (cell m (fp + K) + 3) = cell m (fp + 3)
    ∧ cell m (cell m (fp + K) + 4) = cell m (fp + 4)
    ∧ cell m (cell m (fp + K) + 5) = cell m (fp + 5)
    ∧ cell m (cell m (fp + K) + 6) = cell m (fp + 6)
    ∧ cell m (cell m (fp + K) + 7) = cell m (fp + 7)

/-- **What a loop leaves**: the leaves from the frame's query to the count, each folded. -/
def Spec (m : Memory) (be : Bool) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 5) = cell m (fp + 2) + natToF k ∧ ∀ j < k,
    Folded m be (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 6)) (cell m (fp + 7))
      (cell m (fp + 2) + natToF j)

variable (be : Bool) (K : F) {fp : F}

theorem exit_z
    (_ : Inv m be K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 5))
    (c0x1 : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (c0x2 : 1 = cell m (fp + 11) + cell m (fp + 10))
    (c0x3 : 0 = cell m (fp + 11) * cell m (fp + 8))
    (cz : cell m (fp + 10) = 0) : Exit m be K fp :=
  eq_of_test c0x0 c0x1 c0x2 c0x3 cz

/-- A turn of the loop over leaves of extension elements. -/
theorem body_o {f p17 : F}
    (inv : Inv m be K fp)
    (_ : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 5))
    (_ : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (_ : 1 = cell m (fp + 11) + cell m (fp + 10))
    (_ : 0 = cell m (fp + 11) * cell m (fp + 8))
    (_ : cell m (fp + 10) = 1)
    (l0 : cell m (fp + 12) = cell m (fp + 4) + cell m (fp + 2))
    (l1 : cell m (cell m (fp + 12)) = cell m (fp + 13))
    (_ : In m (cell m (fp + 12)))
    (o0 : cell m (fp + 14) = 5 * cell m (fp + 2))
    (o1 : cell m (fp + 15) = cell m (fp + 3) + cell m (fp + 14))
    (a2 : cell m (f + 2) = cell m (fp + 13))
    (_ : In m (f + 2))
    (a3 : cell m (f + 3) = cell m (fp + 6))
    (_ : In m (f + 3))
    (a4 : cell m (f + 4) = cell m (fp + 15))
    (_ : In m (f + 4))
    (a5 : cell m (f + 5) = cell m (fp + 7))
    (_ : In m (f + 5))
    (dot : DotEE.Spec m f)
    (i1 : cell m p17 = cell m (fp + 2) + 1)
    (n2 : cell m (cell m (fp + K) + 2) = cell m p17)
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
    (_ : In m (cell m (fp + K) + 7)) :
    Body m false K fp ∧ Inv m false K (cell m (fp + K)) := by
  obtain ⟨n, le, hn, hd⟩ := dot
  rw [a5] at hn
  rw [a4, a2, a3, o1, o0, ← l1, l0] at hd
  exact ⟨⟨⟨n, le, hn, hd⟩, n2.trans i1, n3, n4, n5, n6, n7⟩, by rw [Inv, n7]; exact inv⟩

/-- A turn of the loop over leaves of base elements, of 512. -/
theorem body_oz {p22 : F}
    (inv : Inv m be K fp)
    (_ : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 5))
    (_ : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (_ : 1 = cell m (fp + 11) + cell m (fp + 10))
    (_ : 0 = cell m (fp + 11) * cell m (fp + 8))
    (_ : cell m (fp + 10) = 1)
    (l0 : cell m (fp + 13) = cell m (fp + 4) + cell m (fp + 2))
    (l1 : cell m (cell m (fp + 13)) = cell m (fp + 12))
    (_ : In m (cell m (fp + 13)))
    (o0 : cell m (fp + 15) = 5 * cell m (fp + 2))
    (o1 : cell m (fp + 14) = cell m (fp + 3) + cell m (fp + 15))
    (t0 : cell m (fp + 7) = cell m (fp + 16) + 512)
    (t1 : cell m (fp + 18) = cell m (fp + 16) * cell m (fp + 17))
    (t2 : 1 = cell m (fp + 19) + cell m (fp + 18))
    (t3 : 0 = cell m (fp + 19) * cell m (fp + 16))
    (z : cell m (fp + 18) = 0)
    (e : ef m (cell m (fp + 14))
      = extVal m .dotProduct true (cell m (fp + 12)) (cell m (fp + 6)) 0 512)
    (i1 : cell m p22 = cell m (fp + 2) + 1)
    (n2 : cell m (cell m (fp + K) + 2) = cell m p22)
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
    (_ : In m (cell m (fp + K) + 7)) :
    Body m true K fp ∧ Inv m true K (cell m (fp + K)) := by
  have hd := dotSum_of m (by decide) e
  rw [o1, o0, ← l1, l0] at hd
  exact ⟨⟨⟨512, le_rfl, by rw [t0, zero_of_test t1 t2 t3 z, zero_add]; rfl, hd⟩, n2.trans i1, n3,
    n4, n5, n6, n7⟩, by rw [Inv, n7]; exact inv⟩

/-- The count is one the table has, when it is not 512. -/
theorem index
    (inv : Inv m be K fp)
    (_ : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 5))
    (_ : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (_ : 1 = cell m (fp + 11) + cell m (fp + 10))
    (_ : 0 = cell m (fp + 11) * cell m (fp + 8))
    (_ : cell m (fp + 10) = 1)
    (_ : cell m (fp + 13) = cell m (fp + 4) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 13)) = cell m (fp + 12))
    (_ : In m (cell m (fp + 13)))
    (_ : cell m (fp + 15) = 5 * cell m (fp + 2))
    (_ : cell m (fp + 14) = cell m (fp + 3) + cell m (fp + 15))
    (t0 : cell m (fp + 7) = cell m (fp + 16) + 512)
    (t1 : cell m (fp + 18) = cell m (fp + 16) * cell m (fp + 17))
    (_ : 1 = cell m (fp + 19) + cell m (fp + 18))
    (_ : 0 = cell m (fp + 19) * cell m (fp + 16))
    (o : cell m (fp + 18) = 1)
    (_ : cell m (fp + 20) = 2 * cell m (fp + 7)) :
    ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 7) = natToF k := by
  rcases inv with h | h
  · rw [t0, add_eq_right] at h
    rw [t1, h, zero_mul] at o
    exact absurd o zero_ne_one
  · exact h

/-- A turn of the loop over leaves of base elements, of a count the table has. -/
theorem body_oo {p22 : F}
    (inv : Inv m be K fp)
    (_ : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 5))
    (_ : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (_ : 1 = cell m (fp + 11) + cell m (fp + 10))
    (_ : 0 = cell m (fp + 11) * cell m (fp + 8))
    (_ : cell m (fp + 10) = 1)
    (l0 : cell m (fp + 13) = cell m (fp + 4) + cell m (fp + 2))
    (l1 : cell m (cell m (fp + 13)) = cell m (fp + 12))
    (_ : In m (cell m (fp + 13)))
    (o0 : cell m (fp + 15) = 5 * cell m (fp + 2))
    (o1 : cell m (fp + 14) = cell m (fp + 3) + cell m (fp + 15))
    (_ : cell m (fp + 7) = cell m (fp + 16) + 512)
    (_ : cell m (fp + 18) = cell m (fp + 16) * cell m (fp + 17))
    (_ : 1 = cell m (fp + 19) + cell m (fp + 18))
    (_ : 0 = cell m (fp + 19) * cell m (fp + 16))
    (_ : cell m (fp + 18) = 1)
    (_ : cell m (fp + 20) = 2 * cell m (fp + 7))
    (k : ℕ) (_ : 1 ≤ k) (lt : k < 400) (a : cell m (fp + 7) = natToF k)
    (t : ef m (cell m (fp + 14)) = dotSum m true (cell m (fp + 12)) (cell m (fp + 6)) k)
    (i1 : cell m p22 = cell m (fp + 2) + 1)
    (n2 : cell m (cell m (fp + K) + 2) = cell m p22)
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
    (_ : In m (cell m (fp + K) + 7)) :
    Body m true K fp ∧ Inv m true K (cell m (fp + K)) := by
  rw [o1, o0, ← l1, l0] at t
  exact ⟨⟨⟨k, by omega, a, t⟩, n2.trans i1, n3, n4, n5, n6, n7⟩, by rw [Inv, n7]; exact inv⟩

theorem spec (h : ∃ k, (∀ j < k, Body m be K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m be K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m be K fp := by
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
  have h7 := hc 7 fun j hj => (hb j hj).2.2.2.2.2.2
  refine ⟨k, ?_, fun j hj => ?_⟩
  · rw [← h5 k le_rfl, ← h2 k le_rfl]
    exact he.symm
  · have h := (hb j hj).1
    rw [h2 j hj.le, h3 j hj.le, h4 j hj.le, h6 j hj.le, h7 j hj.le] at h
    exact h

end Fold

end ZkGuest
