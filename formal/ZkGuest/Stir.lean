module

public import ZkGuest.Merkle
public import ZkGuest.Dot

@[expose] public section

/-!
# A round's queries: sampled, opened and folded

`sample_stir_indexes_and_fold` (whir.py, with fiat_shamir.py's `fs_sample_queries` inlined), as
the compiled function is read (`tools/gen_guest.py`, `stir`): the proof of work, the queries
sampled (as many chunks as the count of queries asks, which the guest computes from the count's
nine bits), their leaves opened at the height the folded domain has (one of the program's, or
the guest fails), the table of `eq` at the folding randomness, and each leaf folded by it.
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

theorem le_of_natToF {k n : ℕ} (hn : n < P) (h : natToF k = natToF n) : n ≤ k := by
  have h' : k % P = n % P := congrArg Fin.val h
  rw [Nat.mod_eq_of_lt hn] at h'
  exact h' ▸ Nat.mod_le k P

/-- The number of bits, the most significant first. -/
def bitsNat : List F → ℕ
  | [] => 0
  | b :: bs => 2 ^ bs.length * b.val + bitsNat bs

/-- A value of at most thirty bits is their number: nothing wraps. -/
theorem Dec.val : ∀ {bs : List F} {s : F}, Dec bs s → bs.length < 31 → s.val = bitsNat bs
  | [], s, h, _ => by rw [h.2]; rfl
  | b :: bs, s, h, hl => by
    rw [List.length_cons] at hl
    have tail : Dec bs (bitsVal bs) := ⟨fun c hc => h.1 c (List.mem_cons_of_mem b hc), rfl⟩
    have ih := Dec.val tail (by omega)
    have lt := Dec.lt tail (by omega)
    have hp : 2 ^ bs.length * 2 ≤ 2 ^ 30 := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hv : s.val = (2 ^ bs.length % P * b.val % P + (bitsVal bs).val) % P := by
      rw [h.2]
      exact (Fin.val_add _ _).trans (by rw [Fin.val_mul]; rfl)
    show s.val = 2 ^ bs.length * b.val + bitsNat bs
    rw [← ih]
    generalize 2 ^ bs.length = A at *
    unfold P at hv
    rcases h.1 b List.mem_cons_self with rfl | rfl
    · rw [show (0 : F).val = 0 from rfl, Nat.mul_zero, Nat.zero_mod, Nat.zero_add] at hv
      rw [show (0 : F).val = 0 from rfl]
      omega
    · rw [show (1 : F).val = 1 from rfl, Nat.mul_one, Nat.mod_mod] at hv
      rw [show (1 : F).val = 1 from rfl]
      omega

theorem chunks_nat {v0 v1 v2 v3 v4 v5 v6 v7 v8 r S : ℕ} (h0 : v0 ≤ 1) (h1 : v1 ≤ 1)
    (h2 : v2 ≤ 1) (h3 : v3 ≤ 1) (h4 : v4 ≤ 1) (h5 : v5 ≤ 1) (h6 : v6 ≤ 1) (h7 : v7 ≤ 1)
    (h8 : v8 ≤ 1) (hr : r = 0 → v6 + v7 + v8 = 0) (hr' : v6 + v7 + v8 = 0 → r = 0) (hr1 : r ≤ 1)
    (hS : S = 256 * v0 + (128 * v1 + (64 * v2 + (32 * v3 + (16 * v4 + (8 * v5 + (4 * v6
      + (2 * v7 + v8)))))))) :
    S < 512 ∧ (S + 7) / 8 = 32 * v0 + 16 * v1 + 8 * v2 + 4 * v3 + 2 * v4 + v5 + r := by
  constructor <;> omega

/-- **The chunks to squeeze for a count of queries** (`fs_sample_queries`): of the count's nine
bits, the first six are the count over eight, and one more chunk is squeezed unless the last
three are zero. -/
theorem chunks_of {s b0 b1 b2 b3 b4 b5 b6 b7 b8 x20 x22 x23 x25 x26 x28 x29 x31 x32 x34 x36 x38 x39
    x41 x42 x43 x44 : F}
    (dec : Dec [b0, b1, b2, b3, b4, b5, b6, b7, b8] s)
    (e20 : x20 = 32 * b0) (e22 : x22 = 16 * b1) (e23 : x23 = x20 + x22) (e25 : x25 = 8 * b2)
    (e26 : x26 = x23 + x25) (e28 : x28 = 4 * b3) (e29 : x29 = x26 + x28) (e31 : x31 = 2 * b4)
    (e32 : x32 = x29 + x31) (e34 : x34 = x32 + b5) (e36 : 1 = x36 + b6) (e38 : 1 = x38 + b7)
    (e39 : x39 = x36 * x38) (e41 : 1 = x41 + b8) (e42 : x42 = x39 * x41) (e43 : 1 = x43 + x42)
    (e44 : x44 = x34 + x43) :
    s.val < 512 ∧ x44 = natToF ((s.val + 7) / 8) := by
  obtain ⟨bits, hs⟩ := dec
  have bit : ∀ b ∈ [b0, b1, b2, b3, b4, b5, b6, b7, b8], b.val ≤ 1 := fun b hb => by
    rcases bits b hb with rfl | rfl <;> decide
  have v0 := bit b0 (by simp)
  have v1 := bit b1 (by simp)
  have v2 := bit b2 (by simp)
  have v3 := bit b3 (by simp)
  have v4 := bit b4 (by simp)
  have v5 := bit b5 (by simp)
  have v6 := bit b6 (by simp)
  have v7 := bit b7 (by simp)
  have v8 := bit b8 (by simp)
  obtain ⟨r, hr, hr', e43'⟩ : ∃ r : ℕ, (r = 0 ↔ b6.val + b7.val + b8.val = 0) ∧ r ≤ 1
      ∧ x43.val = r := by
    have h36 : x36 = 1 - b6 := eq_sub_of_add_eq e36.symm
    have h38 : x38 = 1 - b7 := eq_sub_of_add_eq e38.symm
    have h41 : x41 = 1 - b8 := eq_sub_of_add_eq e41.symm
    have h43 : x43 = 1 - x42 := eq_sub_of_add_eq e43.symm
    rw [h43, e42, e39, h36, h38, h41]
    rcases bits b6 (by simp) with rfl | rfl <;> rcases bits b7 (by simp) with rfl | rfl <;>
      rcases bits b8 (by simp) with rfl | rfl <;>
      first
        | exact ⟨0, by decide, by decide, by decide⟩
        | exact ⟨1, by decide, by decide, by decide⟩
  have ws := Dec.val ⟨bits, hs⟩ (by simp)
  simp only [bitsNat, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reducePow] at ws
  have w20 := (congrArg Fin.val e20).trans (Fin.val_mul 32 b0)
  have w22 := (congrArg Fin.val e22).trans (Fin.val_mul 16 b1)
  have w23 := (congrArg Fin.val e23).trans (Fin.val_add x20 x22)
  have w25 := (congrArg Fin.val e25).trans (Fin.val_mul 8 b2)
  have w26 := (congrArg Fin.val e26).trans (Fin.val_add x23 x25)
  have w28 := (congrArg Fin.val e28).trans (Fin.val_mul 4 b3)
  have w29 := (congrArg Fin.val e29).trans (Fin.val_add x26 x28)
  have w31 := (congrArg Fin.val e31).trans (Fin.val_mul 2 b4)
  have w32 := (congrArg Fin.val e32).trans (Fin.val_add x29 x31)
  have w34 := (congrArg Fin.val e34).trans (Fin.val_add x32 b5)
  have w44 := (congrArg Fin.val e44).trans (Fin.val_add x34 x43)
  rw [show ((32 : F)).val = 32 from rfl] at w20
  rw [show ((16 : F)).val = 16 from rfl] at w22
  rw [show ((8 : F)).val = 8 from rfl] at w25
  rw [show ((4 : F)).val = 4 from rfl] at w28
  rw [show ((2 : F)).val = 2 from rfl] at w31
  rw [e43'] at w44
  unfold P at w20 w22 w23 w25 w26 w28 w29 w31 w32 w34 w44
  have a20 : x20.val = 32 * b0.val := by omega
  have a22 : x22.val = 16 * b1.val := by omega
  have a23 : x23.val = 32 * b0.val + 16 * b1.val := by omega
  have a25 : x25.val = 8 * b2.val := by omega
  have a26 : x26.val = 32 * b0.val + 16 * b1.val + 8 * b2.val := by omega
  have a28 : x28.val = 4 * b3.val := by omega
  have a29 : x29.val = 32 * b0.val + 16 * b1.val + 8 * b2.val + 4 * b3.val := by omega
  have a31 : x31.val = 2 * b4.val := by omega
  have a32 : x32.val = 32 * b0.val + 16 * b1.val + 8 * b2.val + 4 * b3.val + 2 * b4.val := by
    omega
  have a34 : x34.val = 32 * b0.val + 16 * b1.val + 8 * b2.val + 4 * b3.val + 2 * b4.val
      + b5.val := by omega
  have a44 : x44.val = x34.val + r := by omega
  obtain ⟨lt, e⟩ := chunks_nat v0 v1 v2 v3 v4 v5 v6 v7 v8 hr.mp hr.mpr hr'
    (ws.trans (by simp only [Nat.one_mul, Nat.add_zero]))
  rw [← a34] at e
  refine ⟨lt, Fin.ext ?_⟩
  have nv : ∀ k, (natToF k).val = k % P := fun _ => rfl
  rw [nv, e, a44]
  exact (Nat.mod_eq_of_lt (by unfold P; omega)).symm

/-- **The chunks to squeeze for a count of queries that is the code's** (`fs_sample_queries`
of a constant): the facts a run leaves, in its order. -/
theorem chunks_const {m : Memory} {f p b0 b1 b2 b3 b4 b5 b6 b7 b8 x20 x22 x23 x25 x26 x28 x29 x31
    x32 x34 x36 x38 x39 x41 x42 x43 x44 : F} (N : ℕ) (hN : N < 512)
    (s2 : cell m (f + 2) = natToF N)
    (dec : Dec (cells m (cell m (f + 3)) 9) (cell m (f + 2)))
    (s3 : cell m (f + 3) = p)
    (d0 : cell m p = b0) (e20 : x20 = 32 * b0)
    (d1 : cell m (p + 1) = b1) (e22 : x22 = 16 * b1) (e23 : x23 = x20 + x22)
    (d2 : cell m (p + 2) = b2) (e25 : x25 = 8 * b2) (e26 : x26 = x23 + x25)
    (d3 : cell m (p + 3) = b3) (e28 : x28 = 4 * b3) (e29 : x29 = x26 + x28)
    (d4 : cell m (p + 4) = b4) (e31 : x31 = 2 * b4) (e32 : x32 = x29 + x31)
    (d5 : cell m (p + 5) = b5) (e34 : x34 = x32 + b5)
    (d6 : cell m (p + 6) = b6) (e36 : 1 = x36 + b6)
    (d7 : cell m (p + 7) = b7) (e38 : 1 = x38 + b7) (e39 : x39 = x36 * x38)
    (d8 : cell m (p + 8) = b8) (e41 : 1 = x41 + b8) (e42 : x42 = x39 * x41)
    (e43 : 1 = x43 + x42) (e44 : x44 = x34 + x43) :
    x44 = natToF ((N + 7) / 8) := by
  rw [s3, s2] at dec
  have e9 : cells m p 9 = [cell m p, cell m (p + 1), cell m (p + 2), cell m (p + 3),
      cell m (p + 4), cell m (p + 5), cell m (p + 6), cell m (p + 7), cell m (p + 8)] := by
    simp only [cells, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, show natToF 0 = 0 from rfl, show natToF 1 = 1 from rfl,
      show natToF 2 = 2 from rfl, show natToF 3 = 3 from rfl, show natToF 4 = 4 from rfl,
      show natToF 5 = 5 from rfl, show natToF 6 = 6 from rfl, show natToF 7 = 7 from rfl,
      show natToF 8 = 8 from rfl, add_zero]
  rw [e9, d0, d1, d2, d3, d4, d5, d6, d7, d8] at dec
  obtain ⟨-, e⟩ := chunks_of dec e20 e22 e23 e25 e26 e28 e29 e31 e32 e34 e36 e38 e39 e41 e42 e43
    e44
  rw [e, show (natToF N).val = N % P from rfl, Nat.mod_eq_of_lt (by unfold P; omega)]

namespace Stir

/-! ## Where the function's sides meet

Its frame has the state at 2, the count of queries at 3, whether the leaves are of base elements
at 4 (one if so), the count of variables folded at 5 and its power of two at 6, the domain's
logarithm at 7, the root at 8, the folding randomness at 9 and the bits of the proof of work at
10; it returns the state at 11, the points at 12 and the folds at 13. -/

/-- The count of a leaf's base elements, at 50: as many as it has elements, or five times that
if they are extension elements. -/
def Met (_ : List F → List F) (m : Memory) (_ : List (ℕ × ℕ × ℕ × F)) (fp : F) : Prop :=
  (cell m (fp + 51) = 0 ∧ cell m (fp + 50) = cell m (fp + 6))
    ∨ (cell m (fp + 51) ≠ 0 ∧ cell m (fp + 50) = 5 * cell m (fp + 6))

/-- The queries opened, at a height the program has (`heights`: each with its two counts of a
leaf's chunks and its generator): the one at 14, with the count of chunks at 55. -/
def Met1 (permute : List F → List F) (m : Memory) (heights : List (ℕ × ℕ × ℕ × F)) (fp : F) :
    Prop :=
  ∃ H a c w n, (H, a, c, w) ∈ heights ∧ (n = a ∨ n = c) ∧ cell m (fp + 14) = natToF H
    ∧ cell m (fp + 55) = natToF n
    ∧ Batch permute m H n w (cell m (fp + 3)) (cell m (fp + 45)) (cell m (fp + 8))
      (cell m (fp + 12)) (cell m (fp + 49))

/-- The leaves folded, as base elements or not. -/
def Met2 (_ : List F → List F) (m : Memory) (_ : List (ℕ × ℕ × ℕ × F)) (fp : F) : Prop :=
  ∃ be : Bool, (be = true ↔ cell m (fp + 51) = 0) ∧ ∃ k, cell m (fp + 3) = natToF k ∧ ∀ j < k,
    Fold.Folded m be (cell m (fp + 13)) (cell m (fp + 49)) (cell m (fp + 75)) (cell m (fp + 6))
      (natToF j)

/-- **What `sample_stir_indexes_and_fold` leaves.** The proof of work is done, on the state at 2;
from the state after it, the queries are sampled: as many chunks as the count of queries `nq`
asks; the state after them is at 11. Each query is opened in the tree of the root at 8, at the
height the folded domain has, its point at 12; and its leaf, of base elements or not, is folded
by the table of `eq` at the folding randomness, at 13. -/
def Spec (permute : List F → List F) (m : Memory) (heights : List (ℕ × ℕ × ℕ × F)) (fp : F) :
    Prop :=
  ∃ (b nq kf H a c n : ℕ) (w fs sampled eqs : F) (be : Bool),
    b < 31 ∧ kf < 10 ∧ cell m (fp + 10) = natToF b ∧ Ground permute m b (cell m (fp + 2)) fs
    ∧ cell m (fp + 3) = natToF nq ∧ nq < 512
    ∧ Sampled permute m ((nq + 7) / 8) fs (cell m (fp + 11)) sampled
    ∧ (be = true ↔ cell m (fp + 4) = 1)
    ∧ (H, a, c, w) ∈ heights ∧ (n = a ∨ n = c)
    ∧ cell m (fp + 7) = natToF H + cell m (fp + 5)
    ∧ 8 * natToF n = (if be then 1 else 5) * cell m (fp + 6)
    ∧ (∀ j < nq, Opened permute m H n w (natToF (8 * n) :: List.replicate 7 0) (cell m (fp + 8))
      (cell m (sampled + natToF j)) (cell m (cell m (fp + 49) + natToF j))
      (cell m (cell m (fp + 12) + natToF j)))
    ∧ cell m (fp + 5) = natToF kf ∧ EqTable m kf (cell m (fp + 9)) eqs
    ∧ ∀ j < nq, Fold.Folded m be (cell m (fp + 13)) (cell m (fp + 49)) eqs (cell m (fp + 6)) (natToF j)

variable (permute : List F → List F) (m : Memory) (heights : List (ℕ × ℕ × ℕ × F)) {fp : F}

/-- The count of queries is of nine bits, and the chunks squeezed are what it asks. -/
theorem total
    (s2 : cell m (cell m (fp + 17) + 2) = cell m (fp + 3))
    (dec : Dec (cells m (cell m (cell m (fp + 17) + 3)) 9) (cell m (cell m (fp + 17) + 2)))
    (s3 : cell m (cell m (fp + 17) + 3) = cell m (fp + 18))
    (d0 : cell m (cell m (fp + 18)) = cell m (fp + 19))
    (e20 : cell m (fp + 20) = 32 * cell m (fp + 19))
    (d1 : cell m (cell m (fp + 18) + 1) = cell m (fp + 21))
    (e22 : cell m (fp + 22) = 16 * cell m (fp + 21))
    (e23 : cell m (fp + 23) = cell m (fp + 20) + cell m (fp + 22))
    (d2 : cell m (cell m (fp + 18) + 2) = cell m (fp + 24))
    (e25 : cell m (fp + 25) = 8 * cell m (fp + 24))
    (e26 : cell m (fp + 26) = cell m (fp + 23) + cell m (fp + 25))
    (d3 : cell m (cell m (fp + 18) + 3) = cell m (fp + 27))
    (e28 : cell m (fp + 28) = 4 * cell m (fp + 27))
    (e29 : cell m (fp + 29) = cell m (fp + 26) + cell m (fp + 28))
    (d4 : cell m (cell m (fp + 18) + 4) = cell m (fp + 30))
    (e31 : cell m (fp + 31) = 2 * cell m (fp + 30))
    (e32 : cell m (fp + 32) = cell m (fp + 29) + cell m (fp + 31))
    (d5 : cell m (cell m (fp + 18) + 5) = cell m (fp + 33))
    (e34 : cell m (fp + 34) = cell m (fp + 32) + cell m (fp + 33))
    (d6 : cell m (cell m (fp + 18) + 6) = cell m (fp + 35))
    (e36 : 1 = cell m (fp + 36) + cell m (fp + 35))
    (d7 : cell m (cell m (fp + 18) + 7) = cell m (fp + 37))
    (e38 : 1 = cell m (fp + 38) + cell m (fp + 37))
    (e39 : cell m (fp + 39) = cell m (fp + 36) * cell m (fp + 38))
    (d8 : cell m (cell m (fp + 18) + 8) = cell m (fp + 40))
    (e41 : 1 = cell m (fp + 41) + cell m (fp + 40))
    (e42 : cell m (fp + 42) = cell m (fp + 39) * cell m (fp + 41))
    (e43 : 1 = cell m (fp + 43) + cell m (fp + 42))
    (e44 : cell m (fp + 44) = cell m (fp + 34) + cell m (fp + 43)) :
    (cell m (fp + 3)).val < 512 ∧ cell m (fp + 44) = natToF (((cell m (fp + 3)).val + 7) / 8) := by
  rw [s3, s2] at dec
  have e9 : ∀ p, cells m p 9 = [cell m p, cell m (p + 1), cell m (p + 2), cell m (p + 3),
      cell m (p + 4), cell m (p + 5), cell m (p + 6), cell m (p + 7), cell m (p + 8)] := fun p => by
    simp only [cells, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, show natToF 0 = 0 from rfl, show natToF 1 = 1 from rfl,
      show natToF 2 = 2 from rfl, show natToF 3 = 3 from rfl, show natToF 4 = 4 from rfl,
      show natToF 5 = 5 from rfl, show natToF 6 = 6 from rfl, show natToF 7 = 7 from rfl,
      show natToF 8 = 8 from rfl, add_zero]
  rw [e9, d0, d1, d2, d3, d4, d5, d6, d7, d8] at dec
  exact chunks_of dec e20 e22 e23 e25 e26 e28 e29 e31 e32 e34 e36 e38 e39 e41 e42 e43 e44

/-- The count of chunks is one the table has. -/
theorem index (_ : List (ℕ × ℕ × ℕ × F))
    (_ : m.size ≤ 2 ^ 26) (_ : ef m 32 = 1) (b : ℕ) (_ : b < 31)
    (_ : cell m (fp + 10) = natToF b) (kf : ℕ) (_ : kf < 10)
    (_ : cell m (fp + 5) = natToF kf)
    (_ : cell m (fp + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 6) = natToF k)
    (_ : cell m (fp + 7) = cell m (fp + 14) + cell m (fp + 5))
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 2))
    (_ : In m (cell m (fp + 16) + 2))
    (_ : cell m (cell m (fp + 16) + 3) = cell m (fp + 10))
    (_ : In m (cell m (fp + 16) + 3))
    (_ : Ground permute m b (cell m (cell m (fp + 16) + 2)) (cell m (cell m (fp + 16) + 4)))
    (_ : cell m (cell m (fp + 16) + 4) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 4))
    (s2 : cell m (cell m (fp + 17) + 2) = cell m (fp + 3))
    (_ : In m (cell m (fp + 17) + 2))
    (dec : Dec (cells m (cell m (cell m (fp + 17) + 3)) 9) (cell m (cell m (fp + 17) + 2)))
    (s3 : cell m (cell m (fp + 17) + 3) = cell m (fp + 18))
    (_ : In m (cell m (fp + 17) + 3))
    (d0 : cell m (cell m (fp + 18)) = cell m (fp + 19))
    (_ : In m (cell m (fp + 18)))
    (e20 : cell m (fp + 20) = 32 * cell m (fp + 19))
    (d1 : cell m (cell m (fp + 18) + 1) = cell m (fp + 21))
    (_ : In m (cell m (fp + 18) + 1))
    (e22 : cell m (fp + 22) = 16 * cell m (fp + 21))
    (e23 : cell m (fp + 23) = cell m (fp + 20) + cell m (fp + 22))
    (d2 : cell m (cell m (fp + 18) + 2) = cell m (fp + 24))
    (_ : In m (cell m (fp + 18) + 2))
    (e25 : cell m (fp + 25) = 8 * cell m (fp + 24))
    (e26 : cell m (fp + 26) = cell m (fp + 23) + cell m (fp + 25))
    (d3 : cell m (cell m (fp + 18) + 3) = cell m (fp + 27))
    (_ : In m (cell m (fp + 18) + 3))
    (e28 : cell m (fp + 28) = 4 * cell m (fp + 27))
    (e29 : cell m (fp + 29) = cell m (fp + 26) + cell m (fp + 28))
    (d4 : cell m (cell m (fp + 18) + 4) = cell m (fp + 30))
    (_ : In m (cell m (fp + 18) + 4))
    (e31 : cell m (fp + 31) = 2 * cell m (fp + 30))
    (e32 : cell m (fp + 32) = cell m (fp + 29) + cell m (fp + 31))
    (d5 : cell m (cell m (fp + 18) + 5) = cell m (fp + 33))
    (_ : In m (cell m (fp + 18) + 5))
    (e34 : cell m (fp + 34) = cell m (fp + 32) + cell m (fp + 33))
    (d6 : cell m (cell m (fp + 18) + 6) = cell m (fp + 35))
    (_ : In m (cell m (fp + 18) + 6))
    (e36 : 1 = cell m (fp + 36) + cell m (fp + 35))
    (d7 : cell m (cell m (fp + 18) + 7) = cell m (fp + 37))
    (_ : In m (cell m (fp + 18) + 7))
    (e38 : 1 = cell m (fp + 38) + cell m (fp + 37))
    (e39 : cell m (fp + 39) = cell m (fp + 36) * cell m (fp + 38))
    (d8 : cell m (cell m (fp + 18) + 8) = cell m (fp + 40))
    (_ : In m (cell m (fp + 18) + 8))
    (e41 : 1 = cell m (fp + 41) + cell m (fp + 40))
    (e42 : cell m (fp + 42) = cell m (fp + 39) * cell m (fp + 41))
    (e43 : 1 = cell m (fp + 43) + cell m (fp + 42))
    (e44 : cell m (fp + 44) = cell m (fp + 34) + cell m (fp + 43))
    (_ : cell m (fp + 47) = 4 * cell m (fp + 44)) :
    ∃ k, k < 65 ∧ cell m (fp + 44) = natToF k := by
  obtain ⟨lt, e⟩ := total m s2 dec s3 d0 e20 d1 e22 e23 d2 e25 e26 d3 e28 e29 d4 e31 e32 d5 e34 d6 e36 d7 e38 e39 d8 e41 e42 e43 e44
  exact ⟨_, by omega, e⟩

theorem met_z
    (_ : m.size ≤ 2 ^ 26) (_ : ef m 32 = 1) (b : ℕ) (_ : b < 31)
    (_ : cell m (fp + 10) = natToF b) (kf : ℕ) (_ : kf < 10)
    (_ : cell m (fp + 5) = natToF kf)
    (_ : cell m (fp + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 6) = natToF k)
    (_ : cell m (fp + 4) = cell m (fp + 51) + 1)
    (x1 : cell m (fp + 53) = cell m (fp + 51) * cell m (fp + 52))
    (x2 : 1 = cell m (fp + 54) + cell m (fp + 53))
    (x3 : 0 = cell m (fp + 54) * cell m (fp + 51))
    (z : cell m (fp + 53) = 0)
    (e : cell m (fp + 50) = cell m (fp + 6)) : Met permute m heights fp :=
  .inl ⟨zero_of_test x1 x2 x3 z, e⟩

theorem met_o
    (_ : m.size ≤ 2 ^ 26) (_ : ef m 32 = 1) (b : ℕ) (_ : b < 31)
    (_ : cell m (fp + 10) = natToF b) (kf : ℕ) (_ : kf < 10)
    (_ : cell m (fp + 5) = natToF kf)
    (_ : cell m (fp + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 6) = natToF k)
    (_ : cell m (fp + 4) = cell m (fp + 51) + 1)
    (x1 : cell m (fp + 53) = cell m (fp + 51) * cell m (fp + 52))
    (_ : 1 = cell m (fp + 54) + cell m (fp + 53))
    (_ : 0 = cell m (fp + 54) * cell m (fp + 51))
    (o : cell m (fp + 53) = 1)
    (e : cell m (fp + 50) = 5 * cell m (fp + 6)) : Met permute m heights fp :=
  .inr ⟨fun h => by rw [x1, h, zero_mul] at o; exact zero_ne_one o, e⟩

/-- The height is the one whose test passes: the queries are opened at it. -/
theorem met1_of {H a c : ℕ} {w t u v x f : F} (mem : (H, a, c, w) ∈ heights)
    (x0 : cell m (fp + 14) = t + natToF H) (x1 : u = t * v) (x2 : 1 = x + u) (x3 : 0 = x * t)
    (z : u = 0) (a2 : cell m (f + 2) = cell m (fp + 3)) (a3 : cell m (f + 3) = cell m (fp + 45))
    (a4 : cell m (f + 4) = cell m (fp + 8)) (a5 : cell m (f + 5) = cell m (fp + 55))
    (a6 : cell m (f + 6) = cell m (fp + 12)) (a7 : cell m (f + 7) = cell m (fp + 49))
    (k : MerkleHeight.Spec permute m H a c w f) : Met1 permute m heights fp := by
  obtain ⟨n, hn, h5, hb⟩ := k
  rw [a2, a3, a4, a6, a7] at hb
  exact ⟨H, a, c, w, n, mem, hn, by rw [x0, zero_of_test x1 x2 x3 z, zero_add], a5.symm.trans h5, hb⟩

theorem met1_z {H a c : ℕ} {w : F}
    (_ : m.size ≤ 2 ^ 26) (_ : ef m 32 = 1) (b : ℕ) (_ : b < 31)
    (_ : cell m (fp + 10) = natToF b) (kf : ℕ) (_ : kf < 10)
    (_ : cell m (fp + 5) = natToF kf)
    (_ : cell m (fp + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 6) = natToF k)
    (x0 : cell m (fp + 14) = cell m (fp + 56) + natToF H)
    (x1 : cell m (fp + 58) = cell m (fp + 56) * cell m (fp + 57))
    (x2 : 1 = cell m (fp + 59) + cell m (fp + 58))
    (x3 : 0 = cell m (fp + 59) * cell m (fp + 56))
    (z : cell m (fp + 58) = 0)
    (a2 : cell m (cell m (fp + 60) + 2) = cell m (fp + 3))
    (_ : In m (cell m (fp + 60) + 2))
    (a3 : cell m (cell m (fp + 60) + 3) = cell m (fp + 45))
    (_ : In m (cell m (fp + 60) + 3))
    (a4 : cell m (cell m (fp + 60) + 4) = cell m (fp + 8))
    (_ : In m (cell m (fp + 60) + 4))
    (a5 : cell m (cell m (fp + 60) + 5) = cell m (fp + 55))
    (_ : In m (cell m (fp + 60) + 5))
    (a6 : cell m (cell m (fp + 60) + 6) = cell m (fp + 12))
    (_ : In m (cell m (fp + 60) + 6))
    (a7 : cell m (cell m (fp + 60) + 7) = cell m (fp + 49))
    (_ : In m (cell m (fp + 60) + 7))
    (k : MerkleHeight.Spec permute m H a c w (cell m (fp + 60)))
    (mem : (H, a, c, w) ∈ heights := by decide) : Met1 permute m heights fp :=
  met1_of permute m heights mem x0 x1 x2 x3 z a2 a3 a4 a5 a6 a7 k

theorem met1_oz {H a c : ℕ} {w : F} {h0 : F}
    (_ : m.size ≤ 2 ^ 26) (_ : ef m 32 = 1) (b : ℕ) (_ : b < 31)
    (_ : cell m (fp + 10) = natToF b) (kf : ℕ) (_ : kf < 10)
    (_ : cell m (fp + 5) = natToF kf)
    (_ : cell m (fp + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 6) = natToF k)
    (_ : cell m (fp + 14) = cell m (fp + 56) + h0)
    (_ : cell m (fp + 58) = cell m (fp + 56) * cell m (fp + 57))
    (_ : 1 = cell m (fp + 59) + cell m (fp + 58))
    (_ : 0 = cell m (fp + 59) * cell m (fp + 56))
    (_ : cell m (fp + 58) = 1)
    (x0 : cell m (fp + 14) = cell m (fp + 60) + natToF H)
    (x1 : cell m (fp + 62) = cell m (fp + 60) * cell m (fp + 61))
    (x2 : 1 = cell m (fp + 63) + cell m (fp + 62))
    (x3 : 0 = cell m (fp + 63) * cell m (fp + 60))
    (z : cell m (fp + 62) = 0)
    (a2 : cell m (cell m (fp + 64) + 2) = cell m (fp + 3))
    (_ : In m (cell m (fp + 64) + 2))
    (a3 : cell m (cell m (fp + 64) + 3) = cell m (fp + 45))
    (_ : In m (cell m (fp + 64) + 3))
    (a4 : cell m (cell m (fp + 64) + 4) = cell m (fp + 8))
    (_ : In m (cell m (fp + 64) + 4))
    (a5 : cell m (cell m (fp + 64) + 5) = cell m (fp + 55))
    (_ : In m (cell m (fp + 64) + 5))
    (a6 : cell m (cell m (fp + 64) + 6) = cell m (fp + 12))
    (_ : In m (cell m (fp + 64) + 6))
    (a7 : cell m (cell m (fp + 64) + 7) = cell m (fp + 49))
    (_ : In m (cell m (fp + 64) + 7))
    (k : MerkleHeight.Spec permute m H a c w (cell m (fp + 64)))
    (mem : (H, a, c, w) ∈ heights := by decide) : Met1 permute m heights fp :=
  met1_of permute m heights mem x0 x1 x2 x3 z a2 a3 a4 a5 a6 a7 k

theorem met1_ooz {H a c : ℕ} {w : F} {h0 h1 : F}
    (_ : m.size ≤ 2 ^ 26) (_ : ef m 32 = 1) (b : ℕ) (_ : b < 31)
    (_ : cell m (fp + 10) = natToF b) (kf : ℕ) (_ : kf < 10)
    (_ : cell m (fp + 5) = natToF kf)
    (_ : cell m (fp + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 6) = natToF k)
    (_ : cell m (fp + 14) = cell m (fp + 56) + h0)
    (_ : cell m (fp + 58) = cell m (fp + 56) * cell m (fp + 57))
    (_ : 1 = cell m (fp + 59) + cell m (fp + 58))
    (_ : 0 = cell m (fp + 59) * cell m (fp + 56))
    (_ : cell m (fp + 58) = 1)
    (_ : cell m (fp + 14) = cell m (fp + 60) + h1)
    (_ : cell m (fp + 62) = cell m (fp + 60) * cell m (fp + 61))
    (_ : 1 = cell m (fp + 63) + cell m (fp + 62))
    (_ : 0 = cell m (fp + 63) * cell m (fp + 60))
    (_ : cell m (fp + 62) = 1)
    (x0 : cell m (fp + 14) = cell m (fp + 64) + natToF H)
    (x1 : cell m (fp + 66) = cell m (fp + 64) * cell m (fp + 65))
    (x2 : 1 = cell m (fp + 67) + cell m (fp + 66))
    (x3 : 0 = cell m (fp + 67) * cell m (fp + 64))
    (z : cell m (fp + 66) = 0)
    (a2 : cell m (cell m (fp + 68) + 2) = cell m (fp + 3))
    (_ : In m (cell m (fp + 68) + 2))
    (a3 : cell m (cell m (fp + 68) + 3) = cell m (fp + 45))
    (_ : In m (cell m (fp + 68) + 3))
    (a4 : cell m (cell m (fp + 68) + 4) = cell m (fp + 8))
    (_ : In m (cell m (fp + 68) + 4))
    (a5 : cell m (cell m (fp + 68) + 5) = cell m (fp + 55))
    (_ : In m (cell m (fp + 68) + 5))
    (a6 : cell m (cell m (fp + 68) + 6) = cell m (fp + 12))
    (_ : In m (cell m (fp + 68) + 6))
    (a7 : cell m (cell m (fp + 68) + 7) = cell m (fp + 49))
    (_ : In m (cell m (fp + 68) + 7))
    (k : MerkleHeight.Spec permute m H a c w (cell m (fp + 68)))
    (mem : (H, a, c, w) ∈ heights := by decide) : Met1 permute m heights fp :=
  met1_of permute m heights mem x0 x1 x2 x3 z a2 a3 a4 a5 a6 a7 k

theorem met1_oooz {H a c : ℕ} {w : F} {h0 h1 h2 : F}
    (_ : m.size ≤ 2 ^ 26) (_ : ef m 32 = 1) (b : ℕ) (_ : b < 31)
    (_ : cell m (fp + 10) = natToF b) (kf : ℕ) (_ : kf < 10)
    (_ : cell m (fp + 5) = natToF kf)
    (_ : cell m (fp + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 6) = natToF k)
    (_ : cell m (fp + 14) = cell m (fp + 56) + h0)
    (_ : cell m (fp + 58) = cell m (fp + 56) * cell m (fp + 57))
    (_ : 1 = cell m (fp + 59) + cell m (fp + 58))
    (_ : 0 = cell m (fp + 59) * cell m (fp + 56))
    (_ : cell m (fp + 58) = 1)
    (_ : cell m (fp + 14) = cell m (fp + 60) + h1)
    (_ : cell m (fp + 62) = cell m (fp + 60) * cell m (fp + 61))
    (_ : 1 = cell m (fp + 63) + cell m (fp + 62))
    (_ : 0 = cell m (fp + 63) * cell m (fp + 60))
    (_ : cell m (fp + 62) = 1)
    (_ : cell m (fp + 14) = cell m (fp + 64) + h2)
    (_ : cell m (fp + 66) = cell m (fp + 64) * cell m (fp + 65))
    (_ : 1 = cell m (fp + 67) + cell m (fp + 66))
    (_ : 0 = cell m (fp + 67) * cell m (fp + 64))
    (_ : cell m (fp + 66) = 1)
    (x0 : cell m (fp + 14) = cell m (fp + 68) + natToF H)
    (x1 : cell m (fp + 70) = cell m (fp + 68) * cell m (fp + 69))
    (x2 : 1 = cell m (fp + 71) + cell m (fp + 70))
    (x3 : 0 = cell m (fp + 71) * cell m (fp + 68))
    (z : cell m (fp + 70) = 0)
    (a2 : cell m (cell m (fp + 72) + 2) = cell m (fp + 3))
    (_ : In m (cell m (fp + 72) + 2))
    (a3 : cell m (cell m (fp + 72) + 3) = cell m (fp + 45))
    (_ : In m (cell m (fp + 72) + 3))
    (a4 : cell m (cell m (fp + 72) + 4) = cell m (fp + 8))
    (_ : In m (cell m (fp + 72) + 4))
    (a5 : cell m (cell m (fp + 72) + 5) = cell m (fp + 55))
    (_ : In m (cell m (fp + 72) + 5))
    (a6 : cell m (cell m (fp + 72) + 6) = cell m (fp + 12))
    (_ : In m (cell m (fp + 72) + 6))
    (a7 : cell m (cell m (fp + 72) + 7) = cell m (fp + 49))
    (_ : In m (cell m (fp + 72) + 7))
    (k : MerkleHeight.Spec permute m H a c w (cell m (fp + 72)))
    (mem : (H, a, c, w) ∈ heights := by decide) : Met1 permute m heights fp :=
  met1_of permute m heights mem x0 x1 x2 x3 z a2 a3 a4 a5 a6 a7 k

/-- The leaves are of base elements: folded as such. -/
theorem met2_z {K : F}
    (_ : m.size ≤ 2 ^ 26) (_ : ef m 32 = 1) (b : ℕ) (_ : b < 31)
    (_ : cell m (fp + 10) = natToF b) (kf : ℕ) (_ : kf < 10)
    (_ : cell m (fp + 5) = natToF kf)
    (_ : cell m (fp + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 6) = natToF k)
    (_ : In m (cell m (fp + 74) + 4))
    (x1 : cell m (fp + 77) = cell m (fp + 51) * cell m (fp + 76))
    (x2 : 1 = cell m (fp + 78) + cell m (fp + 77))
    (x3 : 0 = cell m (fp + 78) * cell m (fp + 51))
    (z : cell m (fp + 77) = 0)
    (a2 : cell m (cell m (fp + 79) + 2) = 0)
    (_ : In m (cell m (fp + 79) + 2))
    (a3 : cell m (cell m (fp + 79) + 3) = cell m (fp + 13))
    (_ : In m (cell m (fp + 79) + 3))
    (a4 : cell m (cell m (fp + 79) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 79) + 4))
    (a5 : cell m (cell m (fp + 79) + 5) = cell m (fp + 3))
    (_ : In m (cell m (fp + 79) + 5))
    (a6 : cell m (cell m (fp + 79) + 6) = cell m (fp + 75))
    (_ : In m (cell m (fp + 79) + 6))
    (a7 : cell m (cell m (fp + 79) + 7) = cell m (fp + 6))
    (_ : In m (cell m (fp + 79) + 7))
    (k : Fold.Spec m true K (cell m (fp + 79))) : Met2 permute m heights fp := by
  obtain ⟨k, hk, hf⟩ := k
  rw [a2, zero_add, a5] at hk
  refine ⟨true, by simp [zero_of_test x1 x2 x3 z], k, hk, fun j hj => ?_⟩
  have h := hf j hj
  rwa [a2, zero_add, a3, a4, a6, a7] at h

/-- The leaves are of extension elements: folded as such. -/
theorem met2_o {K : F}
    (_ : m.size ≤ 2 ^ 26) (_ : ef m 32 = 1) (b : ℕ) (_ : b < 31)
    (_ : cell m (fp + 10) = natToF b) (kf : ℕ) (_ : kf < 10)
    (_ : cell m (fp + 5) = natToF kf)
    (_ : cell m (fp + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 6) = natToF k)
    (_ : In m (cell m (fp + 74) + 4))
    (x1 : cell m (fp + 77) = cell m (fp + 51) * cell m (fp + 76))
    (_ : 1 = cell m (fp + 78) + cell m (fp + 77))
    (_ : 0 = cell m (fp + 78) * cell m (fp + 51))
    (o : cell m (fp + 77) = 1)
    (a2 : cell m (cell m (fp + 79) + 2) = 0)
    (_ : In m (cell m (fp + 79) + 2))
    (a3 : cell m (cell m (fp + 79) + 3) = cell m (fp + 13))
    (_ : In m (cell m (fp + 79) + 3))
    (a4 : cell m (cell m (fp + 79) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 79) + 4))
    (a5 : cell m (cell m (fp + 79) + 5) = cell m (fp + 3))
    (_ : In m (cell m (fp + 79) + 5))
    (a6 : cell m (cell m (fp + 79) + 6) = cell m (fp + 75))
    (_ : In m (cell m (fp + 79) + 6))
    (a7 : cell m (cell m (fp + 79) + 7) = cell m (fp + 6))
    (_ : In m (cell m (fp + 79) + 7))
    (k : Fold.Spec m false K (cell m (fp + 79))) : Met2 permute m heights fp := by
  obtain ⟨k, hk, hf⟩ := k
  rw [a2, zero_add, a5] at hk
  have nz : cell m (fp + 51) ≠ 0 := fun h => by rw [x1, h, zero_mul] at o; exact zero_ne_one o
  refine ⟨false, by simp [nz], k, hk, fun j hj => ?_⟩
  have h := hf j hj
  rwa [a2, zero_add, a3, a4, a6, a7] at h

theorem of {h0 : F}
    (_ : m.size ≤ 2 ^ 26) (_ : ef m 32 = 1) (b : ℕ) (hb : b < 31)
    (hbits : cell m (fp + 10) = natToF b) (kf : ℕ) (hkf : kf < 10)
    (hf : cell m (fp + 5) = natToF kf)
    (_ : cell m (fp + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 6) = natToF k)
    (x0 : cell m (fp + 7) = cell m (fp + 14) + cell m (fp + 5))
    (g2 : cell m (cell m (fp + 16) + 2) = cell m (fp + 2))
    (_ : In m (cell m (fp + 16) + 2))
    (_ : cell m (cell m (fp + 16) + 3) = cell m (fp + 10))
    (_ : In m (cell m (fp + 16) + 3))
    (gk : Ground permute m b (cell m (cell m (fp + 16) + 2)) (cell m (cell m (fp + 16) + 4)))
    (g4 : cell m (cell m (fp + 16) + 4) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 4))
    (s2 : cell m (cell m (fp + 17) + 2) = cell m (fp + 3))
    (_ : In m (cell m (fp + 17) + 2))
    (dec : Dec (cells m (cell m (cell m (fp + 17) + 3)) 9) (cell m (cell m (fp + 17) + 2)))
    (s3 : cell m (cell m (fp + 17) + 3) = cell m (fp + 18))
    (_ : In m (cell m (fp + 17) + 3))
    (d0 : cell m (cell m (fp + 18)) = cell m (fp + 19))
    (_ : In m (cell m (fp + 18)))
    (e20 : cell m (fp + 20) = 32 * cell m (fp + 19))
    (d1 : cell m (cell m (fp + 18) + 1) = cell m (fp + 21))
    (_ : In m (cell m (fp + 18) + 1))
    (e22 : cell m (fp + 22) = 16 * cell m (fp + 21))
    (e23 : cell m (fp + 23) = cell m (fp + 20) + cell m (fp + 22))
    (d2 : cell m (cell m (fp + 18) + 2) = cell m (fp + 24))
    (_ : In m (cell m (fp + 18) + 2))
    (e25 : cell m (fp + 25) = 8 * cell m (fp + 24))
    (e26 : cell m (fp + 26) = cell m (fp + 23) + cell m (fp + 25))
    (d3 : cell m (cell m (fp + 18) + 3) = cell m (fp + 27))
    (_ : In m (cell m (fp + 18) + 3))
    (e28 : cell m (fp + 28) = 4 * cell m (fp + 27))
    (e29 : cell m (fp + 29) = cell m (fp + 26) + cell m (fp + 28))
    (d4 : cell m (cell m (fp + 18) + 4) = cell m (fp + 30))
    (_ : In m (cell m (fp + 18) + 4))
    (e31 : cell m (fp + 31) = 2 * cell m (fp + 30))
    (e32 : cell m (fp + 32) = cell m (fp + 29) + cell m (fp + 31))
    (d5 : cell m (cell m (fp + 18) + 5) = cell m (fp + 33))
    (_ : In m (cell m (fp + 18) + 5))
    (e34 : cell m (fp + 34) = cell m (fp + 32) + cell m (fp + 33))
    (d6 : cell m (cell m (fp + 18) + 6) = cell m (fp + 35))
    (_ : In m (cell m (fp + 18) + 6))
    (e36 : 1 = cell m (fp + 36) + cell m (fp + 35))
    (d7 : cell m (cell m (fp + 18) + 7) = cell m (fp + 37))
    (_ : In m (cell m (fp + 18) + 7))
    (e38 : 1 = cell m (fp + 38) + cell m (fp + 37))
    (e39 : cell m (fp + 39) = cell m (fp + 36) * cell m (fp + 38))
    (d8 : cell m (cell m (fp + 18) + 8) = cell m (fp + 40))
    (_ : In m (cell m (fp + 18) + 8))
    (e41 : 1 = cell m (fp + 41) + cell m (fp + 40))
    (e42 : cell m (fp + 42) = cell m (fp + 39) * cell m (fp + 41))
    (e43 : 1 = cell m (fp + 43) + cell m (fp + 42))
    (e44 : cell m (fp + 44) = cell m (fp + 34) + cell m (fp + 43))
    (_ : cell m (fp + 47) = 4 * cell m (fp + 44))
    (k : ℕ) (lt65 : k < 65) (ek : cell m (fp + 44) = natToF k)
    (sampled : Sampled permute m k (cell m (fp + 15)) (cell m (fp + 11)) (cell m (fp + 45)))
    (b4 : cell m (fp + 4) = cell m (fp + 51) + 1)
    (_ : cell m (fp + 53) = cell m (fp + 51) * cell m (fp + 52))
    (_ : 1 = cell m (fp + 54) + cell m (fp + 53))
    (_ : 0 = cell m (fp + 54) * cell m (fp + 51))
    (met : Met permute m heights fp)
    (n8 : cell m (fp + 50) = 8 * cell m (fp + 55))
    (_ : cell m (fp + 14) = cell m (fp + 56) + h0)
    (_ : cell m (fp + 58) = cell m (fp + 56) * cell m (fp + 57))
    (_ : 1 = cell m (fp + 59) + cell m (fp + 58))
    (_ : 0 = cell m (fp + 59) * cell m (fp + 56))
    (met1 : Met1 permute m heights fp)
    (_ : cell m (fp + 73) = 5 * cell m (fp + 3))
    (q2 : cell m (cell m (fp + 74) + 2) = cell m (fp + 9))
    (_ : In m (cell m (fp + 74) + 2))
    (_ : cell m (cell m (fp + 74) + 3) = cell m (fp + 5))
    (_ : In m (cell m (fp + 74) + 3))
    (eq : EqTable m kf (cell m (cell m (fp + 74) + 2)) (cell m (cell m (fp + 74) + 4)))
    (q4 : cell m (cell m (fp + 74) + 4) = cell m (fp + 75))
    (_ : In m (cell m (fp + 74) + 4))
    (_ : cell m (fp + 77) = cell m (fp + 51) * cell m (fp + 76))
    (_ : 1 = cell m (fp + 78) + cell m (fp + 77))
    (_ : 0 = cell m (fp + 78) * cell m (fp + 51))
    (met2 : Met2 permute m heights fp) : Spec permute m heights fp := by
  obtain ⟨lt, e44⟩ := total m s2 dec s3 d0 e20 d1 e22 e23 d2 e25 e26 d3 e28 e29 d4 e31 e32 d5 e34 d6 e36 d7 e38 e39 d8 e41 e42 e43 e44
  have hk : k = ((cell m (fp + 3)).val + 7) / 8 :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (ek.symm.trans e44)
  rw [hk] at sampled
  obtain ⟨H, a, c, w, n, mem, hn, h14, h55, k1, hk1, batch⟩ := met1
  obtain ⟨be, hbe, k2, hk2, folds⟩ := met2
  have e3 : cell m (fp + 3) = natToF (cell m (fp + 3)).val := (natToF_val_self _).symm
  have le1 := le_of_natToF (Nat.lt_trans lt (by decide)) (hk1.symm.trans e3)
  have le2 := le_of_natToF (Nat.lt_trans lt (by decide)) (hk2.symm.trans e3)
  rw [g2, g4] at gk
  rw [q2, q4] at eq
  refine ⟨b, _, kf, H, a, c, n, w, _, _, _, be, hb, hkf, hbits, gk, e3, lt, sampled,
    hbe.trans (by rw [b4]; exact add_eq_right.symm), mem, hn, by rw [x0, h14], ?_,
    fun j hj => batch j (by omega), hf, eq, fun j hj => folds j (by omega)⟩
  rw [← h55, ← n8]
  cases be with
  | true =>
    rcases met with ⟨_, e⟩ | ⟨nz, _⟩
    · rw [e]
      exact (one_mul _).symm
    · exact absurd (hbe.mp rfl) nz
  | false =>
    rcases met with ⟨z, _⟩ | ⟨_, e⟩
    · exact absurd (hbe.mpr z) Bool.false_ne_true
    · exact e

end Stir

end ZkGuest
