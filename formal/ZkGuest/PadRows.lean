module

public import ZkGuest.Count
public import ZkGuest.Arith

@[expose] public section

/-! The guest allocates complete rows of 32 weights. A wrapped counter still has to traverse the first 56 rows before it can exit. -/

namespace ZkGuest.PadRows

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable (m : Memory)

def Columns (base pads scale offset : F) (i : ℕ) : Prop :=
  ∀ j, i ≤ j → j < 32 →
    ef m (pads + 5 * (offset + natToF j)) = ef m (base + natToF (5 * j)) * ef m scale

namespace Columns

variable {m} {base pads scale offset u d v w : F} {i : ℕ}

theorem last : Columns m base pads scale offset 32 := fun _ h j => by omega

theorem step (a : u = base + natToF (5 * i)) (b : d = offset + natToF i) (c : v = 5 * d)
    (p : w = pads + v) (e : ef m w = ef m u * ef m scale)
    (rest : Columns m base pads scale offset (i + 1)) : Columns m base pads scale offset i := by
  intro j le hj
  rcases le.eq_or_lt with rfl | lt
  · rwa [p, c, b, a] at e
  · exact rest j lt hj

theorem first (c : v = 5 * offset) (p : w = pads + v) (e : ef m w = ef m base * ef m scale)
    (rest : Columns m base pads scale offset 1) : Columns m base pads scale offset 0 := by
  exact step (by rw [Nat.mul_zero, natToF_zero, add_zero]) (by rw [natToF_zero, add_zero]) c p e rest

end Columns

def Row (base pads rows scale r : F) :=
  ∀ j < 32, ef m (pads + 5 * (32 * r + natToF j)) =
    ef m (base + natToF (5 * j)) * (ef m (rows + 5 * r) * ef m scale)

def Exit (_ fp : F) := cell m (fp + 2) = 56

def Body (K fp : F) :=
  Counts m K [3, 4, 5, 6] (fun f => Row m (cell m (f + 3)) (cell m (f + 4))
    (cell m (f + 5)) (cell m (f + 6)) (cell m (f + 2))) fp

def Spec (_ fp : F) :=
  cell m (fp + 2) = 0 → ∀ j < 56,
    Row m (cell m (fp + 3)) (cell m (fp + 4))
      (cell m (fp + 5)) (cell m (fp + 6)) (natToF j)

variable (K : F) {fp : F}

theorem exit_z (a : cell m (fp + 2) = cell m (fp + 7) + 56)
    (b : cell m (fp + 9) = cell m (fp + 7) * cell m (fp + 8))
    (c : 1 = cell m (fp + 10) + cell m (fp + 9))
    (e : 0 = cell m (fp + 10) * cell m (fp + 7)) (z : cell m (fp + 9) = 0) :
    Exit m K fp := eq_of_test a b c e z

theorem body_o (stride : cell m (fp + 12) = 5 * cell m (fp + 2))
    (row : cell m (fp + 11) = cell m (fp + 5) + cell m (fp + 12))
    (ptr : cell m (fp + 13) = fp + 14)
    (value : ef m (fp + 14) = ef m (cell m (fp + 11)) * ef m (cell m (fp + 6)))
    (offset : cell m (fp + 20) = 32 * cell m (fp + 2))
    (cols : Columns m (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 13)) (cell m (fp + 20)) 0)
    (next : cell m (fp + 146) = cell m (fp + 2) + 1)
    (count : cell m (cell m (fp + K) + 2) = cell m (fp + 146))
    (a : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (b : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (c : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (d : cell m (cell m (fp + K) + 6) = cell m (fp + 6)) : Body m K fp := by
  refine ⟨?_, count.trans next, ?_⟩
  · intro j hj
    have e := cols j (Nat.zero_le _) hj
    rwa [offset, ptr, value, row, stride] at e
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m K ((fun f => cell m (f + K))^[j] fp))
    ∧ Exit m K ((fun f => cell m (f + K))^[k] fp)) : Spec m K fp := by
  obtain ⟨k, fr, rfl, nx, hb, he⟩ := frames (body := Body m K) (exit := Exit m K) h
  intro start j hj
  have num : ∀ i ≤ k, cell m (fr i + 2) = cell m (fr 0 + 2) + natToF i :=
    iter_count (f := fun i => cell m (fr i + 2)) fun i hi => by
      show cell m (fr (i + 1) + 2) = _
      rw [← nx]
      exact (hb i hi).2.1
  simp only [start, zero_add] at num
  have lt : j < k := by
    by_contra! le
    have eq : k = 56 := natToF_inj (by unfold P; omega) (by decide) ((num k le_rfl).symm.trans he)
    omega
  have same (a : F) (ha : a ∈ [3, 4, 5, 6]) : cell m (fr j + a) = cell m (fr 0 + a) := by
    refine iter_const (k := k) (f := fun i => cell m (fr i + a)) (fun i hi => ?_) j lt.le
    show cell m (fr (i + 1) + a) = _
    rw [← nx]
    exact (hb i hi).2.2 a ha
  rw [← same 3 (by simp), ← same 4 (by simp), ← same 5 (by simp), ← same 6 (by simp), ← num j lt.le]
  exact (hb j lt).1

end ZkGuest.PadRows
