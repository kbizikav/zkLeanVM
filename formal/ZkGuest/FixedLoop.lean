module

public import ZkGuest.Count

@[expose] public section

/-! A fixed bound is an immediate in the bytecode. The loop may stop only after it has visited every index below that bound, including when its counter wraps. -/

namespace ZkGuest.FixedLoop

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable (m : Memory) (n : ℕ) (K : F) (turn : F → F → F → F → Prop)

def Exit (_K : F) (_turn : F → F → F → F → Prop) (fp : F) :=
  cell m (fp + 2) = natToF n

def Body (_n : ℕ) (frame : F) (t : F → F → F → F → Prop) (fp : F) :=
  Counts m frame [3, 4, 5] (fun f => t (cell m (f + 3)) (cell m (f + 4))
    (cell m (f + 5)) (cell m (f + 2))) fp

def Spec (_K : F) (t : F → F → F → F → Prop) (fp : F) :=
  n < P → cell m (fp + 2) = 0 → ∀ j < n, t (cell m (fp + 3)) (cell m (fp + 4))
    (cell m (fp + 5)) (natToF j)

variable {fp : F}

theorem exit_z (a : cell m (fp + 2) = cell m (fp + 6) + natToF n)
    (b : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (c : 1 = cell m (fp + 9) + cell m (fp + 8))
    (e : 0 = cell m (fp + 9) * cell m (fp + 6)) (z : cell m (fp + 8) = 0) :
    Exit m n K turn fp := eq_of_test a b c e z

theorem body_o {v : F}
    (h : turn (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5)) (cell m (fp + 2)))
    (next : v = cell m (fp + 2) + 1)
    (count : cell m (cell m (fp + K) + 2) = v)
    (a : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (b : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (c : cell m (cell m (fp + K) + 5) = cell m (fp + 5)) : Body m n K turn fp := by
  refine ⟨h, count.trans next, ?_⟩
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m n K turn ((fun f => cell m (f + K))^[j] fp))
    ∧ Exit m n K turn ((fun f => cell m (f + K))^[k] fp)) : Spec m n K turn fp := by
  obtain ⟨k, fr, rfl, nx, hb, he⟩ := frames (body := Body m n K turn) (exit := Exit m n K turn) h
  intro small start j hj
  have num : ∀ i ≤ k, cell m (fr i + 2) = cell m (fr 0 + 2) + natToF i :=
    iter_count (f := fun i => cell m (fr i + 2)) fun i hi => by
      show cell m (fr (i + 1) + 2) = _
      rw [← nx]
      exact (hb i hi).2.1
  simp only [start, zero_add] at num
  have lt : j < k := by
    by_contra! le
    have eq : k = n := natToF_inj (by omega) small ((num k le_rfl).symm.trans he)
    omega
  have same (a : F) (ha : a ∈ [3, 4, 5]) : cell m (fr j + a) = cell m (fr 0 + a) := by
    refine iter_const (k := k) (f := fun i => cell m (fr i + a)) (fun i hi => ?_) j lt.le
    show cell m (fr (i + 1) + a) = _
    rw [← nx]
    exact (hb i hi).2.2 a ha
  rw [← same 3 (by simp), ← same 4 (by simp), ← same 5 (by simp), ← num j lt.le]
  exact (hb j lt).1

end ZkGuest.FixedLoop
