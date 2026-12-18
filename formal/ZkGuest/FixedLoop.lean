module

public import ZkGuest.Count

@[expose] public section

/-! A fixed bound is an immediate in the bytecode. The loop may stop only after it has visited every index below that bound, including when its counter wraps. -/

namespace ZkGuest.FixedLoop

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable (m : Memory) (n : ℕ) (K : F) (arity : ℕ)

def args (fp : F) (j : Fin arity) := cell m (fp + natToF (3 + j.val))

def Exit (_K : F) (r : ℕ) (_turn : (Fin r → F) → F → Prop) (fp : F) :=
  cell m (fp + 2) = natToF n

def Body (_n : ℕ) (frame : F) (r : ℕ) (t : (Fin r → F) → F → Prop) (fp : F) :=
  t (args m r fp) (cell m (fp + 2)) ∧
    cell m (cell m (fp + frame) + 2) = cell m (fp + 2) + 1 ∧
    args m r (cell m (fp + frame)) = args m r fp

def Spec (_K : F) (r : ℕ) (t : (Fin r → F) → F → Prop) (fp : F) :=
  n < P → cell m (fp + 2) = 0 → ∀ j < n, t (args m r fp) (natToF j)

variable (turn : (Fin arity → F) → F → Prop) {fp : F}

theorem exit_z (a : cell m (fp + 2) = cell m (fp + natToF (3 + arity)) + natToF n)
    (b : cell m (fp + natToF (5 + arity)) =
      cell m (fp + natToF (3 + arity)) * cell m (fp + natToF (4 + arity)))
    (c : 1 = cell m (fp + natToF (6 + arity)) + cell m (fp + natToF (5 + arity)))
    (e : 0 = cell m (fp + natToF (6 + arity)) * cell m (fp + natToF (3 + arity)))
    (z : cell m (fp + natToF (5 + arity)) = 0) :
    Exit m n K arity turn fp := eq_of_test a b c e z

theorem body_o {v : F}
    (h : turn (args m arity fp) (cell m (fp + 2)))
    (next : v = cell m (fp + 2) + 1)
    (count : cell m (cell m (fp + K) + 2) = v)
    (same : args m arity (cell m (fp + K)) = args m arity fp) :
    Body m n K arity turn fp := ⟨h, count.trans next, same⟩

theorem spec (h : ∃ k, (∀ j < k, Body m n K arity turn ((fun f => cell m (f + K))^[j] fp))
    ∧ Exit m n K arity turn ((fun f => cell m (f + K))^[k] fp)) : Spec m n K arity turn fp := by
  obtain ⟨k, fr, rfl, nx, hb, he⟩ := frames (body := Body m n K arity turn)
    (exit := Exit m n K arity turn) h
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
  have same : args m arity (fr j) = args m arity (fr 0) := by
    funext a
    refine iter_const (k := k) (f := fun i => args m arity (fr i) a) (fun i hi => ?_) j lt.le
    show args m arity (fr (i + 1)) a = _
    rw [← nx]
    exact congrFun (hb i hi).2.2 a
  rw [← same, ← num j lt.le]
  exact (hb j lt).1

end ZkGuest.FixedLoop
