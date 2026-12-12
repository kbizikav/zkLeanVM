module

public import ZkGuest.Loop

@[expose] public section

/-!
# Loops that count

A loop of the guest's whose frame has a counter at 2 and a bound among the cells its turns
leave as they are: what its turns show, by the counter's value.
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

theorem val_natToF {x : ℕ} (h : x < P) : (natToF x).val = x := Nat.mod_eq_of_lt h

/-- What is left of a count that is a sum. -/
theorem eq_natToF_sub {a b : ℕ} {x : F} (hb : b ≤ a) (h : natToF a = x + natToF b) :
    x = natToF (a - b) := by
  have e : natToF a = natToF (a - b) + natToF b := by
    rw [← natToF_add]
    congr 1
    omega
  exact add_right_cancel (h.symm.trans e)

/-- **A turn of a loop that counts**: `T` of the frame; the next turn's, at `K`, has the counter
one on and the cells `consts` as they are. -/
def Counts (m : Memory) (K : F) (consts : List F) (T : F → Prop) (fp : F) : Prop :=
  T fp ∧ cell m (cell m (fp + K) + 2) = cell m (fp + 2) + 1
    ∧ ∀ c ∈ consts, cell m (cell m (fp + K) + c) = cell m (fp + c)

/-- **What such a loop leaves**: `R` of each value of the counter up to the bound, the cell `n`
of the frame, if a turn's `T` gives `R` of its counter. -/
theorem counts_spec {m : Memory} {K n : F} {consts : List F} {T R : F → Prop} {fp : F}
    (hn : n ∈ consts)
    (hT : ∀ g, (∀ c ∈ consts, cell m (g + c) = cell m (fp + c)) → T g → R (cell m (g + 2)))
    (h : ∃ k, (∀ j < k, Counts m K consts T ((fun fp => cell m (fp + K))^[j] fp))
      ∧ cell m ((fun fp => cell m (fp + K))^[k] fp + 2)
        = cell m ((fun fp => cell m (fp + K))^[k] fp + n)) :
    ∃ k, cell m (fp + n) = cell m (fp + 2) + natToF k
      ∧ ∀ j < k, R (cell m (fp + 2) + natToF j) := by
  obtain ⟨k, fr, h0, nx, hb, he⟩ := frames (body := Counts m K consts T)
    (exit := fun g => cell m (g + 2) = cell m (g + n)) h
  subst h0
  have nx : ∀ j, cell m (fr j + K) = fr (j + 1) := nx
  have h2 : ∀ j ≤ k, cell m (fr j + 2) = cell m (fr 0 + 2) + natToF j :=
    iter_count (f := fun j => cell m (fr j + 2)) fun j hj => by
      show cell m (fr (j + 1) + 2) = cell m (fr j + 2) + 1
      rw [← nx]
      exact (hb j hj).2.1
  have hc : ∀ c ∈ consts, ∀ j ≤ k, cell m (fr j + c) = cell m (fr 0 + c) := fun c hc =>
    iter_const (f := fun j => cell m (fr j + c)) fun j hj => by
      show cell m (fr (j + 1) + c) = cell m (fr j + c)
      rw [← nx]
      exact (hb j hj).2.2 c hc
  refine ⟨k, ?_, fun j hj => ?_⟩
  · rw [← hc n hn k le_rfl, ← h2 k le_rfl]
    exact he.symm
  · rw [← h2 j hj.le]
    exact hT (fr j) (fun c h => hc c h j hj.le) (hb j hj).1

end ZkGuest
