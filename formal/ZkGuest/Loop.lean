module

public import ZkGuest.Chain
public import ZkLeanVM.Guest.Bits

@[expose] public section

/-!
# A loop's turns

What `loop_of` gives of a loop is its frames, one a turn; here is what is said of them all the
same way: what a turn leaves as it is, what it counts, and that cells a stride apart which are
all in the memory are no more than the memory has, which bounds the turns.
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

/-- A loop's frames, in a row. -/
theorem frames {next : F → F} {body exit : F → Prop} {fp : F}
    (h : ∃ k, (∀ j < k, body (next^[j] fp)) ∧ exit (next^[k] fp)) :
    ∃ (k : ℕ) (fr : ℕ → F), fr 0 = fp ∧ (∀ j, next (fr j) = fr (j + 1))
      ∧ (∀ j < k, body (fr j)) ∧ exit (fr k) :=
  let ⟨k, hb, he⟩ := h
  ⟨k, fun j => next^[j] fp, rfl, fun j => (Function.iterate_succ_apply' next j fp).symm, hb, he⟩

/-- What each turn leaves as it is. -/
theorem iter_const {α : Type} {f : ℕ → α} {k : ℕ} (h : ∀ j < k, f (j + 1) = f j) :
    ∀ j ≤ k, f j = f 0
  | 0, _ => rfl
  | j + 1, hj => (h j (by omega)).trans (iter_const h j (by omega))

/-- What each turn adds one to. -/
theorem iter_count {f : ℕ → F} {k : ℕ} (h : ∀ j < k, f (j + 1) = f j + 1) :
    ∀ j ≤ k, f j = f 0 + natToF j
  | 0, _ => by rw [show natToF 0 = (0 : F) from rfl, add_zero]
  | j + 1, hj => by rw [h j (by omega), iter_count h j (by omega), add_assoc, natToF_succ]

/-- The test of a value against zero, by an inverse that is given: it is zero on the side the
jump is not taken. -/
theorem zero_of_test {t u v w : F} (_ : u = t * v) (h2 : 1 = w + u) (h3 : 0 = w * t)
    (hz : u = 0) : t = 0 := by
  rw [hz, add_zero] at h2
  rw [← h2, one_mul] at h3
  exact h3.symm

/-- The test a loop makes of two values (`x != y`): they are equal on the side that leaves. -/
theorem eq_of_test {x y t u v w : F} (h0 : x = t + y) (h1 : u = t * v) (h2 : 1 = w + u)
    (h3 : 0 = w * t) (hz : u = 0) : x = y := by
  rw [h0, zero_of_test h1 h2 h3 hz, zero_add]

/-- Cells a stride apart that are all in the memory are no more than the memory has. -/
theorem count_le {m : Memory} {a c : F} (hc : c ≠ 0) (hm : m.size < P) {k : ℕ}
    (h : ∀ j < k, In m (a + c * natToF j)) : k ≤ m.size := by
  by_contra hk
  have inj : Function.Injective fun j : Fin (m.size + 1) =>
      (⟨(a + c * natToF j.val).val, h j.val (by omega)⟩ : Fin m.size) := by
    intro i j e
    have e' : a + c * natToF i.val = a + c * natToF j.val := Fin.ext (Fin.mk.inj e)
    exact Fin.ext (natToF_inj (by omega) (by omega) (mul_left_cancel₀ hc (add_left_cancel e')))
  have := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at this
  omega

end ZkGuest
