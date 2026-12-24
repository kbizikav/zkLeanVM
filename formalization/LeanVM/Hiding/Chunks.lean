module

public import LeanVMStatement.Verifier.Merkle

@[expose] public section

/-!
# The chunks of a leaf

A list whose length is a multiple of eight splits into chunks of eight; its last chunk is the
sponge's first, as the sponge takes the chunks last to first.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Verifier

theorem chunks8_nil : chunks8 [] = [] := by
  rw [chunks8]; rfl

theorem chunks8_eight {xs : List F} (h : xs.length = 8) : chunks8 xs = [xs] := by
  rw [chunks8, dite_eq_left (by simp [rate, h])]
  have : xs.isEmpty = false := by
    cases xs with
    | nil => simp at h
    | cons _ _ => rfl
  rw [this]
  rfl

theorem chunks8_long {xs : List F} (h : 8 < xs.length) :
    chunks8 xs = xs.take 8 :: chunks8 (xs.drop 8) := by
  rw [chunks8, dite_eq_right (by simp [rate]; omega)]
  rfl

/-- A last chunk of eight stays one chunk. -/
theorem chunks8_append (xs : List F) (h : xs.length = 8) :
    ∀ (n : Nat) (ys : List F), ys.length = 8 * n → chunks8 (ys ++ xs) = chunks8 ys ++ [xs]
  | 0, ys, hy => by
    rw [List.length_eq_zero_iff.mp (show ys.length = 0 by omega), List.nil_append,
      chunks8_eight h, chunks8_nil]
    rfl
  | n + 1, ys, hy => by
    rw [chunks8_long (by simp [h]; omega), List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega),
      chunks8_append xs h n (ys.drop 8) (by simp; omega)]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hd : ys.drop 8 = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd, chunks8_nil, chunks8_eight (by omega), List.take_of_length_le (by omega)]
      rfl
    · rw [chunks8_long (xs := ys) (by omega)]
      rfl

theorem chunks8_length : ∀ (n : Nat) (ys : List F), ys.length = 8 * n →
    (∀ c ∈ chunks8 ys, c.length = 8) ∧ (chunks8 ys).length = n
  | 0, ys, hy => by
    rw [List.length_eq_zero_iff.mp (show ys.length = 0 by omega), chunks8_nil]
    simp
  | n + 1, ys, hy => by
    have ih := chunks8_length n (ys.drop 8) (by simp; omega)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [chunks8_eight (by omega)]
      simp [hy]
    · rw [chunks8_long (by omega)]
      refine ⟨fun c hc => ?_, by simp [ih.2]⟩
      rcases List.mem_cons.mp hc with hc | hc
      · rw [hc]; simp; omega
      · exact ih.1 c hc

/-- The sponge's chunks of a list of `8 * (n + 1)` elements: its last eight, then the chunks of
the rest, last to first. -/
theorem chunks8_reverse (n : Nat) (xs : List F) (h : xs.length = 8 * (n + 1)) :
    (chunks8 xs).reverse = xs.drop (8 * n) :: (chunks8 (xs.take (8 * n))).reverse := by
  have hx : xs = xs.take (8 * n) ++ xs.drop (8 * n) := (List.take_append_drop _ _).symm
  conv => lhs; rw [hx]
  rw [chunks8_append _ (by simp; omega) n _ (by simp; omega), List.reverse_append]
  rfl

end LeanVM.Hiding
