module

public import ZkGuest.ReaderFeed

@[expose] public section

/-! The compiled column reads use one, two or thirteen values. Each final rate block is zero padded. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fs arg mid a new : F} {b d : Bool} {r : ℕ} {ks : List ℕ} {tail : Prop} {ys : List EF}

theorem Feed.take1 (src : cell m (arg + 2) = fs)
    (read : Receipt Poseidon.permute m 1 (cell m (arg + 2)) (cell m (arg + 3)) (cell m (arg + 4)))
    (out : cell m (arg + 3) = mid ∧ cell m (arg + 4) = a ∧
      cell m (a + 5) = 0 ∧
      cell m (a + 6) = 0 ∧
      cell m (a + 7) = 0 ∧ tail)
    (more : Feed m ks mid new true d r ys) :
    Feed m (1 :: ks) fs new b d (8 + r) (efs m a 1 ++ ys) := by
  obtain ⟨sponge, data, h5, h6, h7, _⟩ := out
  rw [src, sponge, data] at read
  have bound := read.2
  rw [read.1.1] at bound
  refine Feed.cons (receive (n := 1) (k := 0) (by decide) read.1 ?_) (by simp [efs]) bound more
  intro i lo hi
  interval_cases i
  · exact h5
  · exact h6
  · exact h7

theorem Feed.take2 (src : cell m (arg + 2) = fs)
    (read : Receipt Poseidon.permute m 2 (cell m (arg + 2)) (cell m (arg + 3)) (cell m (arg + 4)))
    (out : cell m (arg + 3) = mid ∧ cell m (arg + 4) = a ∧
      cell m (a + 10) = 0 ∧
      cell m (a + 11) = 0 ∧
      cell m (a + 12) = 0 ∧
      cell m (a + 13) = 0 ∧
      cell m (a + 14) = 0 ∧
      cell m (a + 15) = 0 ∧ tail)
    (more : Feed m ks mid new true d r ys) :
    Feed m (2 :: ks) fs new b d (16 + r) (efs m a 2 ++ ys) := by
  obtain ⟨sponge, data, h10, h11, h12, h13, h14, h15, _⟩ := out
  rw [src, sponge, data] at read
  have bound := read.2
  rw [read.1.1] at bound
  refine Feed.cons (receive (n := 2) (k := 1) (by decide) read.1 ?_) (by simp [efs]) bound more
  intro i lo hi
  interval_cases i
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15

theorem Feed.take13 (src : cell m (arg + 2) = fs)
    (read : Receipt Poseidon.permute m 9 (cell m (arg + 2)) (cell m (arg + 3)) (cell m (arg + 4)))
    (out : cell m (arg + 3) = mid ∧ cell m (arg + 4) = a ∧
      cell m (a + 65) = 0 ∧
      cell m (a + 66) = 0 ∧
      cell m (a + 67) = 0 ∧
      cell m (a + 68) = 0 ∧
      cell m (a + 69) = 0 ∧
      cell m (a + 70) = 0 ∧
      cell m (a + 71) = 0 ∧ tail)
    (more : Feed m ks mid new true d r ys) :
    Feed m (13 :: ks) fs new b d (72 + r) (efs m a 13 ++ ys) := by
  obtain ⟨sponge, data, h65, h66, h67, h68, h69, h70, h71, _⟩ := out
  rw [src, sponge, data] at read
  have bound := read.2
  rw [read.1.1] at bound
  refine Feed.cons (receive (n := 13) (k := 8) (by decide) read.1 ?_) (by simp [efs]) bound more
  intro i lo hi
  interval_cases i
  · exact h65
  · exact h66
  · exact h67
  · exact h68
  · exact h69
  · exact h70
  · exact h71

end ZkGuest.Reader
