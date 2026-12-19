module

public import ZkLeanVM.Fs.Potential

@[expose] public section

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Rpm

variable {ε : ℚ} {n N : ℕ}

theorem fsDelta_mono (hN : N < stateCount) (le : n ≤ N) :
    fsDelta ε n ≤ fsDelta ε N := by
  have h : (n : ℚ) ≤ N := Nat.cast_le.mpr le
  have pos := sub_pos.mpr (Nat.cast_lt.mpr hN : (N : ℚ) < stateCount)
  exact add_le_add (add_le_add (add_le_add le_rfl (failF_mono hN le)) (failI_mono hN le))
    (div_mono h (by positivity) pos (sub_le_sub_left h _))

theorem overhead_mono (hN : N < stateCount) (le : n ≤ N) (T : ℕ) :
    fsDelta ε n + moveDelta T n ≤ fsDelta ε N + moveDelta T N := by
  have h : (n : ℚ) ≤ N := Nat.cast_le.mpr le
  have pos := sub_pos.mpr (Nat.cast_lt.mpr hN : (N : ℚ) < stateCount)
  exact add_le_add (fsDelta_mono hN le)
    (add_le_add (div_mono le_rfl (by positivity) pos (sub_le_sub_left h _)) (failI_mono hN le))

end ZkLeanVM.Fs
