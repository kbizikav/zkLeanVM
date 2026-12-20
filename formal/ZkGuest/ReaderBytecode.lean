module

public import ZkGuest.Records
public import ZkLeanVM.Layout
public import ZkGuest.ReaderGkrStep

@[expose] public section

/-! The returned bytecode claim at the unmasked LogUp call. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain

theorem efs_add (m : Memory) (a : F) (i j : ℕ) :
    efs m a (i + j) = efs m a i ++ efs m (a + natToF (5 * i)) j := by
  simp only [efs, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, Nat.mul_add, natToF_add, add_assoc]

theorem last_efs (m : Memory) (a : F) (i j : ℕ) :
    lastN (efs m a (i + j)) j = efs m (a + natToF (5 * i)) j := by
  have len (p : F) (k : ℕ) : (efs m p k).length = k := by simp [efs]
  rw [lastN, len, Nat.add_sub_cancel, efs_add, List.drop_left' (len _ _)]

variable {m : Memory} {fp : F}

theorem iota_eval (m : Memory) (a : F) (n : ℕ) :
    MleIota.iota m a n = mleOfIndex (efs m a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have head : efs m a (n + 1) = ef m a :: efs m (a + 5) n := by
      rw [Nat.add_comm n 1, efs_add]
      have one : efs m a 1 = [ef m a] := by simp [efs, natToF_zero]
      rw [one]
      rfl
    rw [MleIota.iota, head, mleOfIndex_cons, ih, show (efs m (a + 5) n).length = n by simp [efs]]
    ring

end ZkGuest.Reader
