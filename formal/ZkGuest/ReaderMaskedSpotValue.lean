module

public import ZkGuest.ReaderMaskedCombination

@[expose] public section

/-! The spot check's right side combines a 26-element blind row with five authenticated rows of lengths 6, 5, 5, 5 and 5. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

variable {m : Memory} {pw leaves blind gamma pts short switches j : F}

def assembled (m : Memory) (leaves j : F) :=
  efs m (SpotRow.leaf m leaves 0 j) 6 ++
  efs m (SpotRow.leaf m leaves 1 j) 5 ++
  efs m (SpotRow.leaf m leaves 2 j) 5 ++
  efs m (SpotRow.leaf m leaves 3 j) 5 ++
  efs m (SpotRow.leaf m leaves 4 j) 5

theorem assembled_length (m : Memory) (leaves j : F) : (assembled m leaves j).length = 26 := by
  simp only [assembled, List.length_append, length_efs]

theorem assembled_dot (zero : ef m 8 = 0) :
    SpotRow.mask m pw leaves j =
      Verifier.dotProduct (efs m pw 26) (assembled m leaves j) := by
  rw [SpotRow.mask, zero, zero_add, assembled,
    show efs m pw 26 = _ from efs_add m pw 21 5, split_dot (by
      simp only [List.length_append, length_efs]),
    show efs m pw 21 = _ from efs_add m pw 16 5, split_dot (by
      simp only [List.length_append, length_efs]),
    show efs m pw 16 = _ from efs_add m pw 11 5, split_dot (by
      simp only [List.length_append, length_efs]),
    show efs m pw 11 = _ from efs_add m pw 6 5, split_dot (by rw [length_efs, length_efs])]
  simp only [SpotRow.leaf, add_zero]
  rfl

theorem blind_mask (c : EF) (w a b : List EF) (len : a.length = b.length) :
    Verifier.dotProduct w (List.zipWith (fun u v => u + c * v) a b) =
      Verifier.dotProduct w a + c * Verifier.dotProduct w b := by
  have eq : List.zipWith (fun u v => u + c * v) a b =
      List.zipWith (· + ·) a (b.map (· * c)) := by
    rw [List.zipWith_map_right]
    simp only [mul_comm c]
  rw [eq, add_dot _ _ _ (by rw [List.length_map, len]), dotProduct_comm _ (b.map _),
    scaled, dotProduct_comm b, mul_comm c]

theorem spot_eq {a fp : F} (one : ef m 32 = 1) (zero : ef m 8 = 0)
    (dir : Reveals.Directory m fp) (power : Powers m 26 a pw)
    (mix : SpotChecks.Combined m (slot m fp 334) pw SpotChecks.shorts short)
    (check : SpotRow.check m pw blind leaves gamma pts short (slot m fp 340) j) :
    let ws := powers (ef m a) (members m fp Reveals.plan).length
    combinedAt ws (members m fp Reveals.plan) (EF.ofBase (cell m (pts + j))) =
      Verifier.dotProduct ws (List.zipWith (fun u v => u + ef m gamma * v)
        (efs m (cell m (blind + j)) 26) (assembled m leaves j)) := by
  dsimp only
  rw [combined_lhs pw _ dir power mix, members_length, ← powers_efs power, blind_mask _ _ _ _ (by
    rw [length_efs, assembled_length]), ← assembled_dot zero]
  rw [SpotRow.check, one, mul_one] at check
  exact check

end ZkGuest.Reader.Masked
