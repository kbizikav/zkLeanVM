module

public import ZkGuest.SwitchRows
public import ZkGuest.ReaderMaskedSwitchValues

@[expose] public section

/-! At the combined weight check the caller evaluates the out-of-domain term itself. The switch-mask routine evaluates that term and all query rows. -/

namespace ZkGuest.SwitchSums

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Reader Reader.Masked

variable {m : Memory} {xs : F} {n k : ℕ}

theorem take_efs (le : k ≤ n) : (efs m xs n).take k = efs m xs k := by
  rw [← Nat.add_sub_of_le le, efs_add, List.take_left' (length_efs _ _ _)]

variable (m : Memory) (n d : ℕ) {fp fr : F}

def Query.Spec (fp : F) :=
  let a := fun k => cell m (fp + k)
  ef m (a 5) = Verifier.dotProduct (efs m (a 3) n)
    ((cells m (a 2) n).map fun x => factor (EF.ofBase x) d (efs m (a 4) d))

theorem Query.of {dst : F} (pos : 0 < n) (small : n < P)
    (zero : cell m (fr + 2) = 0)
    (point : cell m (fr + 3) = cell m (fp + 4))
    (pts : cell m (fr + 4) = cell m (fp + 2))
    (out : cell m (fr + 5) = cell m (fp + 6))
    (loop : FixedLoop.Spec m n 17 3 (SwitchRows.query m d) fr)
    (addr : cell m (fp + 5) = dst)
    (dot : ef m dst = extVal m .dotProduct false (cell m (fp + 6)) (cell m (fp + 3)) 0 n) :
    Query.Spec m n d fp := by
  have rows := loop small zero
  change ∀ j < n, ef m (cell m (fr + 5) + 5 * natToF j) =
    factor (EF.ofBase (cell m (cell m (fr + 4) + natToF j))) d (efs m (cell m (fr + 3)) d) at rows
  rw [point, pts, out] at rows
  dsimp only [Query.Spec]
  rw [addr, dotSum_of m pos dot, dot_ext, cells, List.map_map]
  refine congrArg (Verifier.dotProduct _) (List.map_congr_left fun j hj => ?_)
  rw [natToF_mul, show natToF 5 = 5 from rfl]
  exact rows j (List.mem_range.mp hj)

def Mask.Post (fp : F) :=
  let a := fun k => cell m (fp + k)
  ef m (a 6) = mix m n (a 3) (a 4) (a 5) (maskValue d (efs m (a 2) (n + 1 + stepConfig.maskQueries)))

set_option maxHeartbeats 600000 in
theorem Mask.of {head row poly gamma sq loop val arr pw dst : F}
    (pos : 0 < n) (small : n < P)
    (first : cell m (fp + 7) = head)
    (arg : cell m (fr + 2) = cell m (fp + 3))
    (squares : SquaresE m (d + 1) (cell m (fr + 2)) (cell m (fr + 3)))
    (ret : cell m (fr + 3) = sq)
    (eval : HornerAt m (ef m (cell m (fp + 3))) (cell m (fp + 2)) n
      (cell m (fp + 2) + natToF (5 * n)) poly)
    (scale : gamma = sq + natToF (5 * d))
    (ood : ef m head = ef m gamma * ef m poly)
    (scaled : ef m val = ef m (cell m (fp + 7)) * ef m (cell m (fp + 5)))
    (zero : cell m (loop + 2) = 0)
    (coeffs : cell m (loop + 3) = cell m (fp + 2))
    (out : cell m (loop + 4) = arr)
    (pts : cell m (loop + 5) = cell m (fp + 4))
    (run : FixedLoop.Spec m n 19 3 (SwitchRows.mask m d n) loop)
    (offset : pw = cell m (fp + 5) + 5)
    (dot : ef m row = extVal m .dotProduct false arr pw 0 n)
    (addr : cell m (fp + 6) = dst)
    (total : ef m dst = ef m val + ef m row) : Mask.Post m n d fp := by
  rw [arg, ret] at squares
  have rows := run small zero
  change ∀ j < n, ef m (cell m (loop + 4) + 5 * natToF j) =
    maskValue d (efs m (cell m (loop + 3)) n)
      (EF.ofBase (cell m (cell m (loop + 5) + natToF j))) n at rows
  rw [coeffs, out, pts] at rows
  have initial := (HornerAt.eval m eval).trans (evalUnivariate_efs m _ _ _).symm
  dsimp only [Mask.Post, mix]
  rw [addr, total, scaled, first, ood, scale, squares d (Nat.lt_succ_self d), initial, mul_comm _ (ef m (cell m (fp + 5))),
    dotSum_of m pos dot, offset, dot_ext, cells, List.map_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [maskValue, take_efs (by omega : n + 1 ≤ n + 1 + stepConfig.maskQueries)]
  refine congrArg (Verifier.dotProduct _) (List.map_congr_left fun j hj => ?_)
  rw [natToF_mul, show natToF 5 = 5 from rfl, rows j (List.mem_range.mp hj)]
  simp only [Function.comp_apply, maskValue, take_efs (Nat.le_refl n),
    take_efs (by omega : n ≤ n + 1 + stepConfig.maskQueries)]

end ZkGuest.SwitchSums
