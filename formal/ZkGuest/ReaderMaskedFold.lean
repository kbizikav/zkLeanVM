module

public import ZkGuest.ReaderMaskedPaths
public import ZkGuest.SaltedFold

@[expose] public section

/-! The two leaf formats share one path reader. Only the first oracle is folded directly over the base field. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {base : Bool} {root sampled leaves points r table out : F} {H k n nq : ℕ}

theorem leaf_fold (eq : EqTable m k r table) (leaf : F) :
    evalMultilinearByEvals (leafRow m base (2 ^ k) leaf) (efs m r k) =
      dotSum m base leaf table (2 ^ k) := by
  cases base
  · exact (dot_eval eq leaf).symm
  · rw [leafRow, ite_eq_left rfl, base_dot, eq, eqTable_eval,
      dotProduct_evalEq _ _ (by simp [efs, length_cells])]

theorem rows_fold (fold : SaltedFold.Folded m base k nq leaves r out) :
    ((leafRows m base (2 ^ k) leaves nq).map fun row =>
      evalMultilinearByEvals row (efs m r k)) = efs m out nq := by
  obtain ⟨tab, eq, vals⟩ := fold
  rw [leafRows, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  simp only [Function.comp_def, leaf_fold eq, natToF_mul, show natToF 5 = 5 from rfl]
  exact (vals j (List.mem_range.mp hj)).symm

theorem folded_paths (cfg : WhirConfig) (i : ℕ)
    (paths : Paths m H n nq root sampled leaves points) (pos : 0 < n)
    (height : (cfg.oracle i).logHeight = H) (width : (cfg.oracle i).fold = k)
    (field : (i == 0) = base) (size : 8 * n = leafWidth (if base then 2 ^ k else 5 * 2 ^ k))
    (fold : SaltedFold.Folded m base k nq leaves r out) :
    PathsOnly (readFoldedRows Poseidon.permute cfg (cells m root 8) i (indices m sampled H nq)
      (efs m r k)) (efs m out nq) := by
  obtain ⟨opens, run⟩ := paths.read (width := 2 ^ k) (be := base) pos size
  refine ⟨opens, fun s tail hs => ?_⟩
  rw [readFoldedRows, height, width, field, StateT.run_bind, run s tail hs, pure_bind,
    StateT.run_pure, rows_fold fold]

end ZkGuest.Reader.Masked
