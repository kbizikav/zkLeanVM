module

public import ZkGuest.ReaderStir

@[expose] public section

/-! The path authenticates the whole salted leaf. Only its data prefix contributes to a folded row, even when indices repeat. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {a root leaf w point r table sampled leaves points : F}
  {H width n k nq : ℕ} {be : Bool}

def leafRow (m : Memory) (be : Bool) (width : ℕ) (leaf : F) : List EF :=
  if be then (cells m leaf width).map EF.ofBase else efs m leaf width

def saltedQuery (root : List F) (H width : ℕ) (be : Bool) (idx : ℕ) : VerifierM Id (List EF) := do
  let n := if be then width else 5 * width
  let opening ← nextMerkleOpening
  require (opening.leafData.length == leafWidth n)
  merkleVerifyPath Poseidon.permute root H idx opening
  let row := opening.leafData.take n
  pure (if be then row.map EF.ofBase else embedEF row)

theorem leaf_prefix (size : 8 * n = leafWidth (if be then width else 5 * width)) :
    let row := (cells m leaf (8 * n)).take (if be then width else 5 * width)
    (if be then row.map EF.ofBase else embedEF row) = leafRow m be width leaf := by
  have le : (if be then width else 5 * width) ≤ 8 * n := size.symm ▸ Whir.le_leafWidth _
  cases be
  · exact parsed m leaf le
  · change width ≤ 8 * n at le
    simp only [leafRow, ↓reduceIte]
    rw [← Nat.add_sub_of_le le, cells_add, List.take_left' (length_cells _ _ _)]

theorem path_read (positive : 0 < n) (gen : w = twoAdicGenerator H)
    (size : 8 * n = leafWidth (if be then width else 5 * width))
    (h : Opened Poseidon.permute m H n w (natToF (8 * n) :: List.replicate 7 0)
      root a leaf point) :
    ReadsPaths [readOpening m leaf (8 * n) H]
      (saltedQuery (cells m root 8) H width be (a.val % 2 ^ H))
      (leafRow m be width leaf) := by
  obtain ⟨_, ok⟩ := opened_path positive gen h
  let proof := readOpening m leaf (8 * n) H
  intro s rest ho
  change s.openings = [proof] ++ rest at ho
  have get : (nextMerkleOpening (m := Id)).run s =
      pure (proof, { s with openings := rest }) := by
    simp only [nextMerkleOpening, StateT.run_bind, StateT.run_get, pure_bind, ho,
      List.singleton_append, StateT.run_set, StateT.run_pure]
  unfold saltedQuery
  rw [StateT.run_bind, get, pure_bind, ok, pure_bind]
  simp only [proof, readOpening, length_cells, ← size, beq_self_eq_true,
    show (require true : VerifierM Id Unit) = pure () from rfl, pure_bind, StateT.run_pure, leaf_prefix size]

def leafRows (m : Memory) (be : Bool) (width : ℕ) (leaves : F) (n : ℕ) :=
  (List.range n).map fun j => leafRow m be width (cell m (leaves + natToF j))

def Paths (m : Memory) (H n nq : ℕ) (root sampled leaves points : F) : Prop :=
  ∀ j < nq, Opened Poseidon.permute m H n (twoAdicGenerator H)
    (natToF (8 * n) :: List.replicate 7 0) root (cell m (sampled + natToF j))
      (cell m (leaves + natToF j)) (cell m (points + natToF j))

theorem paths_of (small : nq < P) (gen : w = twoAdicGenerator H)
    (h : ZkGuest.Batch Poseidon.permute m H n w (natToF nq) sampled root points leaves) :
    Paths m H n nq root sampled leaves points := by
  obtain ⟨k, eq, path⟩ := h
  have le : nq ≤ k := by
    by_contra! lt
    exact lt.ne (natToF_inj (by omega) small eq.symm)
  rw [gen] at path
  exact fun j hj => path j (hj.trans_le le)

theorem Paths.read (paths : Paths m H n nq root sampled leaves points)
    (positive : 0 < n) (size : 8 * n = leafWidth (if be then width else 5 * width)) :
    PathsOnly (readOpenings Poseidon.permute (cells m root 8) (indices m sampled H nq) H width be)
      (leafRows m be width leaves nq) := by
  change PathsOnly ((indices m sampled H nq).mapM (saltedQuery (cells m root 8) H width be)) _
  rw [indices, List.mapM_map]
  refine ⟨_, ReadsPaths.mapM (opening := fun j =>
    readOpening m (cell m (leaves + natToF j)) (8 * n) H) ?_⟩
  exact fun j hj => path_read positive rfl size (paths j (List.mem_range.mp hj))

theorem Paths.points_eq (paths : Paths m H n nq root sampled leaves points) :
    (indices m sampled H nq).map (fun i => (twoAdicGenerator H).pow i) = cells m points nq := by
  rw [indices, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨_, _, _, val⟩ := paths j (List.mem_range.mp hj)
  exact (val.trans (F_pow_eq _ _).symm).symm

end ZkGuest.Reader.Masked
