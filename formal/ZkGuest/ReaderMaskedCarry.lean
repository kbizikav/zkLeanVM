module

public import ZkGuest.ReaderMaskedSpotValue

@[expose] public section

/-! At each tree, the verifier appends the new authenticated row to the row for the same position. Duplicated sample indices are preserved. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

def readTrees (positions : List ℕ) (trees : List (List F × ℕ)) (carried : List (List EF)) :=
  forIn trees carried fun x acc => (do
    let rows ← readOpenings Poseidon.permute x.1 positions 14 x.2 false
    pure (ForInStep.yield (List.zipWith (· ++ ·) acc rows)) :
      VerifierM Id (ForInStep (List (List EF))))

theorem carry_paths (positions : List ℕ) (tree : ℕ → List F × ℕ)
    (row : ℕ → ℕ → List EF) (is js : List ℕ) (acc : ℕ → List EF)
    (opened : ∀ i ∈ is, PathsOnly
      (readOpenings Poseidon.permute (tree i).1 positions 14 (tree i).2 false) (js.map (row i))) :
    PathsOnly (readTrees positions (is.map tree) (js.map acc))
      (js.map fun j => acc j ++ is.flatMap fun i => row i j) := by
  induction is generalizing acc with
  | nil =>
    refine ⟨[], fun s rest ho => ?_⟩
    rw [List.nil_append] at ho
    simp only [readTrees, List.map_nil, List.forIn_nil, StateT.run_pure, List.flatMap_nil,
      List.append_nil, ← ho]
  | cons i is ih =>
    obtain ⟨left, run⟩ := opened i List.mem_cons_self
    obtain ⟨right, more⟩ := ih (fun j => acc j ++ row i j)
      (fun k hk => opened k (List.mem_cons_of_mem i hk))
    refine ⟨left ++ right, fun s rest ho => ?_⟩
    rw [List.append_assoc] at ho
    rw [readTrees, List.map_cons, List.forIn_cons, bind_assoc, StateT.run_bind, run _ _ ho, pure_bind,
      pure_bind, List.zipWith_map, List.zipWith_self]
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact more _ rest rfl

variable {m : Memory} {fp sampled leaves : F}

def Authenticated (m : Memory) (fp sampled leaves : F) :=
  ∀ i < 5, ∃ pts, Paths m 14 (if i = 0 then 5 else 4) 38
    (slot m fp (141 + i)) sampled (cell m (leaves + natToF i)) pts

def treeRow (m : Memory) (leaves : F) (i j : ℕ) :=
  efs m (SpotRow.leaf m leaves (natToF i) (natToF j))
    ((if i = 0 then 0 else 1) + SaltedBatches.width i)

theorem Authenticated.read (h : Authenticated m fp sampled leaves) (i : ℕ) (hi : i < 5) :
    PathsOnly (readOpenings Poseidon.permute (maskTree m fp i).1 (indices m sampled 14 38) 14
      (maskTree m fp i).2 false) ((List.range 38).map (treeRow m leaves i)) := by
  obtain ⟨pts, paths⟩ := h i hi
  apply paths.read (be := false) (width := (maskTree m fp i).2)
  · split <;> decide
  · dsimp only [maskTree]
    interval_cases i <;> decide +kernel

theorem Authenticated.carry (h : Authenticated m fp sampled leaves) (p : Saved m fp) (r : Relation) :
    PathsOnly (readTrees (indices m sampled 14 38) (p.finalState r).1
      ((indices m sampled 14 38).map fun _ => []))
      ((List.range 38).map fun j => assembled m leaves (natToF j)) := by
  have run := carry_paths (indices m sampled 14 38) (maskTree m fp) (treeRow m leaves)
    (List.range 5) (List.range 38) (fun _ => []) fun i hi => h.read i (List.mem_range.mp hi)
  have eq (j : ℕ) :
      [] ++ (List.range 5).flatMap (fun i => treeRow m leaves i j) = assembled m leaves (natToF j) := by
    rw [show List.range 5 = [0, 1, 2, 3, 4] from rfl]
    simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      assembled, List.append_assoc]
    rfl
  simp only [eq] at run
  rw [indices, List.map_map]
  exact run

end ZkGuest.Reader.Masked
