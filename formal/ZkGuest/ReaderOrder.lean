module

public import ZkGuest.ReaderKeyed

@[expose] public section

/-! The opening uses increasing column numbers even when the lookup transcript did not. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def values (xs : List (ℕ × EF)) := xs.map Prod.snd

theorem indexed_values (xs : List EF) (start : ℕ) :
    values (valuesAt (indexed xs) start) = xs := by
  have ordered : (indexed xs).Pairwise (fun x y => decide (x.1 ≤ y.1) = true) := by
    have keys : (indexed xs).map Prod.fst = List.range' 0 xs.length := by
      rw [indexed, List.map_map]
      exact List.zipIdx_map_snd 0 xs
    have asc : ((indexed xs).map Prod.fst).Pairwise (· ≤ ·) := by
      rw [keys]
      exact List.pairwise_le_range' 1
    simpa only [List.pairwise_map, decide_eq_true_eq] using asc
  rw [values, valuesAt, List.mergeSort_of_pairwise ordered, indexed, List.map_map, List.map_map]
  exact List.zipIdx_map_fst 0 xs

theorem sorted_keys {ks sorted : List ℕ} (perm : ks.Perm sorted)
    (asc : sorted.Pairwise (· ≤ ·)) :
    (ks.mergeSort fun i j => decide (i ≤ j)) = sorted := by
  let le := fun a b : ℕ => decide (a ≤ b)
  have ordered : (ks.mergeSort le).Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := le) (by simp [le]; omega)
      (by simp [le]; omega) ks
    simpa only [le, decide_eq_true_eq] using h
  exact  List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) ordered asc
    ((List.mergeSort_perm ks le).trans perm)

theorem sorted_map {ks sorted : List ℕ} (eval : ℕ → EF) (start : ℕ) (perm : ks.Perm sorted)
    (asc : sorted.Pairwise (· ≤ ·)) :
    values (valuesAt (ks.map (fun i => (i, eval i))) start) =
      sorted.map (fun i => eval i) := by
  let f (i : ℕ) := (i, eval i)
  let le := fun a b : ℕ => decide (a ≤ b)
  have mapped := List.map_mergeSort (r := le) (s := fun a b : ℕ × EF => decide (a.1 ≤ b.1))
    (f := f) (l := ks) (fun _ _ _ _ => rfl)
  have eq := sorted_keys perm asc
  unfold values valuesAt
  rw [← mapped, eq, List.map_map, List.map_map]
  rfl

theorem sorted_values {ks sorted : List ℕ} (base start : ℕ) (perm : ks.Perm sorted)
    (asc : sorted.Pairwise (· ≤ ·)) :
    values (valuesAt (keyed m fp base ks) start) =
      sorted.map (fun i => fieldAt m fp (base + i)) :=
  sorted_map (fun i => fieldAt m fp (base + i)) start perm asc

def logupSlots (t : Table) (vs : List EF) (off : ℕ) :=
  values (valuesAt ((tableKeys t).zip vs) off)

theorem execution_order (p2 : Rec2.Post Poseidon.permute m fp) (p3 : Rec3.Post Poseidon.permute m fp)
    (off : ℕ) :
    logupSlots executionTable (execValues m fp) off =
      slots m fp 358 1 ++ slots m fp 360 18 := by
  rw [logupSlots, execution_known p2 p3, execution_keys]
  rw [sorted_values (sorted := 0 :: List.range' 2 18) _ _ (by decide +kernel) (by decide +kernel)]
  rfl

theorem extension_order (p3 : Rec3.Post Poseidon.permute m fp)
    (p4 : Rec4.Post Poseidon.permute m fp) (p5 : Rec5.Post Poseidon.permute m fp)
    (p6 : Rec6.Post Poseidon.permute m fp) (off : ℕ) :
    logupSlots extensionTable (extValues m fp) off =
      slots m fp 474 2 ++ slots m fp 481 16 := by
  rw [logupSlots, extension_known p3 p4 p5 p6, extension_keys]
  rw [sorted_values (sorted := [6, 7] ++ List.range' 13 16) _ _
    (by decide +kernel) (by decide +kernel)]
  rfl

theorem poseidon_order (p7 : Rec7.Post Poseidon.permute m fp)
    (p8 : Rec8.Post Poseidon.permute m fp) (p9 : Rec9.Post Poseidon.permute m fp)
    (p10 : Rec10.Post Poseidon.permute m fp) (p11 : Rec11.Post Poseidon.permute m fp)
    (p12 : Rec12.Post Poseidon.permute m fp) (p13 : Rec13.Post Poseidon.permute m fp)
    (p14 : Rec14.Post Poseidon.permute m fp) (off : ℕ) :
    logupSlots poseidonTable (permValues m fp) off =
      slots m fp 579 2 ++ slots m fp 585 2 ++ slots m fp 588 16 ++ slots m fp 672 16 := by
  rw [logupSlots, poseidon_known p7 p8 p9 p10 p11 p12 p13 p14, poseidon_keys]
  rw [sorted_values (sorted := [1, 2, 7, 8] ++ List.range' 10 16 ++ List.range' 94 16) _ _
    (by decide +kernel) (by decide +kernel)]
  rfl

def airOrder (t : Table) (vs : List EF) := vs.drop t.nColumns ++ vs.take t.nColumns

private theorem reorder (ptr : F) (i j : ℕ) :
    (efs m ptr (i + j)).drop i ++ (efs m ptr (i + j)).take i =
      efs m (ptr + natToF (5 * i)) j ++ efs m ptr i := by
  have len : (efs m ptr i).length = i := by simp [efs]
  rw [efs_add, List.drop_left' len, List.take_left' len]

theorem air_order (p14 : Rec14.Post Poseidon.permute m fp)
    (p15 : Rec15.Post Poseidon.permute m fp) :
    airOrder executionTable (rowCells m fp 4731 22) = slots m fp 1018 2 ++ slots m fp 688 20 ∧
    airOrder extensionTable (rowCells m fp 4759 42) = slots m fp 1128 13 ++ slots m fp 798 29 ∧
    airOrder poseidonTable (rowCells m fp 4786 110) = slots m fp 908 110 := by
  obtain ⟨a, b⟩ := execution_slots p14
  obtain ⟨c, d⟩ := extension_slots p15
  rw [a, b, c, d, poseidon_slots p15]
  refine ⟨reorder _ 20 2, reorder _ 29 13, ?_⟩
  change (efs m (cell m (fp + 4786)) 110).drop 110 ++ (efs m (cell m (fp + 4786)) 110).take 110 = _
  rw [List.drop_eq_nil_of_le (by simp [efs]), List.nil_append, List.take_of_length_le (by simp [efs])]

end ZkGuest.Reader
