module

@[expose] public section

/-!
# The packed indices in LeanVmMerkle._sortedUnique

The low sixteen bits identify the position of a query before sorting.
The second pass allocates one row per run of equal high parts.
-/

namespace ZkSolidity.Merkle

def lowerBound (xs : List Nat) (key lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := lo + (hi - lo) / 2
    if xs.getD mid 0 < key then lowerBound xs key (mid+1) hi
    else lowerBound xs key lo mid
  else lo
termination_by hi - lo
decreasing_by all_goals omega

def insertKey (xs : List Nat) (key : Nat) : List Nat :=
  let i := lowerBound xs key 0 xs.length
  xs.take i ++ key :: xs.drop i

def packKey (x : Nat × Nat) : Nat := x.1 <<< 16 ||| x.2

def compact : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: xs =>
    if a = b then compact (b :: xs) else a :: compact (b :: xs)

def distinct (indices : List Nat) : List Nat :=
  compact ((indices.zipIdx.map packKey).foldl insertKey [] |>.map (· >>> 16))

private theorem lower_spec (keys : List Nat) (key : Nat) (sorted : keys.Pairwise (· ≤ ·))
    (lo hi : Nat) (range : lo ≤ hi) (bound : hi ≤ keys.length)
    (below : ∀ i (h : i < keys.length), i < lo → keys[i] < key)
    (above : ∀ i (h : i < keys.length), hi ≤ i → key ≤ keys[i]) :
    let pos := lowerBound keys key lo hi
    (∀ i (h : i < keys.length), i < pos → keys[i] < key) ∧
    (∀ i (h : i < keys.length), pos ≤ i → key ≤ keys[i]) := by
  induction lo, hi using lowerBound.induct keys key with
  | case1 lo hi lt mid smaller ih =>
    rw [lowerBound, ite_eq_left lt, ite_eq_left smaller]
    apply ih (by omega) bound _ above
    intro i hi' h
    have hm : mid < keys.length := by omega
    simp [hm] at smaller
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | before
    · exact smaller
    · exact Nat.lt_of_le_of_lt (List.pairwise_iff_getElem.mp sorted i _ hi' hm before) smaller
  | case2 lo hi lt mid ge ih =>
    rw [lowerBound, ite_eq_left lt, ite_eq_right ge]
    apply ih (by omega) (by omega) below
    intro i hi' h
    have hm : mid < keys.length := by omega
    simp [hm] at ge
    rcases Nat.eq_or_lt_of_le h with rfl | after
    · exact ge
    · exact Nat.le_trans ge (List.pairwise_iff_getElem.mp sorted _ i hm hi' after)
  | case3 lo hi stop =>
    rw [lowerBound, ite_eq_right stop]
    have : lo = hi := by omega
    subst hi
    exact ⟨below, above⟩

private theorem ordered_insert (keys : List Nat) (key : Nat) (sorted : keys.Pairwise (· ≤ ·)) :
    (insertKey keys key).Pairwise (· ≤ ·) := by
  obtain ⟨below, above⟩ := lower_spec keys key sorted 0 keys.length (Nat.zero_le _) (Nat.le_refl _)
    (by intros; omega) (by intros; omega)
  let k := lowerBound keys key 0 keys.length
  have left : ∀ i ∈ keys.take k, i < key := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    rw [List.getElem_take]
    exact below _ _ (by rw [List.length_take] at hj; omega)
  have right : ∀ i ∈ keys.drop k, key ≤ i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    rw [List.getElem_drop]
    exact above _ _ (Nat.le_add_right _ _)
  refine List.pairwise_append.mpr ⟨sorted.take, List.pairwise_cons.mpr ⟨right, sorted.drop⟩, ?_⟩
  intro a ha b hb
  have h := Nat.le_of_lt (left a ha)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h
  exact Nat.le_trans h (right _ hb)


private theorem ordered_fold (keys xs : List Nat) (sorted : xs.Pairwise (· ≤ ·)) :
    (keys.foldl insertKey xs).Pairwise (· ≤ ·) := by
  induction keys generalizing xs with
  | nil => exact sorted
  | cons k ks ih => exact ih _ (ordered_insert _ _ sorted)

private theorem member_fold (keys xs : List Nat) (k : Nat) :
    k ∈ keys.foldl insertKey xs ↔ k ∈ keys ∨ k ∈ xs := by
  induction keys generalizing xs with
  | nil => simp
  | cons x l ih =>
    have perm : (insertKey xs x).Perm (x :: xs) := by
      unfold insertKey
      exact List.perm_middle.trans (by rw [List.take_append_drop])
    simp only [List.foldl_cons, ih, perm.mem_iff, List.mem_cons]
    rw [or_left_comm, or_assoc]

theorem member_compact (ks : List Nat) (k : Nat) : k ∈ compact ks ↔ k ∈ ks := by
  induction ks using compact.induct with
  | case1 | case2 => rfl
  | case3 a xs ih =>
    rw [compact, ite_eq_left rfl, ih]
    simp
  | case4 a b xs ne ih =>
    rw [compact, ite_eq_right ne]
    simp only [List.mem_cons, ih]

private theorem above_head {k a : Nat} {ks : List Nat} (sorted : (a :: ks).Pairwise (· ≤ ·))
    (mem : k ∈ a :: ks) : a ≤ k := by
  rcases List.mem_cons.mp mem with rfl | hm
  · exact Nat.le_refl _
  exact (List.pairwise_cons.mp sorted).1 _ hm

private theorem ordered_compact {ks : List Nat} (sorted : ks.Pairwise (· ≤ ·)) :
    (compact ks).Pairwise (· < ·) := by
  induction ks using compact.induct with
  | case1 | case2 => simp [compact]
  | case3 a xs ih =>
    rw [compact, ite_eq_left rfl]
    exact ih (List.pairwise_cons.mp sorted).2
  | case4 a b xs ne ih =>
    rw [compact, ite_eq_right ne]
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    have lt := Nat.lt_of_le_of_ne (first _ List.mem_cons_self) ne
    exact List.pairwise_cons.mpr ⟨fun k hk =>
      Nat.lt_of_lt_of_le lt (above_head tail ((member_compact _ _).mp hk)), ih tail⟩

theorem distinct_sorted (indices : List Nat) : (distinct indices).Pairwise (· < ·) := by
  apply ordered_compact
  apply List.Pairwise.map _ _ (ordered_fold _ _ (List.Pairwise.nil))
  intro x y h
  simp only [Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right h

theorem packed_index {indices : List Nat} (bound : indices.length < 65536)
    {p : Nat × Nat} (hp : p ∈ indices.zipIdx) :
    packKey p >>> 16 = p.1 ∧ packKey p % 65536 = p.2 := by
  have low : p.2 < 2 ^ 16 := by
    obtain ⟨x,i⟩ := p
    have n := (List.mem_zipIdx hp).2.1
    change i < 65536
    omega
  rw [packKey, ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem mem_distinct {indices : List Nat} (bound : indices.length < 65536) (k : Nat) :
    k ∈ distinct indices ↔ k ∈ indices := by
  rw [distinct, member_compact, List.mem_map]
  simp only [member_fold, List.not_mem_nil, or_false, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [(packed_index bound hp).1]
    exact List.zipIdx_map_fst 0 indices ▸ List.mem_map_of_mem hp
  · intro hk
    rw [← List.zipIdx_map_fst 0 indices] at hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    exact ⟨packKey p, ⟨p,hp,rfl⟩, (packed_index bound hp).1⟩

end ZkSolidity.Merkle
