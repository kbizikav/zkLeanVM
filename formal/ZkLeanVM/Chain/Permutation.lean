module

public import ZkLeanVM.Fs.Experiment
public import Std.Data.HashSet

@[expose] public section

/-!
# The fixed Poseidon on sixteen cells

To use the existing bounds on the cost of a successful verifier run,
the fixed answers must be possible answers of a permutation. This
does not assert any distributional property of the fixed function.
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Poseidon ZkStatement.Rpm

namespace Permutation

private abbrev Index := Fin 16

private def entry (i j : Index) : F := natToF (mdsColumn[(i.val + 16 - j.val) % 16]!)

/-- First column of the inverse circulant, checked against the statement below. -/
private def back (i j : Index) : F :=
  let col := #[42279168, 1637685621, 988028731, 1852440050, 1785335452, 308374300,
    1660342423, 2032488739, 146461275, 1721620690, 1517035692, 1416710004, 1963058845,
    1300147352, 574398183, 1413039041]
  natToF (col[(i.val + 16 - j.val) % 16]!)

set_option maxHeartbeats 2000000 in
private theorem inverse : ∀ i k : Index, ∑ j, back i j * entry j k = if i = k then 1 else 0 := by
  decide +kernel

private theorem row (s : List F) (i : Index) :
    (mds s).getD i.val 0 = ∑ j : Index, entry i j * s.getD j.val 0 := by
  rw [mds, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
    Option.getD_some, List.getElem_map, List.getElem_range,
    ← List.sum_ofFn, List.sum_eq_foldl]
  let f := fun j => natToF (mdsColumn[(i.val + 16 - j) % 16]!) * s.getD j 0
  have hl : List.ofFn (fun j : Index => entry i j * s.getD j.val 0) =
      (List.range 16).map f := by
    rw [show List.range 16 = List.ofFn (fun j : Index => j.val) by decide, List.map_ofFn]
    rfl
  rw [hl, List.foldl_map]

private theorem recover (s : List F) (i : Index) :
    ∑ j : Index, back i j * (mds s).getD j.val 0 = s.getD i.val 0 := by
  simp only [row, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, inverse, ite_mul, one_mul, zero_mul]
  simp

private theorem list_eq {x y : List F} (hx : x.length = 16) (hy : y.length = 16)
    (h : ∀ i : Index, x.getD i.val 0 = y.getD i.val 0) : x = y := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hi hj
  have eq := h ⟨i, hi.trans_eq hx⟩
  simpa [List.getD_eq_getElem?_getD, hi, hj] using eq

private theorem mds_inj {x y : List F} (hx : x.length = 16) (hy : y.length = 16)
    (h : mds x = mds y) : x = y := by
  apply list_eq hx hy
  intro i
  rw [← recover x i, ← recover y i, h]

private theorem uncube (x : F) : (cube x) ^ 1420470955 = x := by
  have c : cube x = x ^ 3 := by rw [pow_succ, pow_two]; rfl
  rw [c, ← pow_mul, show 3 * 1420470955 = (P - 1) * 2 + 1 by decide]
  by_cases hz : x = 0
  · rw [hz, zero_pow (by omega)]
  have h : x ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one (p := P) hz
  rw [pow_succ, pow_mul, h, one_pow, one_mul]

private theorem constants_inj {x y : List F} {r : ℕ} (hx : x.length = 16) (hy : y.length = 16)
    (h : addConstants r x = addConstants r y) : x = y := by
  apply list_eq hx hy
  intro i
  exact add_right_cancel (List.map_inj_left.mp h i.val (List.mem_range.mpr i.isLt))

private def Round (f : List F → List F) : Prop :=
  (∀ x, x.length = 16 → (f x).length = 16) ∧
  ∀ x y, x.length = 16 → y.length = 16 → f x = f y → x = y

private theorem full (r : ℕ) : Round (fullRound · r) := by
  refine ⟨fun x _ => by simp [fullRound, mds], fun x y hx hy h => ?_⟩
  unfold fullRound at h
  have eq := mds_inj (by simp [addConstants]) (by simp [addConstants]) h
  have inv := congrArg (List.map fun v : F => v ^ 1420470955) eq
  simp only [List.map_map, Function.comp_def, uncube, List.map_id_fun'] at inv
  exact constants_inj hx hy inv

private theorem partial_step (r : ℕ) : Round (partialRound · r) := by
  refine ⟨fun x _ => by simp [partialRound, mds], fun x y hx hy h => ?_⟩
  apply constants_inj (r := r) hx hy
  have len (x : List F) : (addConstants r x).length = 16 := by simp [addConstants]
  have lx := len x
  have ly := len y
  dsimp only [partialRound] at h
  generalize addConstants r x = s at lx h ⊢
  generalize addConstants r y = t at ly h ⊢
  obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil (show s ≠ [] by rintro rfl; contradiction)
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil (show t ≠ [] by rintro rfl; contradiction)
  obtain ⟨eq, rfl⟩ := List.cons.inj (mds_inj (x := cube a :: s) (y := cube b :: t) lx ly h)
  rw [← uncube a, eq, uncube]

private theorem rounds (f : List F → ℕ → List F) (h : ∀ r, Round (f · r)) (rs : List ℕ) :
    Round (rs.foldl f ·) := by
  induction rs with
  | nil => exact ⟨fun _ hx => hx, fun _ _ _ _ eq => eq⟩
  | cons r rs ih =>
    exact ⟨fun x hx => ih.1 _ ((h r).1 x hx), fun x y hx hy eq =>
      (h r).2 x y hx hy (ih.2 _ _ ((h r).1 x hx) ((h r).1 y hy) eq)⟩

theorem injective {x y : List F} (hx : x.length = 16) (hy : y.length = 16)
    (h : permute x = permute y) : x = y := by
  have a := rounds fullRound full (List.range 4)
  have b := rounds partialRound partial_step ((List.range 20).map (· + 4))
  have c := rounds fullRound full ((List.range 4).map (· + 24))
  exact a.2 x y hx hy (b.2 _ _ (a.1 x hx) (a.1 y hy)
    (c.2 _ _ (b.1 _ (a.1 x hx)) (b.1 _ (a.1 y hy)) h))

theorem length (xs : List F) : (permute xs).length = 16 := by
  rw [permute, show (List.range 4).map (· + 24) = [24, 25, 26, 27] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, fullRound, mds, List.length_map, List.length_range]

/-- The first round reads indices 0 to 15 with a zero default, as does
the verifier's call to the oracle. -/
theorem padded (xs : List F) :
    permute (Vector.ofFn (fun i : Fin 16 => xs.getD i.val 0)).toList = permute xs := by
  let x := Vector.ofFn fun i : Fin 16 => xs.getD i.val 0
  have eq : addConstants 0 x.toList = addConstants 0 xs := by
    apply List.map_inj_left.mpr
    intro j hj
    have hj' : j < 16 := List.mem_range.mp hj
    simp [x, List.getD_eq_getElem?_getD, hj']
  have first : fullRound x.toList 0 = fullRound xs 0 := by rw [fullRound, eq]; rfl
  simp only [permute, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, first, x]

end Permutation

open ZkLeanVM.Fs
def permuteState (x : PoseidonState) : PoseidonState :=
  ⟨(Poseidon.permute x.toList).toArray, by simp [Permutation.length]⟩

@[simp] theorem permuteState_eq (x : PoseidonState) :
    (permuteState x).toList = Poseidon.permute x.toList := by
  simp [permuteState]

def permuteEdge (xs : List F) : Edge :=
  let x := Vector.ofFn fun i : Fin 16 => xs.getD i.val 0
  (x, permuteState x)

theorem permuteEdge_input {xs : List F} (len : xs.length = 16) :
    (permuteEdge xs).1.toList = xs := by
  apply List.ext_getElem (by simp [len])
  intro i _ hi
  simp [permuteEdge, List.getD_eq_getElem?_getD, hi]

local instance : Hashable Edge where
  hash e := hash (e.1.toArray, e.2.toArray)

def uniqueCalls.insert (e : Edge) (s : Std.HashSet Edge × Edges) : Std.HashSet Edge × Edges :=
  if e ∈ s.1 then s else (s.1.insert e, e :: s.2)

/-- The newest-first log retains the earliest use of each edge. -/
def uniqueCalls (es : Edges) : Edges :=
  (es.foldr uniqueCalls.insert (∅, [])).2

theorem uniqueCalls_eq (es : Edges) : uniqueCalls es = es.dedup := by
  suffices (∀ e, e ∈ (es.foldr uniqueCalls.insert (∅, [])).1 ↔ e ∈ es) ∧ uniqueCalls es = es.dedup from this.2
  unfold uniqueCalls
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.foldr_cons, uniqueCalls.insert, List.dedup_cons]
    by_cases mem : e ∈ es
    · rw [ite_eq_left ((ih.1 e).mpr mem), ite_eq_left mem]
      refine ⟨fun x => ?_, ih.2⟩
      rw [ih.1, List.mem_cons, or_iff_right_of_imp (fun eq => eq.symm ▸ mem)]
    · rw [ite_eq_right (mt (ih.1 e).mp mem), ite_eq_right mem]
      refine ⟨fun x => ?_, congrArg (e :: ·) ih.2⟩
      simp only [Std.HashSet.mem_insert, beq_iff_eq, ih.1, List.mem_cons]
      rw [eq_comm]

def Fixed (E : Edges) : Prop :=
  ∀ e ∈ E, e.2.toList = Poseidon.permute e.1.toList

private theorem fresh_possible {used : List PoseidonState} {y : PoseidonState} (hy : y ∉ used) :
    May (freshState used) y := by
  have mem : y ∈ allStates.filter (· ∉ used) := by simp [mem_allStates, hy]
  unfold freshState
  generalize allStates.filter (· ∉ used) = states at mem ⊢
  cases states with
  | nil => contradiction
  | cons a l =>
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    exact (may_map _ _ _).mpr ⟨i, may_coin _ i, rfl⟩

/-- Extending a fixed trace with a forward call preserves the support
of the lazy permutation experiment, including on repeated inputs. -/
theorem Fixed.oracle_step {E : Edges} (h : Fixed E) (xs : List F) :
    let e := permuteEdge xs
    Runs (oraclePermutation xs) E (Poseidon.permute xs) (if e ∈ E then E else e :: E) := by
  let x := Vector.ofFn (fun i : Fin 16 => xs.getD i.val 0)
  let y := permuteState x
  have hy : y.toList = permute x.toList := permuteState_eq x
  let E' := if (x,y) ∈ E then E else (x,y) :: E
  refine (runs_query _ _ _ _ _).mpr ⟨y, E', ?_, (runs_pure _ _ _ _).mpr
    ⟨(hy.trans (Permutation.padded xs)).symm, rfl⟩⟩
  change StepTo (.permutation (.forward x)) E y E'
  unfold E'
  cases hl : List.lookup x E with
  | some z =>
    have hz : z = y := Vector.toList_inj.mp ((h (x, z) (mem_of_lookup hl)).trans hy.symm)
    subst z
    simp only [mem_of_lookup hl, ↓reduceIte, StepTo, lazyPermutation, hl]
    exact May.pure _
  | none =>
    have fresh : y ∉ E.map Prod.snd := by
      intro mem
      obtain ⟨⟨a, b⟩, ha, rfl⟩ := List.mem_map.mp mem
      have eq : a = x := Vector.toList_inj.mp (Permutation.injective (by simp) (by simp)
        ((h (a, y) ha).symm.trans hy))
      subst a
      simpa using List.lookup_eq_none_iff.mp hl _ ha
    have ne : (x, y) ∉ E := fun h => fresh (List.mem_map_of_mem h)
    simp only [ne, ↓reduceIte, StepTo, lazyPermutation, hl]
    exact (may_map _ _ _).mpr ⟨y, fresh_possible fresh, rfl⟩

theorem Fixed.cons {E : Edges} (h : Fixed E) (xs : List F) : Fixed (permuteEdge xs :: E) := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl | he
  · exact permuteState_eq _
  · exact h _ he

theorem Fixed.dedup {E : Edges} (h : Fixed E) : Fixed E.dedup :=
  fun e mem => h e (List.mem_dedup.mp mem)

theorem Fixed.oracle {E : Edges} (h : Fixed E) (xs : List F) :
    ∃ E', Fixed E' ∧ Runs (oraclePermutation xs) E (Poseidon.permute xs) E' := by
  refine ⟨_, ?_, h.oracle_step xs⟩
  split
  · exact h
  · exact h.cons xs

end ZkLeanVM.Chain
