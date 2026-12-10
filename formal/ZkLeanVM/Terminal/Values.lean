module

public import ZkLeanVM.Terminal.Sound
public import ZkLeanVM.Whir.Round

@[expose] public section

/-!
# The values of the terminal opening's statements

How many values each group of the opening's statements has (`grouped_values`): the opening's
first challenge combines them, so their number bounds its bad values.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Logup ZkLeanVM.Vm ZkLeanVM.Whir

theorem length_rhsVals_filterMap {ι : Type} (f : ι → Option SparseStatement) (c : ℕ) :
    ∀ l : List ι, (∀ x ∈ l, ∀ y, f x = some y → y.values.length ≤ c) →
      (rhsVals (l.filterMap f)).length ≤ c * l.length
  | [], _ => by simp [rhsVals]
  | x :: l, h => by
    have ih := length_rhsVals_filterMap f c l fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    rw [List.length_cons, Nat.mul_succ]
    cases hfx : f x with
    | none =>
      rw [List.filterMap_cons_none hfx]
      omega
    | some y =>
      have hy := h x List.mem_cons_self y hfx
      rw [List.filterMap_cons_some hfx]
      show (rhsVals ([y] ++ l.filterMap f)).length ≤ _
      rw [rhsVals_append, List.length_append]
      have : (rhsVals [y]).length = y.values.length := by simp [rhsVals]
      omega

theorem length_rhsVals_flatMap {ι : Type} (f : ι → List SparseStatement) (c : ℕ) :
    ∀ l : List ι, (∀ x ∈ l, (rhsVals (f x)).length ≤ c) →
      (rhsVals (l.flatMap f)).length ≤ c * l.length
  | [], _ => by simp [rhsVals]
  | x :: l, h => by
    have ih := length_rhsVals_flatMap f c l fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    rw [List.flatMap_cons, rhsVals_append, List.length_append, List.length_cons, Nat.mul_succ]
    have := h x List.mem_cons_self
    omega

theorem flatMap_singleton_map {ι κ : Type} (f : ι → κ) :
    ∀ l : List ι, l.flatMap (fun x => [f x]) = l.map f
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_cons, flatMap_singleton_map f l]
    rfl

theorem length_rhsVals_map {ι : Type} (f : ι → SparseStatement) (c : ℕ) (l : List ι)
    (h : ∀ x ∈ l, (f x).values.length ≤ c) : (rhsVals (l.map f)).length ≤ c * l.length := by
  have := length_rhsVals_flatMap (fun x => [f x]) c l fun x hx => by
    simpa [rhsVals] using h x hx
  rwa [flatMap_singleton_map] at this

theorem getD_find?_prop {α : Type} {p : α → Bool} {l : List α} {d x : α} (P : α → Prop)
    (hd : P d) (hl : ∀ y ∈ l, P y) (h : (l.find? p).getD d = x) : P x := by
  subst h
  cases hf : l.find? p with
  | none => exact hd
  | some y => exact hl y (List.mem_of_find?_eq_some hf)

/-- The evaluations a section gives, at most. -/
def tClaimMax : ℕ :=
  (tables.map fun t => t.nColumns + t.nShift + 5 * ((t.nBusInteractions + 7) / 8)).foldl max 21

/-- A section's groups, at most. -/
def tGroupMax : ℕ := (tables.map fun t => (t.nBusInteractions + 7) / 8).foldl max 1

/-- **The values of a group of the opening's statements, at most**, the fixed commitment's own
being at most `Mf`. -/
def tValues (Mf : ℕ) : ℕ := max (88 + 6 * tClaimMax) (max (Mf + 40) (25 * tGroupMax))

theorem section_sizes {logMemory lb he hx hp : ℕ} {s : Section}
    (hs : s ∈ (layout logMemory lb (wh3 he hx hp)).1) :
    s.claimCount ≤ tClaimMax ∧ s.groups.length ≤ tGroupMax := by
  rcases section_cases (layout_core logMemory lb (wh3 he hx hp)) hs with
    ⟨ht, hg⟩ | ⟨t, h, hth, ht, -, hg⟩
  · simp only [Section.claimCount, ht, hg, List.length_cons, List.length_nil]
    exact ⟨(le_foldl_max _ 21).1, (le_foldl_max _ 1).1⟩
  · have htab : t ∈ tables := List.mem_map_of_mem (f := Prod.fst) hth
    simp only [Section.claimCount, ht, hg, List.length_map, List.length_range]
    exact ⟨(le_foldl_max _ 21).2 _ (List.mem_map_of_mem (f := fun t : Table =>
        t.nColumns + t.nShift + 5 * ((t.nBusInteractions + 7) / 8)) htab),
      (le_foldl_max _ 1).2 _ (List.mem_map_of_mem (f := fun t : Table =>
        (t.nBusInteractions + 7) / 8) htab)⟩

set_option maxHeartbeats 1600000 in
/-- **Each group of the opening's statements has at most `tValues Mf` values.** -/
theorem grouped_values {nVars logMemory bytecodeLog fixedOffset he hx hp Mf : ℕ}
    {claims : List (List EF)} {sc beta : List EF} {initial fixed : List SparseStatement}
    (hinit : (rhsVals initial).length ≤ 2) (hfix : (rhsVals fixed).length ≤ Mf)
    (hcl : List.Forall₂ (fun (s : Section) (v : List EF) => v.length = s.claimCount)
      (layout logMemory bytecodeLog (wh3 he hx hp)).1 claims) :
    ∀ g ∈ groupedStatements nVars logMemory bytecodeLog fixedOffset
      (layout logMemory bytecodeLog (wh3 he hx hp)).1 claims sc beta (wh3 he hx hp) initial fixed,
      (rhsVals g).length ≤ tValues Mf := by
  intro g hg
  have hlen : (layout logMemory bytecodeLog (wh3 he hx hp)).1.length = 5 := by
    have := (layout_core logMemory bytecodeLog (wh3 he hx hp)).length_eq
    rw [List.length_map] at this
    rw [this]
    rfl
  have hzl : (List.zip (layout logMemory bytecodeLog (wh3 he hx hp)).1 claims).length ≤ 5 := by
    rw [List.length_zip]
    omega
  have hmem : ∀ x ∈ List.zip (layout logMemory bytecodeLog (wh3 he hx hp)).1 claims,
      x.2.length ≤ tClaimMax ∧ x.1.groups.length ≤ tGroupMax := fun x hx' => by
    have h1 := section_sizes (List.of_mem_zip hx').1
    have h2 : x.2.length = x.1.claimCount := (List.forall₂_iff_zip.mp hcl).2 hx'
    exact ⟨h2 ▸ h1.1, h1.2⟩
  generalize (layout logMemory bytecodeLog (wh3 he hx hp)).1 = secs at hg hzl hmem
  unfold groupedStatements at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  unfold tValues
  rcases hg with rfl | rfl | rfl
  · rw [rhsVals_append, rhsVals_append, List.length_append, List.length_append]
    refine le_trans (Nat.add_le_add (Nat.add_le_add hinit
      (length_rhsVals_filterMap _ 16 _ ?_))
      (length_rhsVals_flatMap _ (2 + 2 * tClaimMax) _ ?_)) ?_
    · rintro ⟨s, values⟩ - y hy
      dsimp only at hy
      split_ifs at hy
      · obtain rfl := Option.some.inj hy
        simp [List.length_flatMap]
      · obtain rfl := Option.some.inj hy
        simp
    · rintro ⟨⟨t, h⟩, i⟩ -
      dsimp only
      generalize hpr : (List.find? (fun x : Section × List EF => x.1.kind == 2 + i)
        (secs.zip claims)).getD ({ kind := 0, table := none, logRows := 0, groups := [] }, [])
        = pr
      have hv : pr.2.length ≤ tClaimMax :=
        getD_find?_prop (fun pr : Section × List EF => pr.2.length ≤ tClaimMax)
          (Nat.zero_le _) (fun y hy => (hmem y hy).1) hpr
      rw [rhsVals_append, rhsVals_append, List.length_append, List.length_append]
      refine le_trans (Nat.add_le_add (Nat.add_le_add (?_ : _ ≤ 2) (?_ : _ ≤ pr.2.length))
        (?_ : _ ≤ pr.2.length)) (by omega)
      · split_ifs <;> simp [rhsVals]
      · split_ifs <;> simp [rhsVals]
      · simp [rhsVals]
    · have : (wh3 he hx hp).zipIdx.length = 3 := rfl
      rw [this]
      omega
  · rw [rhsVals_append, List.length_append]
    refine le_trans (Nat.add_le_add hfix (length_rhsVals_filterMap _ 8 _ ?_)) ?_
    · rintro ⟨s, values⟩ - y hy
      dsimp only at hy
      split_ifs at hy
      · obtain rfl := Option.some.inj hy
        simp
    · omega
  · refine le_trans (length_rhsVals_map _ (5 * tGroupMax) _ ?_) ?_
    · rintro ⟨s, values⟩ hx'
      have := (hmem _ hx').2
      dsimp only at this ⊢
      simp only [List.length_map, List.length_range]
      omega
    · have := Nat.mul_le_mul_left (5 * tGroupMax) hzl
      omega

end ZkLeanVM.Terminal
