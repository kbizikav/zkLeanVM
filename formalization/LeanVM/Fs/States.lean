module

public import LeanVM.Fs.Coins

@[expose] public section

/-!
# Counting Poseidon states

The lazily sampled permutation draws a fresh answer among the states not yet used, in the order of
`allStates`. Here: `allStates` lists every state once (`mem_allStates`, `allStates_nodup`), so the
mean over a fresh state is at most the sum over all states divided by the number of states left
(`ex_freshState_le_sum`); and a state is a capacity and a rate, eight field elements each
(`sum_states`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm

/-- Eight field elements, as a function. -/
abbrev Half : Type := Fin 8 → F

/-- A state's capacity: its first eight elements. -/
def capOf (s : PoseidonState) : List F := s.toList.take 8

/-- A state's rate: its last eight elements. -/
def rateOf (s : PoseidonState) : List F := s.toList.drop 8

/-- A state, as a function. -/
def stateEquiv : PoseidonState ≃ (Fin 16 → F) where
  toFun v := fun i => v[i]
  invFun := Vector.ofFn
  left_inv v := Vector.ext fun i hi => by simp
  right_inv g := funext fun i => by simp

/-- States are finite. A proof object only: it is never enumerated. -/
noncomputable instance instFintypeState : Fintype PoseidonState :=
  Fintype.ofEquiv _ stateEquiv.symm

/-- A state, as a capacity and a rate. -/
def splitEquiv : PoseidonState ≃ Half × Half where
  toFun s := (fun i => s[i.val], fun i => s[i.val + 8])
  invFun p := Vector.ofFn fun i : Fin 16 =>
    if h : i.val < 8 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 8, by omega⟩
  left_inv s := Vector.ext fun i hi => by
    simp only [Vector.getElem_ofFn]
    split
    · rfl
    · next h => simp [Nat.sub_add_cancel (Nat.le_of_not_lt h)]
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp
    · simp

theorem capOf_split (c r : Half) : capOf (splitEquiv.symm (c, r)) = List.ofFn c := by
  apply List.ext_getElem
  · simp [capOf, splitEquiv]
  · intro i h₁ h₂
    have hi : i < 8 := by simpa using h₂
    rw [List.getElem_ofFn]
    simp [capOf, splitEquiv, hi]

theorem rateOf_split (c r : Half) : rateOf (splitEquiv.symm (c, r)) = List.ofFn r := by
  apply List.ext_getElem
  · simp [rateOf, splitEquiv]
  · intro i h₁ h₂
    rw [List.getElem_ofFn]
    simp [rateOf, splitEquiv]

/-- A sum over the states is a sum over the capacities and the rates. -/
theorem sum_states (g : PoseidonState → ℚ) :
    ∑ s, g s = ∑ c : Half, ∑ r : Half, g (splitEquiv.symm (c, r)) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp splitEquiv.symm]

theorem card_half : Fintype.card Half = P ^ 8 := by
  simp [Half]

/-! ## Every state, once -/

theorem stateOfNat_eq {n : ℕ} (h : n < P ^ 16) :
    stateOfNat n = stateEquiv.symm (finFunctionFinEquiv.symm ⟨n, h⟩) := rfl

theorem mem_allStates (s : PoseidonState) : s ∈ allStates := by
  refine List.mem_map.mpr ⟨(finFunctionFinEquiv (stateEquiv s)).val, List.mem_range.mpr
    (finFunctionFinEquiv (stateEquiv s)).isLt, ?_⟩
  rw [stateOfNat_eq (finFunctionFinEquiv (stateEquiv s)).isLt, Fin.eta,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem allStates_nodup : allStates.Nodup := by
  refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
  have ha' : a < P ^ 16 := List.mem_range.mp ha
  have hb' : b < P ^ 16 := List.mem_range.mp hb
  rw [stateOfNat_eq ha', stateOfNat_eq hb'] at hab
  have := finFunctionFinEquiv.symm.injective (stateEquiv.symm.injective hab)
  exact congrArg Fin.val this

theorem length_allStates : allStates.length = stateCount := by
  simp [allStates]

/-- A sum over `allStates` is the sum over the states. -/
theorem sum_allStates (f : PoseidonState → ℚ) : (allStates.map f).sum = ∑ s, f s := by
  rw [← List.sum_toFinset f allStates_nodup]
  exact Finset.sum_congr (Finset.eq_univ_of_forall fun s => List.mem_toFinset.mpr (mem_allStates s))
    fun _ _ => rfl

/-- **The mean over a fresh state** of a function that is never negative: at most its sum over
every state, divided by the number of states that are not used. -/
theorem ex_freshState_le_sum (used : List PoseidonState) (hused : used.length < stateCount)
    (f : PoseidonState → ℚ) (hf : ∀ s, 0 ≤ f s) :
    Ex (freshState used) f ≤ (∑ s, f s) / ((stateCount : ℚ) - used.length) := by
  have hlen : stateCount - used.length ≤ (allStates.filter (· ∉ used)).length := by
    have h1 := List.length_eq_length_filter_add (l := allStates) (fun s => decide (s ∉ used))
    have h2 : (allStates.filter fun s => !decide (s ∉ used)).length ≤ used.length := by
      have hnd : (allStates.filter fun s => !decide (s ∉ used)).Nodup := allStates_nodup.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      refine (Finset.card_le_card (t := used.toFinset) fun s hs => ?_).trans
        (List.toFinset_card_le used)
      rw [List.mem_toFinset, List.mem_filter] at hs
      rw [List.mem_toFinset]
      simpa using hs.2
    rw [length_allStates] at h1
    omega
  have hpos : 0 < stateCount - used.length := Nat.sub_pos_of_lt hused
  have hne : allStates.filter (· ∉ used) ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  unfold freshState
  rw [ex_uniformElementOr _ _ hne]
  have hsum : ((allStates.filter (· ∉ used)).map f).sum ≤ ∑ s, f s := by
    rw [← sum_allStates]
    exact (List.filter_sublist.map f).sum_le_sum fun a ha => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
      exact hf s
  have hsum0 : 0 ≤ ∑ s, f s := Finset.sum_nonneg fun s _ => hf s
  have hq : (0 : ℚ) < (stateCount : ℚ) - used.length := by
    have : ((stateCount - used.length : ℕ) : ℚ) = (stateCount : ℚ) - used.length :=
      Nat.cast_sub hused.le
    rw [← this]; exact_mod_cast hpos
  have hq' : (stateCount : ℚ) - used.length ≤ ((allStates.filter (· ∉ used)).length : ℚ) := by
    have : ((stateCount - used.length : ℕ) : ℚ) = (stateCount : ℚ) - used.length :=
      Nat.cast_sub hused.le
    rw [← this]; exact_mod_cast hlen
  calc ((allStates.filter (· ∉ used)).map f).sum / ((allStates.filter (· ∉ used)).length : ℚ)
      ≤ (∑ s, f s) / ((allStates.filter (· ∉ used)).length : ℚ) :=
        div_le_div_of_nonneg_right hsum (le_trans hq.le hq')
    _ ≤ (∑ s, f s) / ((stateCount : ℚ) - used.length) :=
        div_le_div_of_nonneg_left hsum0 hq hq'

end LeanVM.Fs
