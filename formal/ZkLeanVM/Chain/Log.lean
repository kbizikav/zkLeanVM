module

public import ZkLeanVM.Fs.Experiment

@[expose] public section

/-!
# Session bounds for a shared log

The capacity of a claim reduction is fixed by its program and need not
have the form of a sponge IV. A fixed bijection of states sends it to a
standard IV. Relabel both ends of each edge, including inverse queries.
The bound applies to the original game, so different initial capacities
can be analysed on the very same sample.
-/

namespace ZkLeanVM.Fs

open ZkStatement.Rpm

abbrev Relabel := Equiv.Perm PoseidonState

def relabel (σ : Relabel) (E : Edges) : Edges :=
  E.map (Prod.map σ σ)

theorem relabel_refl (E : Edges) : relabel (Equiv.refl _) E = E := by
  simp [relabel, Prod.map_def, Function.id_def]

private theorem fresh_relabel (σ : Relabel) (used : List PoseidonState)
    (hu : used.length < stateCount) (f : PoseidonState → ℚ) :
    Ex (freshState used) (fun z => f (σ z)) = Ex (freshState (used.map σ)) f := by
  have perm : ((allStates.filter (· ∉ used)).map σ).Perm
      (allStates.filter (· ∉ used.map σ)) := by
    refine (List.perm_ext_iff_of_nodup ((allStates_nodup.filter _).map σ.injective)
      (allStates_nodup.filter _)).mpr ?_
    intro x
    obtain ⟨x, rfl⟩ := σ.surjective x
    simp [List.mem_filter, mem_allStates, List.mem_map, σ.injective.eq_iff]
    exact ⟨fun h _ hy he => h (he ▸ hy), fun h hx => h _ hx rfl⟩
  have hn : allStates.filter (· ∉ used) ≠ [] := by
    intro h
    have hs : allStates.toFinset ⊆ used.toFinset := by
      intro x hx
      by_contra hnot
      have hm : x ∈ allStates.filter (· ∉ used) := by
        simpa [List.mem_filter, mem_allStates] using hnot
      rw [h] at hm
      exact List.not_mem_nil hm
    have := (Finset.card_le_card hs).trans (List.toFinset_card_le used)
    rw [List.toFinset_card_of_nodup allStates_nodup, length_allStates] at this
    exact hu.not_ge this
  have hn' : allStates.filter (· ∉ used.map σ) ≠ [] := by
    intro h
    have := perm.length_eq
    rw [List.length_map, h, List.length_nil] at this
    exact hn (List.length_eq_zero_iff.mp this)
  unfold freshState
  rw [ex_uniformElementOr _ _ hn, ex_uniformElementOr _ _ hn', ← (perm.map f).sum_eq,
    ← perm.length_eq, List.length_map, List.map_map]
  rfl

private theorem lookup_relabel {E : Edges} {x : PoseidonState} (σ : Relabel)
    (h : List.lookup x E = none) : List.lookup (σ x) (relabel σ E) = none := by
  rw [List.lookup_eq_none_iff] at *
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  simpa [σ.injective.eq_iff] using h e he

variable {S α : Type}

def Reliable (fam : Family S) (E : Edges) : Prop :=
  NoFail E ∧ ¬ Accepts fam E

theorem Ψ_relabel_fwd (fam : Family S) (σ : Relabel) {N : ℕ} (hN : N < stateCount)
    (E : Edges) (x : PoseidonState) (hlen : E.length < N) (hx : List.lookup x E = none) :
    Ex (freshState (E.map Prod.snd)) (fun y => Ψ fam (relabel σ ((x, y) :: E))) ≤
      Ψ fam (relabel σ E) + fsDelta fam.ε N := by
  have hf := Ψ_fwd fam hN _ _ (by simpa [relabel] using hlen) (lookup_relabel σ hx)
  rw [show (relabel σ E).map Prod.snd = (E.map Prod.snd).map σ by
    simp [relabel, Function.comp_def], ← fresh_relabel σ _ (by simpa using hlen.trans hN)] at hf
  exact hf

/-- The log left by the game is retained in the outcome. No independence
between sessions is needed, and there is no factor for the recursion depth. -/
theorem pr_not_reliable (fam : Family S) (σ : Relabel) (game : Comp α)
    {N : ℕ} (hN : N < stateCount) (hc : game.QueryCostAtMost permutationCallCost N) :
    Pr ((game.interp lazyPermutation).run []) (fun a => ¬ Reliable fam (relabel σ a.2)) ≤
      N * fsDelta fam.ε N := by
  let Φ := fun E => Ψ fam (relabel σ E)
  have h := ex_run_le_potential Φ (fun _ => Ψ_nonneg _ _) N _ (fsDelta_nonneg fam.ε_nonneg hN)
    (Ψ_relabel_fwd fam σ hN)
    (fun E y hlen hy => by
      have hs : (relabel σ E).map Prod.swap = relabel σ (E.map Prod.swap) := by
        simp [relabel, Function.comp_def, Prod.map_def]
      have hi := Ψ_inv fam hN (relabel σ E) (σ y) (by simpa [relabel] using hlen)
        (hs.symm ▸ lookup_relabel σ hy)
      rw [show (relabel σ E).map Prod.fst = (E.map Prod.fst).map σ by
        simp [relabel, Function.comp_def], ← fresh_relabel σ _ (by simpa using hlen.trans hN)] at hi
      exact hi) game []
  have h0 : Φ [] = 0 := Ψ_nil fam
  simp only [capped, budget, List.length_nil, Nat.zero_le, ↓reduceIte, h0, zero_add,
    Nat.sub_zero] at h
  refine le_trans ?_ h
  rw [pr_eq_ex]
  refine ex_mono_may _ fun a ha => ?_
  have hlen : a.2.length ≤ N := by simpa using runs_length game hc (a := a.1) (E₁ := a.2) ha
  rw [ite_eq_left hlen]
  split
  · next hb => exact one_le_Ψ (fun hf => Classical.byContradiction fun hn => hb ⟨hf, hn⟩)
  · exact Ψ_nonneg _ _

end ZkLeanVM.Fs
