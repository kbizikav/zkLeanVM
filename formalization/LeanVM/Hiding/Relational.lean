module

public import LeanVM.Hiding.Hidden
public import LeanVM.Fs.Experiment
public import LeanVM.Fs.Cost

@[expose] public section

/-!
# Hidden edges, then a continuation

`ex_hidden` compares a game's result from two sets of edges, the first holding the second and
the edges `H`. `ex_hidden_rel` lets the game end in continuations that read the edges, given how
far apart they are on edges still so related. `ex_withEdges` compares a game run on all the
edges with one that answers from `H` first and asks the permutation for the rest.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs

variable {α : Type}

open Classical in
/-- `hitPr`, ending in `β` of the result and the edges. -/
noncomputable def hitPrB (H : Edges) (β : α → Edges → ℚ) : Comp α → Edges → ℚ
  | .pure a, E => β a E
  | .query q k, E =>
    if Hits H q then 1 else Ex (lazyPermutation q E) fun p => hitPrB H β (k p.1) p.2

theorem hitPrB_nonneg (H : Edges) {β : α → Edges → ℚ} (hβ : ∀ a E, 0 ≤ β a E) (k : Comp α) :
    ∀ E, 0 ≤ hitPrB H β k E := by
  induction k with
  | pure a => exact fun E => hβ a E
  | query q k ih =>
    intro E
    rw [hitPrB]
    split
    · norm_num
    · exact ex_nonneg _ fun p => ih p.1 p.2

/-- **A game cannot tell edges it does not read, whatever follows.** From edges `E₁` that hold
those of `E₂` and the edges `H`, a game ending in `g₁` from `E₁` and in `g₂` from `E₂` returns
alike but for the probability that it reads an edge of `H`, `|H| / (P^16 - N)` a call, and `β`
at its end, which bounds the continuations on edges still so related. -/
theorem ex_hidden_rel (H : Edges) {g₁ g₂ : α → Edges → ℚ} (hg₁ : ∀ a E, 0 ≤ g₁ a E ∧ g₁ a E ≤ 1)
    (hg₂ : ∀ a E, 0 ≤ g₂ a E ∧ g₂ a E ≤ 1) {β : α → Edges → ℚ} (hβ : ∀ a E, 0 ≤ β a E) {N : ℕ}
    (hN : N + H.length < stateCount)
    (hend : ∀ a E₁ E₂, Inj E₁ → Inj E₂ → Splits E₁ E₂ H → E₂.length ≤ N →
      |g₁ a E₁ - g₂ a E₂| ≤ β a E₂) (k : Comp α) :
    ∀ (Q : ℕ) (E₁ E₂ : Edges), Free.QueryCostAtMost permutationCallCost k Q →
      Inj E₁ → Inj E₂ → Splits E₁ E₂ H → E₂.length + Q ≤ N →
      |Ex ((k.interp lazyPermutation).run E₁) (fun p => g₁ p.1 p.2)
        - Ex ((k.interp lazyPermutation).run E₂) (fun p => g₂ p.1 p.2)|
        ≤ hitPrB H β k E₂ + Q * (H.length / ((stateCount : ℚ) - N)) := by
  have hpos : (0 : ℚ) < (stateCount : ℚ) - N := by
    have : (N : ℚ) < stateCount := by exact_mod_cast (by omega : N < stateCount)
    linarith
  have hc : 0 ≤ (H.length : ℚ) / ((stateCount : ℚ) - N) := div_nonneg (Nat.cast_nonneg _) hpos.le
  set c := (H.length : ℚ) / ((stateCount : ℚ) - N)
  have hunit₁ : ∀ (k : Comp α) E, 0 ≤ Ex ((k.interp lazyPermutation).run E) (fun p => g₁ p.1 p.2) ∧
      Ex ((k.interp lazyPermutation).run E) (fun p => g₁ p.1 p.2) ≤ 1 :=
    fun k E => ex_unit _ fun p => hg₁ p.1 p.2
  have hunit₂ : ∀ (k : Comp α) E, 0 ≤ Ex ((k.interp lazyPermutation).run E) (fun p => g₂ p.1 p.2) ∧
      Ex ((k.interp lazyPermutation).run E) (fun p => g₂ p.1 p.2) ≤ 1 :=
    fun k E => ex_unit _ fun p => hg₂ p.1 p.2
  have hX : (H.map Prod.snd).length = H.length := List.length_map _
  have hY : (H.map Prod.fst).length = H.length := List.length_map _
  induction k with
  | pure a =>
    intro Q E₁ E₂ _ hi₁ hi₂ hs hlen
    rw [ex_run_pure, ex_run_pure, hitPrB]
    have := hend a E₁ E₂ hi₁ hi₂ hs (by omega)
    have := mul_nonneg (Nat.cast_nonneg Q) hc
    linarith
  | query q k ih =>
    intro Q E₁ E₂ hQ hi₁ hi₂ hs hlen
    by_cases hhit : Hits H q
    · rw [hitPrB]
      simp only [hhit, ↓reduceIte]
      have h1 := hunit₁ (.query q k) E₁
      have h2 := hunit₂ (.query q k) E₂
      have := mul_nonneg (Nat.cast_nonneg Q) hc
      rw [abs_le]
      constructor <;> linarith
    rw [hitPrB, ex_run_query, ex_run_query]
    simp only [hhit, ↓reduceIte]
    obtain ⟨hcost, hk⟩ := hQ
    have hbnd : ∀ r E, 0 ≤ hitPrB H β (k r) E + ((Q - 1 : ℕ) : ℚ) * c := fun r E =>
      add_nonneg (hitPrB_nonneg H hβ (k r) E) (mul_nonneg (Nat.cast_nonneg _) hc)
    have hle : 1 ≤ Q → ((Q - 1 : ℕ) : ℚ) * c + c ≤ Q * c := fun h => by
      rw [Nat.cast_sub h, Nat.cast_one]; linarith
    cases q with
    | coin n =>
      rw [ex_lazy_coin, ex_lazy_coin, ex_lazy_coin]
      refine (abs_ex_sub_le _ fun i => ih i Q E₁ E₂ (by simpa [permutationCallCost] using hk i)
        hi₁ hi₂ hs hlen).trans ?_
      rw [ex_add_const]
    | permutation pq =>
      cases pq with
      | forward x =>
        have hx : x ∉ H.map Prod.fst := hhit
        have h1Q : 1 ≤ Q := hcost
        have := hle h1Q
        have hl := lookup_agree hi₁ hi₂ hs hx
        cases hl₂ : List.lookup x E₂ with
        | some y =>
          rw [lazy_forward_some (hl.trans hl₂), lazy_forward_some hl₂, ex_pure', ex_pure',
            ex_pure']
          refine (ih y (Q - 1) E₁ E₂ (hk y) hi₁ hi₂ hs (by omega)).trans ?_
          linarith
        | none =>
          have hl₁ := hl.trans hl₂
          rw [lazy_forward_none hl₁, lazy_forward_none hl₂, ex_map, ex_map, ex_map]
          have hsn := splits_snd hs
          refine (fresh_step (X := H.map Prod.snd) (N := N)
            (b := fun y => hitPrB H β (k y) ((x, y) :: E₂) + ((Q - 1 : ℕ) : ℚ) * c) hsn.1 hsn.2
            (by rw [List.length_map]; omega) (by rw [hX]; exact hN)
            (fun y => hunit₁ _ _) (fun y => hunit₂ _ _) (fun y => hbnd y _) fun y hy => ?_).trans ?_
          · have hx₁ := lookup_eq_none.mp hl₁
            have hx₂ := lookup_eq_none.mp hl₂
            exact ih y (Q - 1) _ _ (hk y) (inj_cons hi₁ hx₁ hy)
              (inj_cons hi₂ hx₂ fun h => hy (hsn.1 _ h)) (splits_cons hs _)
              (by rw [List.length_cons]; omega)
          · rw [hX, Function.comp_def, ex_add_const]
            linarith
      | inverse y =>
        have hy : y ∉ (H.map Prod.swap).map Prod.fst := by rw [fst_swap]; exact hhit
        have h1Q : 1 ≤ Q := hcost
        have := hle h1Q
        have hl := lookup_agree (inj_swap hi₁) (inj_swap hi₂) (splits_swap hs) hy
        cases hl₂ : List.lookup y (E₂.map Prod.swap) with
        | some x =>
          rw [lazy_inverse_some (hl.trans hl₂), lazy_inverse_some hl₂, ex_pure', ex_pure',
            ex_pure']
          refine (ih x (Q - 1) E₁ E₂ (hk x) hi₁ hi₂ hs (by omega)).trans ?_
          linarith
        | none =>
          have hl₁ := hl.trans hl₂
          rw [lazy_inverse_none hl₁, lazy_inverse_none hl₂, ex_map, ex_map, ex_map]
          have hsf := splits_fst hs
          refine (fresh_step (X := H.map Prod.fst) (N := N)
            (b := fun x => hitPrB H β (k x) ((x, y) :: E₂) + ((Q - 1 : ℕ) : ℚ) * c) hsf.1 hsf.2
            (by rw [List.length_map]; omega) (by rw [hY]; exact hN)
            (fun x => hunit₁ _ _) (fun x => hunit₂ _ _) (fun x => hbnd x _) fun x hx => ?_).trans ?_
          · have hy₁ := lookup_eq_none.mp hl₁
            have hy₂ := lookup_eq_none.mp hl₂
            rw [fst_swap] at hy₁ hy₂
            exact ih x (Q - 1) _ _ (hk x) (inj_cons hi₁ hx hy₁)
              (inj_cons hi₂ (fun h => hx (hsf.1 _ h)) hy₂) (splits_cons hs _)
              (by rw [List.length_cons]; omega)
          · rw [hY, Function.comp_def, ex_add_const]
            linarith

/-! ## Answering from edges first -/

/-- The game with each call that an edge of `H` answers taken from `H`, without asking the
permutation. -/
def withEdges (H : Edges) : Comp α → Comp α
  | .pure a => .pure a
  | .query (.coin n) k => .query (.coin n) fun i => withEdges H (k i)
  | .query (.permutation (.forward x)) k =>
    match H.lookup x with
    | some y => withEdges H (k y)
    | none => .query (.permutation (.forward x)) fun y => withEdges H (k y)
  | .query (.permutation (.inverse y)) k =>
    match (H.map Prod.swap).lookup y with
    | some x => withEdges H (k x)
    | none => .query (.permutation (.inverse y)) fun x => withEdges H (k x)

theorem qc_withEdges (H : Edges) (k : Comp α) : ∀ Q,
    Free.QueryCostAtMost permutationCallCost k Q →
    Free.QueryCostAtMost permutationCallCost (withEdges H k) Q := by
  induction k with
  | pure a => intro Q _; trivial
  | query q k ih =>
    intro Q hQ
    obtain ⟨hcost, hk⟩ := hQ
    cases q with
    | coin n => exact ⟨hcost, fun i => ih i Q (by simpa [permutationCallCost] using hk i)⟩
    | permutation pq =>
      cases pq with
      | forward x =>
        simp only [withEdges]
        split
        · next y _ => exact qc_mono (by omega) (ih y _ (hk y))
        · exact ⟨hcost, fun y => ih y _ (hk y)⟩
      | inverse y =>
        simp only [withEdges]
        split
        · next x _ => exact qc_mono (by omega) (ih x _ (hk x))
        · exact ⟨hcost, fun x => ih x _ (hk x)⟩

/-- **Edges kept apart answer as edges in the table**: run on edges `E₁` that hold those of
`E₂` and of `H`, a game returns as when run on `E₂` answered from `H` first, but for
`|H| / (P^16 - N)` a call, the chance that the permutation's answer is one of `H`. -/
theorem ex_withEdges (H : Edges) {f : α → ℚ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) {N : ℕ}
    (hN : N + H.length < stateCount) (k : Comp α) :
    ∀ (Q : ℕ) (E₁ E₂ : Edges), Free.QueryCostAtMost permutationCallCost k Q →
      Inj E₁ → Inj E₂ → Splits E₁ E₂ H → E₂.length + Q ≤ N →
      |Ex ((k.interp lazyPermutation).run E₁) (fun p => f p.1)
        - Ex (((withEdges H k).interp lazyPermutation).run E₂) (fun p => f p.1)|
        ≤ Q * (H.length / ((stateCount : ℚ) - N)) := by
  have hpos : (0 : ℚ) < (stateCount : ℚ) - N := by
    have : (N : ℚ) < stateCount := by exact_mod_cast (by omega : N < stateCount)
    linarith
  have hc : 0 ≤ (H.length : ℚ) / ((stateCount : ℚ) - N) := div_nonneg (Nat.cast_nonneg _) hpos.le
  set c := (H.length : ℚ) / ((stateCount : ℚ) - N)
  have hunit : ∀ (k : Comp α) E, 0 ≤ Ex ((k.interp lazyPermutation).run E) (fun p => f p.1) ∧
      Ex ((k.interp lazyPermutation).run E) (fun p => f p.1) ≤ 1 :=
    fun k E => ex_unit _ fun p => hf p.1
  have hX : (H.map Prod.snd).length = H.length := List.length_map _
  have hY : (H.map Prod.fst).length = H.length := List.length_map _
  induction k with
  | pure a =>
    intro Q E₁ E₂ _ _ _ _ _
    show |Ex ((((Free.pure a : Comp α)).interp lazyPermutation).run E₁) _
      - Ex ((((Free.pure a : Comp α)).interp lazyPermutation).run E₂) _| ≤ _
    rw [ex_run_pure, ex_run_pure, sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg Q) hc
  | query q k ih =>
    intro Q E₁ E₂ hQ hi₁ hi₂ hs hlen
    obtain ⟨hcost, hk⟩ := hQ
    have hle : 1 ≤ Q → ((Q - 1 : ℕ) : ℚ) * c + c ≤ Q * c := fun h => by
      rw [Nat.cast_sub h, Nat.cast_one]; linarith
    have hQ1 : 1 ≤ Q → ((Q - 1 : ℕ) : ℚ) * c ≤ Q * c := fun h => by linarith [hle h]
    cases q with
    | coin n =>
      show |Ex (((Free.query (.coin n) k : Comp α).interp lazyPermutation).run E₁) _
        - Ex (((Free.query (.coin n) fun i => withEdges H (k i) : Comp α).interp
          lazyPermutation).run E₂) _| ≤ _
      rw [ex_run_query, ex_run_query, ex_lazy_coin, ex_lazy_coin]
      refine (abs_ex_sub_le _ fun i => ih i Q E₁ E₂ (by simpa [permutationCallCost] using hk i)
        hi₁ hi₂ hs hlen).trans ?_
      rw [ex_const]
    | permutation pq =>
      cases pq with
      | forward x =>
        have h1Q : 1 ≤ Q := hcost
        cases hH : H.lookup x with
        | some y =>
          have hxy : (x, y) ∈ E₁ := (hs _).mpr (Or.inr (mem_of_lookup hH))
          have hl₁ : List.lookup x E₁ = some y := (lookup_eq_some hi₁.1).mpr hxy
          have hw : withEdges H (.query (.permutation (.forward x)) k) = withEdges H (k y) := by
            simp only [withEdges, hH]
          rw [hw, ex_run_query, lazy_forward_some hl₁, ex_pure']
          exact (ih y (Q - 1) E₁ E₂ (hk y) hi₁ hi₂ hs (by omega)).trans (hQ1 h1Q)
        | none =>
          have hx : x ∉ H.map Prod.fst := lookup_eq_none.mp hH
          have hw : withEdges H (.query (.permutation (.forward x)) k)
              = .query (.permutation (.forward x)) fun y => withEdges H (k y) := by
            simp only [withEdges, hH]
          rw [hw, ex_run_query, ex_run_query]
          have hl := lookup_agree hi₁ hi₂ hs hx
          cases hl₂ : List.lookup x E₂ with
          | some y =>
            rw [lazy_forward_some (hl.trans hl₂), lazy_forward_some hl₂, ex_pure', ex_pure']
            exact (ih y (Q - 1) E₁ E₂ (hk y) hi₁ hi₂ hs (by omega)).trans (hQ1 h1Q)
          | none =>
            have hl₁ := hl.trans hl₂
            rw [lazy_forward_none hl₁, lazy_forward_none hl₂, ex_map, ex_map]
            have hsn := splits_snd hs
            have := hle h1Q
            refine (fresh_step (X := H.map Prod.snd) (N := N)
              (b := fun _ => ((Q - 1 : ℕ) : ℚ) * c) hsn.1 hsn.2
              (by rw [List.length_map]; omega) (by rw [hX]; exact hN)
              (fun y => hunit _ _) (fun y => hunit _ _)
              (fun y => mul_nonneg (Nat.cast_nonneg _) hc) fun y hy => ?_).trans ?_
            · have hx₁ := lookup_eq_none.mp hl₁
              have hx₂ := lookup_eq_none.mp hl₂
              exact ih y (Q - 1) _ _ (hk y) (inj_cons hi₁ hx₁ hy)
                (inj_cons hi₂ hx₂ fun h => hy (hsn.1 _ h)) (splits_cons hs _)
                (by rw [List.length_cons]; omega)
            · rw [hX, ex_const]
              linarith
      | inverse y =>
        have h1Q : 1 ≤ Q := hcost
        cases hH : (H.map Prod.swap).lookup y with
        | some x =>
          have hxy : (x, y) ∈ E₁ := (hs _).mpr (Or.inr (mem_of_lookup_swap hH))
          have hl₁ : List.lookup y (E₁.map Prod.swap) = some x :=
            (lookup_eq_some (inj_swap hi₁).1).mpr (mem_swap.mpr hxy)
          have hw : withEdges H (.query (.permutation (.inverse y)) k) = withEdges H (k x) := by
            simp only [withEdges, hH]
          rw [hw, ex_run_query, lazy_inverse_some hl₁, ex_pure']
          exact (ih x (Q - 1) E₁ E₂ (hk x) hi₁ hi₂ hs (by omega)).trans (hQ1 h1Q)
        | none =>
          have hy : y ∉ (H.map Prod.swap).map Prod.fst := lookup_eq_none.mp hH
          have hw : withEdges H (.query (.permutation (.inverse y)) k)
              = .query (.permutation (.inverse y)) fun x => withEdges H (k x) := by
            simp only [withEdges, hH]
          rw [hw, ex_run_query, ex_run_query]
          have hl := lookup_agree (inj_swap hi₁) (inj_swap hi₂) (splits_swap hs) hy
          cases hl₂ : List.lookup y (E₂.map Prod.swap) with
          | some x =>
            rw [lazy_inverse_some (hl.trans hl₂), lazy_inverse_some hl₂, ex_pure', ex_pure']
            exact (ih x (Q - 1) E₁ E₂ (hk x) hi₁ hi₂ hs (by omega)).trans (hQ1 h1Q)
          | none =>
            have hl₁ := hl.trans hl₂
            rw [lazy_inverse_none hl₁, lazy_inverse_none hl₂, ex_map, ex_map]
            have hsf := splits_fst hs
            have := hle h1Q
            refine (fresh_step (X := H.map Prod.fst) (N := N)
              (b := fun _ => ((Q - 1 : ℕ) : ℚ) * c) hsf.1 hsf.2
              (by rw [List.length_map]; omega) (by rw [hY]; exact hN)
              (fun x => hunit _ _) (fun x => hunit _ _)
              (fun x => mul_nonneg (Nat.cast_nonneg _) hc) fun x hx => ?_).trans ?_
            · have hy₁ := lookup_eq_none.mp hl₁
              have hy₂ := lookup_eq_none.mp hl₂
              rw [fst_swap] at hy₁ hy₂
              exact ih x (Q - 1) _ _ (hk x) (inj_cons hi₁ hx hy₁)
                (inj_cons hi₂ (fun h => hx (hsf.1 _ h)) hy₂) (splits_cons hs _)
                (by rw [List.length_cons]; omega)
            · rw [hY, ex_const]
              linarith

end LeanVM.Hiding
