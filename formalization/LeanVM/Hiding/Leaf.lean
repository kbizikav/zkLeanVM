module

public import LeanVM.Hiding.Chain

@[expose] public section

/-!
# A salted digest

A digest computed by the sponge, whose first absorbed chunk is hard to guess, tells nothing of
the rest of the input: a game given the digest returns as one given the rate of a uniform state
(`ex_salted`), but for the probability that the game reads one of the sponge's edges, the
probability that the chain meets an edge already there, and the cost of the permutation's
fresh answers being drawn from fewer states.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs

variable {α : Type}

theorem inj_of_append {H E : Edges} (h : Inj (H ++ E)) : Inj E := by
  unfold Inj at h ⊢
  rw [List.map_append, List.map_append] at h
  exact ⟨h.1.of_append_right, h.2.of_append_right⟩

theorem splits_append (H E : Edges) : Splits (H ++ E) E H := fun p => by
  rw [List.mem_append, or_comm]

/-- **A salted digest tells nothing of the rest of its input.** The sponge starts at `s₀`, absorbs
the chunk `c θ`, then the `m` chunks `rest θ`, with `θ` drawn by `T` so that the first input is
any given state with probability at most `ε`. A game `K` given the digest, making at most `Q`
calls of the permutation from the edges `E`, returns as when given the rate of a uniform state,
which depends on neither `c` nor `rest`. -/
theorem ex_salted {Θ : Type} (T : Coins Θ) (s₀ : PoseidonState) (c : Θ → Half)
    (rest : Θ → List Half) {m : ℕ} (hm : ∀ θ, (rest θ).length = m) {ε : ℚ}
    (hsalt : ∀ z, Ex T (fun θ => ind (z = stepInput s₀ (c θ))) ≤ ε)
    (K : Half → Comp α) {f : α → ℚ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) {Q N : ℕ}
    (hK : ∀ d, Free.QueryCostAtMost permutationCallCost (K d) Q) (E : Edges)
    (hE : E.length + Q ≤ N) (hN : N + (m + 1) < stateCount) :
    |Ex T (fun θ => Ex (((absorb s₀ (c θ :: rest θ) >>= fun y => K (splitEquiv y).2).interp
          lazyPermutation).run E) (fun p => f p.1))
      - Ex anyState (fun v => Ex (((K (splitEquiv v).2).interp lazyPermutation).run E)
          (fun p => f p.1))|
      ≤ ind (¬ Inj E) + 2 * (E.length * ε + 2 * E.length / stateCount + m * (E.length + m) * κ)
        + Q * (ε + (m + 1) / (P : ℚ) ^ 8 + m / stateCount)
        + Q * ((m + 1) / ((stateCount : ℚ) - N)) := by
  -- the game after the digest, from any edges
  set G : PoseidonState → Edges → ℚ := fun y E' =>
    Ex (((K (splitEquiv y).2).interp lazyPermutation).run E') (fun p => f p.1) with hGdef
  have hG : ∀ y E', 0 ≤ G y E' ∧ G y E' ≤ 1 := fun y E' => ex_unit _ fun p => hf p.1
  set star := Ex anyState (fun v => G v E) with hstar
  have hε : 0 ≤ ε := (ex_nonneg T fun θ => ind_nonneg _).trans (hsalt s₀)
  have hpos : (0 : ℚ) < (stateCount : ℚ) - N := by
    have : (N : ℚ) < stateCount := by exact_mod_cast (by omega : N < stateCount)
    linarith
  -- the run, as the sponge, then the game
  have hreal : ∀ θ, Ex (((absorb s₀ (c θ :: rest θ) >>= fun y => K (splitEquiv y).2).interp
      lazyPermutation).run E) (fun p => f p.1)
      = Ex (((absorb s₀ (c θ :: rest θ)).interp lazyPermutation).run E) (fun p => G p.1 p.2) := by
    intro θ
    rw [run_bind_eq, ex_bind]
  -- the bound on one outcome of the ideal chain
  set b : PoseidonState × Edges → ℚ := fun p =>
    ind (¬ Inj (p.2 ++ E)) + ind (stateCount ≤ N + p.2.length)
      + hitPr p.2 (K (splitEquiv p.1).2) E + Q * (p.2.length / ((stateCount : ℚ) - N)) with hb
  have hone : ∀ p : PoseidonState × Edges, ¬ Inj (p.2 ++ E) ∨ stateCount ≤ N + p.2.length →
      1 ≤ b p := by
    intro p hp
    have h3 := (hitPr_unit p.2 (K (splitEquiv p.1).2) E).1
    have h4 : 0 ≤ (Q : ℚ) * (p.2.length / ((stateCount : ℚ) - N)) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hpos.le)
    rcases hp with hp | hp
    · simp only [hb, ind_of hp]
      linarith [ind_nonneg (stateCount ≤ N + p.2.length)]
    · simp only [hb, ind_of hp]
      linarith [ind_nonneg (¬ Inj (p.2 ++ E))]
  have hout : ∀ p : PoseidonState × Edges, |G p.1 (p.2 ++ E) - G p.1 E| ≤ b p := by
    intro p
    by_cases hp : ¬ Inj (p.2 ++ E) ∨ stateCount ≤ N + p.2.length
    · have := hone p hp
      have h1 := hG p.1 (p.2 ++ E)
      have h2 := hG p.1 E
      rw [abs_le]
      constructor <;> linarith
    rw [not_or, not_not, not_le] at hp
    have hh := ex_hidden p.2 hf (by omega) (K (splitEquiv p.1).2) Q (p.2 ++ E) E (hK _) hp.1
      (inj_of_append hp.1) (splits_append p.2 E) hE
    refine hh.trans ?_
    simp only [hb, ind_of_not (not_not.mpr hp.1), ind_of_not (not_le.mpr hp.2)]
    linarith
  -- one salt
  have hθ : ∀ θ, |Ex (((absorb s₀ (c θ :: rest θ)).interp lazyPermutation).run E)
      (fun p => G p.1 p.2) - star|
      ≤ bad s₀ (c θ :: rest θ) E + Ex (chain s₀ (c θ :: rest θ) []) b := by
    intro θ
    have h1 := ex_absorb E hG (c θ :: rest θ) s₀ []
    have h2 := abs_ex_sub_le (chain s₀ (c θ :: rest θ) []) hout
    have h3 : Ex (chain s₀ (c θ :: rest θ) []) (fun p => G p.1 E) = star := by
      rw [ex_chain_rate, hstar]
      refine congrArg (Ex anyState) (funext fun v => ?_)
      rw [ex_chainD_congr (splitEquiv v).2 (c θ) (rest θ) (fun d _ =>
        Ex (((K d).interp lazyPermutation).run E) (fun p => f p.1)), ex_const]
    rw [← h3]
    calc _ ≤ |Ex (((absorb s₀ (c θ :: rest θ)).interp lazyPermutation).run ([] ++ E))
            (fun p => G p.1 p.2) - Ex (chain s₀ (c θ :: rest θ) []) (fun p => G p.1 (p.2 ++ E))|
          + |Ex (chain s₀ (c θ :: rest θ) []) (fun p => G p.1 (p.2 ++ E))
            - Ex (chain s₀ (c θ :: rest θ) []) (fun p => G p.1 E)| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h1 h2
  -- the parts of the bound, over the salts
  have hinj : ∀ θ, Ex (chain s₀ (c θ :: rest θ) []) (fun p => ind (¬ Inj (p.2 ++ E)))
      ≤ ind (¬ Inj E) + bad s₀ (c θ :: rest θ) E := fun θ => ex_chain_inj E _ s₀ []
  have hlen : ∀ θ, Ex (chain s₀ (c θ :: rest θ) [])
      (fun p => ind (stateCount ≤ N + p.2.length)
        + Q * (p.2.length / ((stateCount : ℚ) - N)))
      = Q * ((m + 1) / ((stateCount : ℚ) - N)) := by
    intro θ
    have := ex_chain_length (fun n => ind (stateCount ≤ N + n)
      + Q * (n / ((stateCount : ℚ) - N))) (c θ :: rest θ) s₀ []
    simp only [List.length_nil, List.length_cons, hm θ, zero_add] at this
    rw [this, ind_of_not (by omega), zero_add]
    push_cast
    ring_nf
  have hhit : Ex T (fun θ => Ex (chain s₀ (c θ :: rest θ) [])
      (fun p => hitPr p.2 (K (splitEquiv p.1).2) E))
      ≤ Q * (ε + (m + 1) / (P : ℚ) ^ 8 + m / stateCount) := by
    simp only [ex_chain_rate]
    rw [ex_comm]
    refine ex_le_const _ fun v => ?_
    have hc : ∀ θ, Ex (chainD s₀ (c θ :: rest θ) [] (splitEquiv v).2)
        (fun p => hitPr p.2 (K (splitEquiv p.1).2) E)
        = Ex (chainD s₀ (c θ :: rest θ) [] (splitEquiv v).2)
          (fun p => hitPr p.2 (K (splitEquiv v).2) E) := fun θ =>
      ex_chainD_congr (splitEquiv v).2 (c θ) (rest θ) (fun d p => hitPr p.2 (K d) E) s₀ []
    simp only [hc]
    have hT := ex_hitPr_le (T >>= fun θ => chainD s₀ (c θ :: rest θ) [] (splitEquiv v).2)
      Prod.snd (δ := ε + (m + 1) / (P : ℚ) ^ 8 + m / stateCount) ?_ (K (splitEquiv v).2) Q E
      (hK _)
    · rwa [ex_bind] at hT
    intro q
    rw [ex_bind]
    have hP8 : (0 : ℚ) ≤ 1 / (P : ℚ) ^ 8 := by positivity
    have hS : (0 : ℚ) ≤ 1 / stateCount := by positivity
    cases q with
    | coin n =>
      have := ex_hits_coin (T >>= fun θ => chainD s₀ (c θ :: rest θ) [] (splitEquiv v).2)
        Prod.snd n
      rw [ex_bind] at this
      rw [this]
      positivity
    | permutation pq =>
      cases pq with
      | forward z =>
        have hfst : ∀ θ, Ex (chainD s₀ (c θ :: rest θ) [] (splitEquiv v).2)
            (fun p => ind (Hits p.2 (.permutation (.forward z))))
            ≤ ind (z = stepInput s₀ (c θ)) + m / (P : ℚ) ^ 8 := by
          intro θ
          have := ex_chainD_fst z (splitEquiv v).2 (c θ) (rest θ) s₀ []
          rw [hm θ] at this
          simp only [List.map_nil, List.not_mem_nil, ind_of_not not_false, zero_add] at this
          exact this
        refine (ex_mono T hfst).trans ?_
        rw [ex_add_const]
        have : (m : ℚ) / (P : ℚ) ^ 8 ≤ (m + 1) / (P : ℚ) ^ 8 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have : (0 : ℚ) ≤ m / stateCount := by positivity
        linarith [hsalt z]
      | inverse z =>
        have hsnd : ∀ θ, Ex (chainD s₀ (c θ :: rest θ) [] (splitEquiv v).2)
            (fun p => ind (Hits p.2 (.permutation (.inverse z))))
            ≤ m / stateCount + 1 / (P : ℚ) ^ 8 := by
          intro θ
          have := ex_chainD_snd z (splitEquiv v).2 (c θ) (rest θ) s₀ []
          rw [hm θ] at this
          simp only [List.map_nil, List.not_mem_nil, ind_of_not not_false, zero_add] at this
          exact this
        refine (ex_le_const T hsnd).trans ?_
        have : 1 / (P : ℚ) ^ 8 ≤ (m + 1) / (P : ℚ) ^ 8 :=
          div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg m : (0 : ℚ) ≤ m)])
            (by positivity)
        linarith
  -- together
  have hbad := ex_bad_first T s₀ c rest hm hsalt E
  have hstarc : star = Ex T (fun _ => star) := (ex_const T star).symm
  rw [show (fun θ => Ex (((absorb s₀ (c θ :: rest θ) >>= fun y => K (splitEquiv y).2).interp
      lazyPermutation).run E) (fun p => f p.1)) = fun θ =>
      Ex (((absorb s₀ (c θ :: rest θ)).interp lazyPermutation).run E) (fun p => G p.1 p.2)
      from funext hreal]
  show |_ - star| ≤ _
  rw [hstarc]
  refine (abs_ex_sub_le T hθ).trans ?_
  have hsplit : ∀ θ, Ex (chain s₀ (c θ :: rest θ) []) b
      = Ex (chain s₀ (c θ :: rest θ) []) (fun p => ind (¬ Inj (p.2 ++ E)))
        + Ex (chain s₀ (c θ :: rest θ) []) (fun p => hitPr p.2 (K (splitEquiv p.1).2) E)
        + Q * ((m + 1) / ((stateCount : ℚ) - N)) := by
    intro θ
    rw [← hlen θ, ← ex_add, ← ex_add]
    congr 1
    funext p
    simp only [hb]
    ring
  simp only [hsplit]
  rw [ex_add, ex_add_const, ex_add]
  have hinj' := ex_mono T hinj
  rw [ex_add, ex_const] at hinj'
  linarith

end LeanVM.Hiding
