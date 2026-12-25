module

public import LeanVM.Hiding.Sponge

@[expose] public section

/-!
# Programming the Fiat–Shamir sponge

A prover is a program (`Talk`) of four kinds of steps: its own call of the model (a coin, or the
permutation, as its Merkle hashing makes), a message for the sponge after which it reads the rate,
proof of work after which it reads the nonce found, and a note that the proof carries outside the
transcript (a Merkle opening).

`ex_sponge` compares the run on the permutation with an ideal run. The ideal run draws every
state the sponge reaches uniformly and keeps those edges apart, in `H`. The prover's calls run on
a table without `H`, and the distinguisher `D` runs after with `H` answering first (`withEdges`).
`spongeErr_le` bounds the difference by the chance that the ideal run goes wrong (`Bad`).

Nothing the prover sees in the ideal run depends on the capacities of the sponge's states, so the
run may draw only their rates, and the capacities once it is over (`ex_ideal_factor`). Drawn
last, they meet the table only by chance (`ex_bad_caps`), but for the leading block, whose inputs
come from the starting capacity, which the prover may know. `fiat_shamir_sponge` puts these
together, and `fiat_shamir_zk` turns a simulator of the interactive protocol into one of the
non-interactive proof.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs

variable {α β : Type}

/-- A step of a prover: a call of the model, a message for the sponge, proof of work with `bits`
zero bits, or a note the proof carries outside the transcript. -/
inductive Cmd where
  | call (q : Query)
  | send (c : Half)
  | grind (bits : ℕ)
  | note (x : List (List F))

/-- What the prover learns: the call's answer, the rate after its message, the nonce found. -/
@[reducible] def Cmd.Answer : Cmd → Type
  | .call q => q.Answer
  | .send _ => Half
  | .grind _ => ℕ
  | .note _ => Unit

/-- A prover's side of the protocol. -/
abbrev Talk := Free Cmd Cmd.Answer

/-- The prover's own calls of the permutation. -/
def callCost : Cmd → ℕ
  | .call q => permutationCallCost q
  | _ => 0

/-- The sponge's calls: one a message, at most `P` for proof of work. -/
def spongeCost : Cmd → ℕ
  | .send _ => 1
  | .grind _ => P
  | _ => 0

/-- An event of the proof: a message with the rate after it, a nonce, or a note. -/
inductive Event where
  | sent (c r : Half)
  | ground (n : ℕ)
  | noted (x : List (List F))

/-- The prover and the verifier's sponge on the permutation, from the capacity `a`. The rate is
read before the next call and overwritten by it, so the capacity is all that carries over. When
proof of work fails for every nonce, the prover stops. -/
def realRun : Talk α → Half → List Event → Comp (List Event)
  | .pure _, _, h => pure h
  | .query (.call q) k, a, h => .query q fun x => realRun (k x) a h
  | .query (.send c) k, a, h => .query (.permutation (.forward (mkState a c))) fun y =>
      realRun (k (rateS y)) (capS y) (h ++ [.sent c (rateS y)])
  | .query (.grind bits) k, a, h => searchR a bits 0 P >>= fun r =>
      r.elim (pure h) fun p => realRun (k p.1) p.2 (h ++ [.ground p.1])
  | .query (.note x) k, a, h => realRun (k ()) a (h ++ [.noted x])

/-- The ideal run: each state of the sponge uniform and kept in `H`, apart from the table. -/
noncomputable def idealRun : Talk α → Half → List Event → Edges → Comp (List Event × Edges)
  | .pure _, _, h, H => pure (h, H)
  | .query (.call q) k, a, h, H => .query q fun x => idealRun (k x) a h H
  | .query (.send c) k, a, h, H => liftC anyState >>= fun y =>
      idealRun (k (rateS y)) (capS y) (h ++ [.sent c (rateS y)]) ((mkState a c, y) :: H)
  | .query (.grind bits) k, a, h, H => liftC (searchC a bits 0 P H) >>= fun r =>
      r.1.elim (pure (h, r.2)) fun p => idealRun (k p.1) p.2 (h ++ [.ground p.1]) r.2
  | .query (.note x) k, a, h, H => idealRun (k ()) a (h ++ [.noted x]) H

/-- The ideal run on rates alone: the proof and the sponge's steps. -/
noncomputable def skelRun : Talk α → List Event → Comp (List Event × List Step)
  | .pure _, h => pure (h, [])
  | .query (.call q) k, h => .query q fun x => skelRun (k x) h
  | .query (.send c) k, h => liftC anyState >>= fun v =>
      skelRun (k (rateS v)) (h ++ [.sent c (rateS v)]) >>= fun r => pure (r.1, (c, rateS v, true) :: r.2)
  | .query (.grind bits) k, h => liftC (searchS bits 0 P) >>= fun r =>
      r.1.elim (pure (h, r.2)) fun n =>
        skelRun (k n) (h ++ [.ground n]) >>= fun r' => pure (r'.1, r.2 ++ r'.2)
  | .query (.note x) k, h => skelRun (k ()) (h ++ [.noted x])

/-! ## The comparison -/

section
variable (QD N : ℕ)

/-- What the run and the ideal run may differ by: for each call of the prover, the chance that it
reads an edge of `H`, and `|H| / (P^16 - N)`; for each sponge call, `callErr`; for the
distinguisher, `|H| / (P^16 - N)` a call. -/
noncomputable def spongeErr : Talk α → Half → List Event → Edges → Edges → ℚ
  | .pure _, _, _, _, H => QD * (H.length / ((stateCount : ℚ) - N))
  | .query (.call q) k, a, h, E, H =>
      hitPrB H (fun x E' => spongeErr (k x) a h E' H) (Free.query q Free.pure) E
        + permutationCallCost q * (H.length / ((stateCount : ℚ) - N))
  | .query (.send c) k, a, h, E, H =>
      callErr (mkState a c) E H (Ex anyState fun y =>
        spongeErr (k (rateS y)) (capS y) (h ++ [.sent c (rateS y)]) E ((mkState a c, y) :: H))
  | .query (.grind bits) k, a, h, E, H =>
      searchErr a bits E (fun r H' => r.elim (QD * (H'.length / ((stateCount : ℚ) - N)))
        fun p => spongeErr (k p.1) p.2 (h ++ [.ground p.1]) E H') 0 P H
  | .query (.note x) k, a, h, E, H => spongeErr (k ()) a (h ++ [.noted x]) E H

theorem spongeErr_nonneg (hN : N < stateCount) (t : Talk α) :
    ∀ (a : Half) (h : List Event) (E H : Edges), 0 ≤ spongeErr QD N t a h E H := by
  have hpos : (0 : ℚ) < (stateCount : ℚ) - N := by
    have : (N : ℚ) < stateCount := by exact_mod_cast hN
    linarith
  have hend : ∀ H : Edges, 0 ≤ (QD : ℚ) * (H.length / ((stateCount : ℚ) - N)) := fun H =>
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hpos.le)
  induction t with
  | pure _ => intro a h E H; exact hend H
  | query cmd k ih =>
    intro a h E H
    cases cmd with
    | call q =>
      exact add_nonneg (hitPrB_nonneg _ (fun x E' => ih x _ _ _ _) _ _)
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hpos.le))
    | send c => exact callErr_nonneg _ _ _ (ex_nonneg _ fun y => ih _ _ _ _ _)
    | grind bits =>
      refine searchErr_nonneg _ _ _ (fun r H' => ?_) _ _ _
      cases r with
      | none => exact hend H'
      | some p => exact ih _ _ _ _ _
    | note x => exact ih () _ _ _ _

end

theorem ex_run_ask (q : Query) (E : Edges) (g : q.Answer → Edges → ℚ) :
    Ex (((Free.query q Free.pure : Comp q.Answer).interp lazyPermutation).run E)
      (fun p => g p.1 p.2) = Ex (lazyPermutation q E) (fun p => g p.1 p.2) := by
  rw [ex_run_query]
  exact congrArg _ (funext fun p => ex_run_pure p.1 p.2 _)

/-- `ex_hidden_rel` for one call. -/
theorem ex_hidden_ask (H : Edges) (q : Query) {g₁ g₂ : q.Answer → Edges → ℚ}
    (hg₁ : ∀ a E, 0 ≤ g₁ a E ∧ g₁ a E ≤ 1) (hg₂ : ∀ a E, 0 ≤ g₂ a E ∧ g₂ a E ≤ 1)
    {β : q.Answer → Edges → ℚ} (hβ : ∀ a E, 0 ≤ β a E) {E₁ E₂ : Edges} (hi₁ : Inj E₁)
    (hi₂ : Inj E₂) (hs : Splits E₁ E₂ H) (hN : E₂.length + permutationCallCost q + H.length < stateCount)
    (hend : ∀ a E₁' E₂', Inj E₁' → Inj E₂' → Splits E₁' E₂' H →
      E₂'.length ≤ E₂.length + permutationCallCost q → |g₁ a E₁' - g₂ a E₂'| ≤ β a E₂') :
    |Ex (lazyPermutation q E₁) (fun p => g₁ p.1 p.2) - Ex (lazyPermutation q E₂) (fun p => g₂ p.1 p.2)|
      ≤ hitPrB H β (Free.query q Free.pure) E₂
        + permutationCallCost q * (H.length / ((stateCount : ℚ) - (E₂.length + permutationCallCost q : ℕ))) := by
  have := ex_hidden_rel H hg₁ hg₂ hβ (N := E₂.length + permutationCallCost q) hN hend
    (Free.query q Free.pure) (permutationCallCost q) E₁ E₂ ⟨le_rfl, fun _ => trivial⟩ hi₁ hi₂ hs le_rfl
  rwa [ex_run_ask, ex_run_ask] at this

/-- **The sponge may be programmed, with a prover that hashes and grinds.** The run of the
prover and the sponge on the permutation, then of the distinguisher `D`, returns as the ideal run
followed by `D` answered from the kept edges first, but for `spongeErr`. -/
theorem ex_sponge (D : List Event → Comp β) {f : β → ℚ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1)
    {QD N : ℕ} (hD : ∀ τ, Free.QueryCostAtMost permutationCallCost (D τ) QD) (t : Talk α) :
    ∀ (a : Half) (h : List Event) (E₁ E₂ H : Edges) (Qp Ls : ℕ),
    Free.QueryCostAtMost callCost t Qp → Free.QueryCostAtMost spongeCost t Ls →
    Inj E₁ → Inj E₂ → Splits E₁ E₂ H → E₂.length + Qp + QD ≤ N →
    N + H.length + Ls < stateCount →
    |Ex (((realRun t a h >>= D).interp lazyPermutation).run E₁) (fun p => f p.1)
      - Ex (((idealRun t a h H >>= fun p => withEdges p.2 (D p.1)).interp
          lazyPermutation).run E₂) (fun p => f p.1)|
      ≤ spongeErr QD N t a h E₂ H := by
  induction t with
  | pure _ =>
    intro a h E₁ E₂ H Qp Ls _ _ hi₁ hi₂ hs hQ hH
    rw [realRun.eq_1, idealRun.eq_1, spongeErr.eq_1, pure_bind, pure_bind]
    refine (ex_withEdges H hf (N := E₂.length + QD) (by omega) (D h) QD E₁ E₂ (hD h) hi₁ hi₂ hs
      le_rfl).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_sub (Nat.cast_nonneg _) (by omega) (by omega))
      (Nat.cast_nonneg _)
  | query cmd k ih =>
    intro a h E₁ E₂ H Qp Ls hp hl hi₁ hi₂ hs hQ hH
    have hNs : N < stateCount := by omega
    obtain ⟨hpc, hpk⟩ := hp
    obtain ⟨hlc, hlk⟩ := hl
    cases cmd with
    | call q =>
      rw [realRun.eq_2, idealRun.eq_2, spongeErr.eq_2, query_bind, query_bind]
      have hc : permutationCallCost q ≤ Qp := hpc
      have hc : permutationCallCost q ≤ Qp := hpc
      rw [ex_run_query, ex_run_query]
      have hβ : ∀ x E, 0 ≤ spongeErr QD N (k x) a h E H := fun x E =>
        spongeErr_nonneg QD N hNs _ _ _ _ _
      have key := ex_hidden_ask H q (β := fun x E => spongeErr QD N (k x) a h E H)
        (g₁ := fun x E => Ex (((realRun (k x) a h >>= D).interp lazyPermutation).run E)
          fun p => f p.1)
        (g₂ := fun x E => Ex (((idealRun (k x) a h H >>= fun p => withEdges p.2 (D p.1)).interp
          lazyPermutation).run E) fun p => f p.1)
        (fun x E => ex_unit _ fun p => hf p.1) (fun x E => ex_unit _ fun p => hf p.1) hβ
        hi₁ hi₂ hs (by omega) fun x E₁' E₂' hi₁' hi₂' hs' hlen' => by
          have step := ih x a h E₁' E₂' H (Qp - permutationCallCost q) Ls
            (by simpa [callCost] using hpk x) (by simpa [spongeCost] using hlk x) hi₁' hi₂' hs'
            (by omega) hH
          exact step
      refine key.trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_left (div_le_div_sub (Nat.cast_nonneg _) (by omega) hNs)
        (Nat.cast_nonneg _)
    | send c =>
      rw [realRun.eq_3, idealRun.eq_3, spongeErr.eq_3, query_bind, bind_assoc, ex_run_query,
        ex_run_liftC_bind]
      have key := ex_call (mkState a c) hi₁ hs
        (G₁ := fun y E => Ex (((realRun (k (rateS y)) (capS y) (h ++ [.sent c (rateS y)]) >>= D).interp
          lazyPermutation).run E) fun p => f p.1)
        (G₂ := fun y => Ex (((idealRun (k (rateS y)) (capS y) (h ++ [.sent c (rateS y)])
          ((mkState a c, y) :: H) >>= fun p => withEdges p.2 (D p.1)).interp lazyPermutation).run E₂)
            fun p => f p.1)
        (b := fun y => spongeErr QD N (k (rateS y)) (capS y) (h ++ [.sent c (rateS y)]) E₂
          ((mkState a c, y) :: H))
        (fun y E => ex_unit _ fun p => hf p.1) (fun y => ex_unit _ fun p => hf p.1)
        (fun y => spongeErr_nonneg QD N hNs _ _ _ _ _)
        (fun hx y hy => by
          have hc : 1 ≤ Ls := hlc
          have step := ih (rateS y) (capS y) (h ++ [.sent c (rateS y)]) ((mkState a c, y) :: E₁) E₂
            ((mkState a c, y) :: H) Qp (Ls - 1) (by simpa [callCost] using hpk (rateS y))
            (hlk (rateS y)) (inj_cons hi₁ hx hy) hi₂ (splits_cons_right hs _) hQ
            (by rw [List.length_cons]; omega)
          exact step)
      exact key
    | grind bits =>
      rw [realRun.eq_4, idealRun.eq_4, spongeErr.eq_4, bind_assoc, bind_assoc, run_bind_eq,
        ex_bind, ex_run_liftC_bind]
      have hc : P ≤ Ls := hlc
      -- With `P` as a numeral, unification would unfold the search `P` times.
      obtain ⟨fuel, hfuel⟩ : ∃ fuel, fuel = P := ⟨P, rfl⟩
      rw [← hfuel]
      have key := ex_search a bits E₂ (H.length + fuel)
        (g₁ := fun r E => Ex (((r.elim (pure h) (fun p => realRun (k p.1) p.2 (h ++ [.ground p.1]))
          >>= D).interp lazyPermutation).run E) fun p => f p.1)
        (g₂ := fun r => Ex (((r.1.elim (pure (h, r.2))
            (fun p => idealRun (k p.1) p.2 (h ++ [.ground p.1]) r.2) >>=
          fun p => withEdges p.2 (D p.1)).interp lazyPermutation).run E₂) fun p => f p.1)
        (cont := fun r H' => r.elim (QD * (H'.length / ((stateCount : ℚ) - N)))
          fun p => spongeErr QD N (k p.1) p.2 (h ++ [.ground p.1]) E₂ H')
        (fun r E => ex_unit _ fun p => hf p.1) (fun r => ex_unit _ fun p => hf p.1)
        (fun r H' => by
          cases r with
          | none => exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _)
              (by have : (N : ℚ) < stateCount := by exact_mod_cast hNs
                  linarith))
          | some p => exact spongeErr_nonneg QD N hNs _ _ _ _ _)
        (fun r E₁' H' hi₁' hs' hL => by
          rw [hfuel] at hL
          cases r with
          | none =>
            simp only [Option.elim, pure_bind]
            refine (ex_withEdges H' hf (N := E₂.length + QD) (by omega) (D h) QD E₁' E₂ (hD h)
              hi₁' hi₂ hs' le_rfl).trans ?_
            exact mul_le_mul_of_nonneg_left (div_le_div_sub (Nat.cast_nonneg _) (by omega) hNs)
              (Nat.cast_nonneg _)
          | some p =>
            simp only [Option.elim]
            have step := ih p.1 p.2 (h ++ [.ground p.1]) E₁' E₂ H' Qp (Ls - P)
              (by simpa [callCost] using hpk p.1) (hlk p.1) hi₁' hi₂ hs' hQ (by omega)
            exact step)
        fuel 0 E₁ H hi₁ hs le_rfl
      exact key
    | note x =>
      rw [realRun.eq_5, idealRun.eq_5, spongeErr.eq_5]
      have step := ih () a (h ++ [.noted x]) E₁ E₂ H Qp Ls (by simpa [callCost] using hpk ())
        (by simpa [spongeCost] using hlk ()) hi₁ hi₂ hs hQ hH
      exact step

/-! ## What the error comes to: the ideal run going wrong -/

/-- An ideal run that went wrong stays wrong. -/
theorem ex_ideal_bad (t : Talk α) : ∀ (a : Half) (h : List Event) (H E : Edges), Bad H E →
    1 ≤ Ex (((idealRun t a h H).interp lazyPermutation).run E) (fun p => ind (Bad p.1.2 p.2)) := by
  induction t with
  | pure _ =>
    intro a h H E hb
    rw [idealRun.eq_1, ex_run_pure', ind_of hb]
  | query cmd k ih =>
    intro a h H E hb
    cases cmd with
    | call q =>
      rw [idealRun.eq_2, ex_run_query]
      exact one_le_ex _ fun p hp =>
        ih p.1 a h H p.2 (bad_mono hb (stepTo_facts (show StepTo q E p.1 p.2 from hp)).2.1)
    | send c =>
      rw [idealRun.eq_3, ex_run_liftC_bind]
      exact one_le_ex _ fun y _ => ih _ _ _ _ _ (bad_cons hb _)
    | grind bits =>
      rw [idealRun.eq_4, ex_run_liftC_bind]
      refine one_le_ex _ fun r hr => ?_
      have hb' := searchC_bad a bits P 0 H hb r hr
      cases hr1 : r.1 with
      | none =>
        simp only [Option.elim]
        rw [ex_run_pure', ind_of hb']
      | some p =>
        simp only [Option.elim]
        exact ih _ _ _ _ _ hb'
    | note x =>
      rw [idealRun.eq_5]
      exact ih () _ _ _ _ hb

open Classical in
theorem hitPrB_ask (H : Edges) (β : α → Edges → ℚ) (q : Query) (k : q.Answer → α) (E : Edges) :
    hitPrB H (fun x E' => β (k x) E') (Free.query q Free.pure) E
      = if Hits H q then 1 else Ex (lazyPermutation q E) (fun p => β (k p.1) p.2) := by
  simp only [hitPrB]

/-- **The error comes to the chance that the ideal run goes wrong**, and terms that are small
while the table and `H` stay far below `P^16` states: `NE` bounds the table and `L` bounds `H`. -/
theorem spongeErr_le {QD N NE L : ℕ} (hN : N < stateCount) (t : Talk α) :
    ∀ (a : Half) (h : List Event) (E H : Edges) (Qp Ls : ℕ),
    Free.QueryCostAtMost callCost t Qp → Free.QueryCostAtMost spongeCost t Ls →
    E.length + Qp ≤ NE → H.length + Ls ≤ L →
    spongeErr QD N t a h E H
      ≤ Ex (((idealRun t a h H).interp lazyPermutation).run E) (fun p => ind (Bad p.1.2 p.2))
        + (Ls * ((NE + L) / stateCount) + (Qp + QD) * (L / ((stateCount : ℚ) - N))) := by
  have hpos : (0 : ℚ) < (stateCount : ℚ) - N := by
    have : (N : ℚ) < stateCount := by exact_mod_cast hN
    linarith
  set δ : ℚ := (NE + L) / stateCount with hδ
  set ε : ℚ := L / ((stateCount : ℚ) - N) with hε
  have hδ0 : 0 ≤ δ := by positivity
  have hε0 : 0 ≤ ε := div_nonneg (Nat.cast_nonneg _) hpos.le
  have hHε : ∀ H : Edges, H.length ≤ L → (H.length : ℚ) / ((stateCount : ℚ) - N) ≤ ε :=
    fun H hH => div_le_div_of_nonneg_right (by exact_mod_cast hH) hpos.le
  induction t with
  | pure _ =>
    intro a h E H Qp Ls _ _ hE hL
    rw [spongeErr.eq_1, idealRun.eq_1, ex_run_pure']
    have := mul_le_mul_of_nonneg_left (hHε H (by omega)) (Nat.cast_nonneg QD)
    have := ind_nonneg (Bad H E)
    have : (0 : ℚ) ≤ Ls * δ + Qp * ε := by positivity
    push_cast
    linarith
  | query cmd k ih =>
    intro a h E H Qp Ls hp hl hE hL
    obtain ⟨hpc, hpk⟩ := hp
    obtain ⟨hlc, hlk⟩ := hl
    cases cmd with
    | call q =>
      have hc : permutationCallCost q ≤ Qp := hpc
      rw [spongeErr.eq_2, idealRun.eq_2, ex_run_query]
      rw [hitPrB_ask H (fun t E' => spongeErr QD N t a h E' H) q k E]
      have hcε := mul_le_mul_of_nonneg_left (hHε H (by omega))
        (Nat.cast_nonneg (permutationCallCost q))
      split
      next hq =>
        have := one_le_ex (lazyPermutation q E) (f := fun p =>
          Ex (((idealRun (k p.1) a h H).interp lazyPermutation).run p.2) (fun p => ind (Bad p.1.2 p.2)))
          fun p hp => ex_ideal_bad _ _ _ _ _ (bad_of_hits hq (show StepTo q E p.1 p.2 from hp))
        have : (permutationCallCost q : ℚ) ≤ Qp := by exact_mod_cast hc
        have : (0 : ℚ) ≤ Ls * δ := by positivity
        have : (permutationCallCost q : ℚ) * ε ≤ (Qp + QD) * ε := by
          apply mul_le_mul_of_nonneg_right _ hε0; linarith
        linarith
      · have key := ex_mono_may (lazyPermutation q E)
          (f := fun p => spongeErr QD N (k p.1) a h p.2 H)
          (g := fun p => Ex (((idealRun (k p.1) a h H).interp lazyPermutation).run p.2)
            (fun p => ind (Bad p.1.2 p.2))
            + (Ls * δ + (((Qp - permutationCallCost q : ℕ) : ℚ) + QD) * ε)) fun p hp => by
          have hlen := (stepTo_facts (show StepTo q E p.1 p.2 from hp)).2.2
          have step := ih p.1 a h p.2 H (Qp - permutationCallCost q) Ls
            (by simpa [callCost] using hpk p.1) (by simpa [spongeCost] using hlk p.1)
            (by omega) hL
          exact step
        rw [ex_add_const] at key
        rw [Nat.cast_sub hc] at key
        linarith
    | send c =>
      have hc : 1 ≤ Ls := hlc
      rw [spongeErr.eq_3, idealRun.eq_3, ex_run_liftC_bind]
      unfold callErr
      split
      next hx =>
        have := one_le_ex anyState (f := fun y => Ex (((idealRun (k (rateS y)) (capS y)
          (h ++ [.sent c (rateS y)]) ((mkState a c, y) :: H)).interp lazyPermutation).run E)
            (fun p => ind (Bad p.1.2 p.2))) fun y _ => ex_ideal_bad _ _ _ _ _ (bad_call hx)
        have : (0 : ℚ) ≤ Ls * δ + (Qp + QD) * ε := by positivity
        linarith
      · have h1 : ((E.length : ℚ) + H.length) / stateCount ≤ δ := by
          apply div_le_div_of_nonneg_right _ stateCount_pos'.le
          have : E.length + H.length ≤ NE + L := by omega
          exact_mod_cast this
        have key := ex_mono anyState
          (f := fun y => spongeErr QD N (k (rateS y)) (capS y) (h ++ [.sent c (rateS y)]) E
            ((mkState a c, y) :: H))
          (g := fun y => Ex (((idealRun (k (rateS y)) (capS y) (h ++ [.sent c (rateS y)])
            ((mkState a c, y) :: H)).interp lazyPermutation).run E) (fun p => ind (Bad p.1.2 p.2))
            + (((Ls - 1 : ℕ) : ℚ) * δ + (Qp + QD) * ε)) fun y => by
          have step := ih (rateS y) (capS y) (h ++ [.sent c (rateS y)]) E ((mkState a c, y) :: H)
            Qp (Ls - 1) (by simpa [callCost] using hpk (rateS y)) (hlk (rateS y)) hE
            (by rw [List.length_cons]; omega)
          exact step
        rw [ex_add_const, Nat.cast_sub hc, Nat.cast_one] at key
        linarith
    | grind bits =>
      have hc : P ≤ Ls := hlc
      rw [spongeErr.eq_4, idealRun.eq_4, ex_run_liftC_bind]
      -- `P` as a numeral would make Lean unfold the search `P` times.
      obtain ⟨fuel, hfuel⟩ : ∃ fuel, fuel = P := ⟨P, rfl⟩
      rw [← hfuel]
      have hrest : 0 ≤ ((Ls - P : ℕ) : ℚ) * δ + (Qp + QD) * ε := by positivity
      have key := searchErr_le a bits E (H.length + fuel)
        (cont := fun r H' => r.elim (QD * (H'.length / ((stateCount : ℚ) - N)))
          fun p => spongeErr QD N (k p.1) p.2 (h ++ [.ground p.1]) E H')
        (contB := fun r H' => Ex (((r.elim (pure (h, H'))
            fun p => idealRun (k p.1) p.2 (h ++ [.ground p.1]) H').interp
          lazyPermutation).run E) (fun p => ind (Bad p.1.2 p.2))
          + (((Ls - P : ℕ) : ℚ) * δ + (Qp + QD) * ε))
        (fun r H' hb => by
          cases r with
          | none =>
            simp only [Option.elim]
            rw [ex_run_pure', ind_of hb]
            linarith
          | some p =>
            have := ex_ideal_bad (k p.1) p.2 (h ++ [.ground p.1]) H' E hb
            simp only [Option.elim]
            linarith)
        (fun r H' hH' => by
          rw [hfuel] at hH'
          cases r with
          | none =>
            simp only [Option.elim]
            rw [ex_run_pure']
            have := mul_le_mul_of_nonneg_left (hHε H' (by omega)) (Nat.cast_nonneg QD)
            have := ind_nonneg (Bad H' E)
            have : (0 : ℚ) ≤ ((Ls - P : ℕ) : ℚ) * δ + Qp * ε := by positivity
            linarith
          | some p =>
            have step := ih p.1 p.2 (h ++ [.ground p.1]) E H' Qp (Ls - P)
              (by simpa [callCost] using hpk p.1) (hlk p.1) hE (by omega)
            simp only [Option.elim]
            exact step)
        fuel 0 H le_rfl
      rw [ex_add_const] at key
      have hfδ : (fuel : ℚ) * ((E.length + (H.length + fuel : ℕ)) / stateCount) ≤ P * δ := by
        rw [hfuel]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_right _ stateCount_pos'.le
        have : E.length + (H.length + P) ≤ NE + L := by omega
        exact_mod_cast this
      rw [Nat.cast_sub hc] at key
      push_cast at key hfδ
      linarith
    | note x =>
      rw [spongeErr.eq_5, idealRun.eq_5]
      have step := ih () a (h ++ [.noted x]) E H Qp Ls (by simpa [callCost] using hpk ())
        (by simpa [spongeCost] using hlk ()) hE hL
      exact step

/-! ## Drawing the capacities last -/

/-- **The ideal run draws its capacities last.** Its mean is that of the run on rates alone, with
the capacities drawn after and the edges built from them. -/
theorem ex_ideal_factor (G : List Event → Edges → Edges → ℚ) (t : Talk α) :
    ∀ (a : Half) (h : List Event) (H E : Edges),
    Ex (((idealRun t a h H).interp lazyPermutation).run E) (fun p => G p.1.1 p.1.2 p.2)
      = Ex (((skelRun t h).interp lazyPermutation).run E) fun p =>
          Ex (statesC p.1.2.length) fun us => G p.1.1 ((stepEdges a p.1.2 us).2 ++ H) p.2 := by
  induction t with
  | pure _ =>
    intro a h H E
    rw [idealRun.eq_1, skelRun.eq_1, ex_run_pure', ex_run_pure']
    simp only [List.length_nil, statesC.eq_1, ex_pure', stepEdges, List.nil_append]
  | query cmd k ih =>
    intro a h H E
    cases cmd with
    | call q =>
      rw [idealRun.eq_2, skelRun.eq_2, ex_run_query, ex_run_query]
      exact congrArg (Ex _) (funext fun p => ih p.1 a h H p.2)
    | send c =>
      rw [idealRun.eq_3, skelRun.eq_3, ex_run_liftC_bind, ex_run_liftC_bind, ex_any_mk, ex_comm]
      refine congrArg (Ex anyState) (funext fun v => ?_)
      simp only [capS_mkState, rateS_mkState, ih]
      rw [run_bind_eq, ex_bind, ex_comm]
      refine congrArg (Ex _) (funext fun q => ?_)
      rw [ex_run_pure']
      simp only [List.length_cons, ex_statesC_succ, stepEdges, ↓reduceIte, List.append_assoc,
        List.singleton_append]
    | grind bits =>
      rw [idealRun.eq_4, skelRun.eq_4, ex_run_liftC_bind, ex_run_liftC_bind]
      refine (ex_searchC_factor a bits (fun r H' => Ex (((r.elim (pure (h, H'))
        fun p => idealRun (k p.1) p.2 (h ++ [.ground p.1]) H').interp lazyPermutation).run E)
          fun p => G p.1.1 p.1.2 p.2) P 0 H).trans ?_
      refine congrArg (Ex _) (funext fun r => ?_)
      cases hr : r.1 with
      | none =>
        simp only [Option.map, Option.elim, ex_run_pure']
      | some m =>
        simp only [Option.map, Option.elim, ih]
        rw [run_bind_eq, ex_bind, ex_comm]
        refine congrArg (Ex _) (funext fun q => ?_)
        rw [ex_run_pure']
        simp only [List.length_append, ex_statesC_append]
        refine ex_congr_may _ fun us hus => congrArg (Ex _) (funext fun us' => ?_)
        rw [stepEdges_append a _ _ _ _ (may_statesC_length _ _ hus), List.append_assoc]
    | note x =>
      rw [idealRun.eq_5, skelRun.eq_5]
      exact ih () a _ H E

/-- The run on rates keeps each block's inputs apart, makes at most `Ls` sponge steps, and adds
at most `Qp` edges. -/
theorem runs_skel (t : Talk α) : ∀ (h : List Event) (E : Edges) (q : List Event × List Step)
    (E' : Edges) (Qp Ls : ℕ), Free.QueryCostAtMost callCost t Qp →
    Free.QueryCostAtMost spongeCost t Ls → Runs (skelRun t h) E q E' →
      StepsOk q.2 ∧ q.2.length ≤ Ls ∧ E'.length ≤ E.length + Qp := by
  have hP : 1 ≤ P := by unfold P; norm_num
  induction t with
  | pure _ =>
    intro h E q E' Qp Ls _ _ hr
    rw [skelRun.eq_1] at hr
    obtain ⟨rfl, rfl⟩ := (runs_pure _ _ _ _).mp hr
    exact ⟨trivial, by simp, by simp⟩
  | query cmd k ih =>
    intro h E q E' Qp Ls hp hl hr
    obtain ⟨hpc, hpk⟩ := hp
    obtain ⟨hlc, hlk⟩ := hl
    cases cmd with
    | call q' =>
      have hc : permutationCallCost q' ≤ Qp := hpc
      rw [skelRun.eq_2] at hr
      obtain ⟨x, E₁, hs, hr⟩ := (runs_query _ _ _ _ _).mp hr
      have hlen := (stepTo_facts hs).2.2
      obtain ⟨hok, hst, hE⟩ := ih x h E₁ q E' (Qp - permutationCallCost q') Ls
        (by simpa [callCost] using hpk x) (by simpa [spongeCost] using hlk x) hr
      exact ⟨hok, hst, by omega⟩
    | send c =>
      have hc : 1 ≤ Ls := hlc
      rw [skelRun.eq_3] at hr
      obtain ⟨v, -, hr⟩ := runs_liftC_bind _ _ _ _ _ hr
      rw [runs_bind] at hr
      obtain ⟨r, E₂, hr, hq⟩ := hr
      obtain ⟨rfl, rfl⟩ := (runs_pure _ _ _ _).mp hq
      obtain ⟨hok, hlen, hE⟩ := ih _ _ _ _ _ Qp (Ls - 1) (by simpa [callCost] using hpk _)
        (hlk _) hr
      refine ⟨⟨fun h => absurd h (by decide), hok⟩, ?_, hE⟩
      simp only [List.length_cons]
      omega
    | grind bits =>
      have hc : P ≤ Ls := hlc
      rw [skelRun.eq_4] at hr
      obtain ⟨r, hr', hr⟩ := runs_liftC_bind _ _ _ _ _ hr
      obtain ⟨-, hlen, -, hok⟩ := may_searchS bits P 0 r hr' (by omega)
      cases hr1 : r.1 with
      | none =>
        rw [hr1] at hr
        obtain ⟨rfl, rfl⟩ := (runs_pure _ _ _ _).mp hr
        exact ⟨by simpa using hok [] trivial fun _ => rfl, by show r.2.length ≤ Ls; omega, by simp⟩
      | some m =>
        rw [hr1] at hr
        change Runs (skelRun (k m) (h ++ [.ground m]) >>= fun r' => pure (r'.1, r.2 ++ r'.2))
          E q E' at hr
        rw [runs_bind] at hr
        obtain ⟨r', E₂, hr, hq⟩ := hr
        obtain ⟨rfl, rfl⟩ := (runs_pure _ _ _ _).mp hq
        obtain ⟨hok', hlen', hE⟩ := ih m _ _ _ _ Qp (Ls - P) (by simpa [callCost] using hpk m)
          (hlk m) hr
        refine ⟨hok _ hok' (by simp [hr1]), ?_, hE⟩
        simp only [List.length_append]
        omega
    | note x =>
      rw [skelRun.eq_5] at hr
      exact ih () _ _ _ _ Qp Ls (by simpa [callCost] using hpk ())
        (by simpa [spongeCost] using hlk ()) hr

/-! ## The rates drawn first -/

/-- Proof of work on the given states: the nonce found, if any, and its steps. -/
def searchL (bits : ℕ) : ℕ → List PoseidonState → Option ℕ × List Step
  | _, [] => (none, [])
  | n, v :: vs =>
    if found bits v then (some n, [(nonceHalf n, rateS v, true)])
    else ((searchL bits (n + 1) vs).1, (nonceHalf n, rateS v, false) :: (searchL bits (n + 1) vs).2)

/-- The run on rates, each sponge step taking the next of the states `us`, proof of work `P` of
them. -/
def skelWith : Talk α → List Event → List PoseidonState → Comp (List Event × List Step)
  | .pure _, h, _ => pure (h, [])
  | .query (.call q) k, h, us => .query q fun x => skelWith (k x) h us
  | .query (.send _) _, h, [] => pure (h, [])
  | .query (.send c) k, h, v :: us =>
      skelWith (k (rateS v)) (h ++ [.sent c (rateS v)]) us >>= fun r =>
        pure (r.1, (c, rateS v, true) :: r.2)
  | .query (.grind bits) k, h, us =>
      let r := searchL bits 0 (us.take P)
      r.1.elim (pure (h, r.2)) fun n =>
        skelWith (k n) (h ++ [.ground n]) (us.drop P) >>= fun r' => pure (r'.1, r.2 ++ r'.2)
  | .query (.note x) k, h, us => skelWith (k ()) (h ++ [.noted x]) us

theorem ex_searchS_states (bits : ℕ) (F : Option ℕ × List Step → ℚ) :
    ∀ fuel n, Ex (searchS bits n fuel) F = Ex (statesC fuel) fun vs => F (searchL bits n vs)
  | 0, n => by rw [searchS.eq_1, statesC.eq_1, ex_pure', ex_pure', searchL.eq_1]
  | fuel + 1, n => by
    rw [searchS.eq_2, ex_bind, ex_statesC_succ]
    refine congrArg (Ex anyState) (funext fun v => ?_)
    by_cases hv : found bits v
    · simp only [hv, ↓reduceIte, ex_pure', searchL.eq_2, ex_const]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ex_bind, ex_pure', searchL.eq_2]
      exact ex_searchS_states bits _ fuel (n + 1)

/-- **The run on rates may draw its states first**, as many as its sponge steps may take. -/
theorem ex_skel_states (t : Talk α) : ∀ (h : List Event) (L : ℕ) (E : Edges)
    (g : (List Event × List Step) × Edges → ℚ), Free.QueryCostAtMost spongeCost t L →
    Ex (((skelRun t h).interp lazyPermutation).run E) g
      = Ex (statesC L) fun us => Ex (((skelWith t h us).interp lazyPermutation).run E) g := by
  induction t with
  | pure _ =>
    intro h L E g _
    rw [skelRun.eq_1, ex_run_pure']
    simp only [skelWith.eq_1, ex_run_pure', ex_const]
  | query cmd k ih =>
    intro h L E g hl
    obtain ⟨hlc, hlk⟩ := hl
    cases cmd with
    | call q =>
      rw [skelRun.eq_2, ex_run_query]
      simp only [skelWith.eq_2, ex_run_query]
      rw [ex_comm]
      exact congrArg (Ex _) (funext fun p => ih p.1 h L p.2 g (by simpa [spongeCost] using hlk p.1))
    | send c =>
      obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp only [spongeCost] at hlc; omega⟩
      rw [skelRun.eq_3, ex_run_liftC_bind, ex_statesC_succ]
      refine congrArg (Ex anyState) (funext fun v => ?_)
      simp only [skelWith.eq_4, run_bind_eq, ex_bind]
      exact ih _ _ L E _ (by simpa [spongeCost] using hlk (rateS v))
    | grind bits =>
      have hP : P ≤ L := hlc
      obtain ⟨L, rfl⟩ : ∃ L', L = P + L' := ⟨L - P, by omega⟩
      rw [skelRun.eq_4, ex_run_liftC_bind, ex_searchS_states, ex_statesC_append]
      refine ex_congr_may _ fun vs hvs => ?_
      have hlen := may_statesC_length _ _ hvs
      simp only [skelWith.eq_5]
      cases hr : (searchL bits 0 vs).1 with
      | none =>
        simp only [Option.elim, ex_run_pure', List.take_left' hlen, hr, ex_const]
      | some m =>
        simp only [Option.elim, List.take_left' hlen, List.drop_left' hlen, hr, run_bind_eq, ex_bind]
        exact ih m _ L E _ (by simpa [spongeCost] using hlk m)
    | note x =>
      rw [skelRun.eq_5]
      simp only [skelWith.eq_6]
      exact ih () _ L E g (by simpa [spongeCost] using hlk ())

/-! ## Fiat–Shamir with a prover that hashes and grinds -/

/-- **Fiat–Shamir with a prover that hashes and grinds.** From the capacity `a₀` and the table
`E₀`, the run of the prover and the sponge on the permutation, then of the distinguisher `D`,
returns as the ideal run. The two differ by at most the chance that the table after the prover's
run holds an input of the sponge's leading block, from `a₀`, whose capacity the prover may know;
and by terms that are small while `NE` bounds the table and `L` the sponge's calls, far below
`P^8`. -/
theorem fiat_shamir_sponge (t : Talk α) (D : List Event → Comp β) {f : β → ℚ}
    (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) {Qp Ls QD : ℕ}
    (hp : Free.QueryCostAtMost callCost t Qp) (hl : Free.QueryCostAtMost spongeCost t Ls)
    (hD : ∀ τ, Free.QueryCostAtMost permutationCallCost (D τ) QD)
    (a₀ : Half) (E₀ : Edges) (hE₀ : Inj E₀) {NE L N : ℕ}
    (hNE : E₀.length + Qp ≤ NE) (hL : Ls ≤ L) (hN : NE + QD ≤ N) (hNL : N + L < stateCount) :
    |Ex (((realRun t a₀ [] >>= D).interp lazyPermutation).run E₀) (fun p => f p.1)
      - Ex (((idealRun t a₀ [] [] >>= fun p => withEdges p.2 (D p.1)).interp
          lazyPermutation).run E₀) (fun p => f p.1)|
      ≤ Ex (((skelRun t []).interp lazyPermutation).run E₀)
          (fun p => ind (BlockHit a₀ p.1.2 [] p.2))
        + L * (2 * NE + L) / (P : ℚ) ^ 8
        + (Ls * ((NE + L) / stateCount) + (Qp + QD) * (L / ((stateCount : ℚ) - N))) := by
  have hs : Splits E₀ E₀ [] := fun p => by simp
  have hcoup := ex_sponge D hf (N := N) hD t a₀ [] E₀ E₀ [] Qp Ls hp hl hE₀ hE₀ hs (by omega)
    (by simp only [List.length_nil]; omega)
  have herr := spongeErr_le (QD := QD) (N := N) (NE := NE) (L := L) (by omega) t a₀ [] E₀ [] Qp
    Ls hp hl hNE (by simp only [List.length_nil]; omega)
  have hfac := ex_ideal_factor (fun _ H E => ind (Bad H E)) t a₀ [] [] E₀
  have hP8 : (0 : ℚ) < (P : ℚ) ^ 8 := by
    have : (0 : ℚ) < P := by unfold P; norm_num
    positivity
  have hbad : Ex (((idealRun t a₀ [] []).interp lazyPermutation).run E₀)
      (fun p => ind (Bad p.1.2 p.2))
      ≤ Ex (((skelRun t []).interp lazyPermutation).run E₀)
          (fun p => ind (BlockHit a₀ p.1.2 [] p.2))
        + L * (2 * NE + L) / (P : ℚ) ^ 8 := by
    rw [hfac, ← ex_add_const]
    refine ex_mono_may _ fun p hr => ?_
    obtain ⟨hok, hlen, hE⟩ := runs_skel t [] E₀ p.1 p.2 Qp Ls hp hl hr
    have := ex_bad_caps p.2 p.1.2 a₀ [] hok
    refine this.trans (add_le_add (ind_mono fun h => h.resolve_left ?_) ?_)
    · rintro ((⟨e, -, h⟩ | h))
      · simp at h
      · exact h List.nodup_nil
    · simp only [List.length_nil, Nat.cast_zero, add_zero]
      apply div_le_div_of_nonneg_right _ hP8.le
      have h1 : (p.1.2.length : ℚ) ≤ L := by exact_mod_cast (show p.1.2.length ≤ L by omega)
      have h2 : (p.2.length : ℚ) ≤ NE := by exact_mod_cast (show p.2.length ≤ NE by omega)
      have : (0 : ℚ) ≤ p.1.2.length := Nat.cast_nonneg _
      nlinarith
  linarith

theorem qc_liftC_bind {γ : Type} (c : Coins γ) (k : γ → Comp α) {Q : ℕ}
    (hk : ∀ x, Free.QueryCostAtMost permutationCallCost (k x) Q) :
    Free.QueryCostAtMost permutationCallCost (liftC c >>= k) Q := by
  induction c with
  | pure x => exact hk x
  | query n k' ih => exact ⟨Nat.zero_le _, fun i => ih i⟩

/-- **Fiat–Shamir keeps zero knowledge, for a prover that hashes and grinds.** The prover draws
its coins by `W`. Suppose `sim` approaches the run on rates alone within `δ` for every game after
it with at most `QD` calls: the interactive protocol with uniform challenges, the prover's calls on
the permutation. Then the non-interactive proof, followed by `D`, approaches `sim` followed by
uniform capacities, the sponge's edges built from them, and `D` answered from those edges first.
The error is that of `fiat_shamir_sponge`, averaged over the prover's coins, plus `δ`. -/
theorem fiat_shamir_zk {Ω : Type} (W : Coins Ω) (t : Ω → Talk α) (D : List Event → Comp β)
    {f : β → ℚ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) {Qp Ls QD : ℕ}
    (hp : ∀ ω, Free.QueryCostAtMost callCost (t ω) Qp)
    (hl : ∀ ω, Free.QueryCostAtMost spongeCost (t ω) Ls)
    (hD : ∀ τ, Free.QueryCostAtMost permutationCallCost (D τ) QD)
    (a₀ : Half) (E₀ : Edges) (hE₀ : Inj E₀) {NE L N : ℕ}
    (hNE : E₀.length + Qp ≤ NE) (hL : Ls ≤ L) (hN : NE + QD ≤ N) (hNL : N + L < stateCount)
    (sim : Comp (List Event × List Step)) {δ : ℚ}
    (hsim : ∀ K : List Event × List Step → Comp β,
      (∀ p, Free.QueryCostAtMost permutationCallCost (K p) QD) →
      |Ex W (fun ω => Ex (((skelRun (t ω) [] >>= K).interp lazyPermutation).run E₀)
          (fun p => f p.1))
        - Ex (((sim >>= K).interp lazyPermutation).run E₀) (fun p => f p.1)| ≤ δ) :
    |Ex W (fun ω => Ex (((realRun (t ω) a₀ [] >>= D).interp lazyPermutation).run E₀)
        (fun p => f p.1))
      - Ex (((sim >>= fun p => liftC (statesC p.2.length) >>= fun us =>
          withEdges (stepEdges a₀ p.2 us).2 (D p.1)).interp lazyPermutation).run E₀)
          (fun p => f p.1)|
      ≤ Ex W (fun ω => Ex (((skelRun (t ω) []).interp lazyPermutation).run E₀)
          (fun p => ind (BlockHit a₀ p.1.2 [] p.2)))
        + L * (2 * NE + L) / (P : ℚ) ^ 8
        + (Ls * ((NE + L) / stateCount) + (Qp + QD) * (L / ((stateCount : ℚ) - N))) + δ := by
  set K₀ : List Event × List Step → Comp β := fun p => liftC (statesC p.2.length) >>= fun us =>
    withEdges (stepEdges a₀ p.2 us).2 (D p.1)
  have h1 : ∀ ω, |Ex (((realRun (t ω) a₀ [] >>= D).interp lazyPermutation).run E₀) (fun p => f p.1)
      - Ex (((skelRun (t ω) [] >>= K₀).interp lazyPermutation).run E₀) (fun p => f p.1)|
      ≤ Ex (((skelRun (t ω) []).interp lazyPermutation).run E₀)
          (fun p => ind (BlockHit a₀ p.1.2 [] p.2))
        + L * (2 * NE + L) / (P : ℚ) ^ 8
        + (Ls * ((NE + L) / stateCount) + (Qp + QD) * (L / ((stateCount : ℚ) - N))) := by
    intro ω
    have h := fiat_shamir_sponge (t ω) D hf (hp ω) (hl ω) hD a₀ E₀ hE₀ hNE hL hN hNL
    rw [run_bind_eq (idealRun (t ω) a₀ [] []), ex_bind,
      ex_ideal_factor (fun τ H E => Ex (((withEdges H (D τ)).interp lazyPermutation).run E)
        fun q => f q.1)] at h
    simp only [List.append_nil] at h
    rw [run_bind_eq (skelRun (t ω) []), ex_bind]
    simpa only [K₀, ex_run_liftC_bind] using h
  have h2 := hsim K₀ fun p => qc_liftC_bind _ _ fun us => qc_withEdges _ _ _ (hD p.1)
  have h3 := abs_ex_sub_le W h1
  simp only [ex_add_const] at h3
  calc _ ≤ _ := abs_sub_le _ (Ex W fun ω =>
        Ex (((skelRun (t ω) [] >>= K₀).interp lazyPermutation).run E₀) (fun p => f p.1)) _
    _ ≤ _ := add_le_add h3 h2

end LeanVM.Hiding
