module

public import LeanVM.Hiding.PiopWire

@[expose] public section

/-!
# Challenges on uniform states

On independent uniform states a schedule's challenges are independent uniform rates, provided
each is read from a rate no challenge read before (`fresh`): a call between two draws gives the
second a new state. A segment's reads are then uniform lists, taken a segment after another
(`mean_bind`), and `n` extension challenges are `n` uniform extension elements (`mean_efs`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

variable {α β : Type}

/-! ## Fresh rates -/

/-- Whether each draw of the schedule reads a rate no draw read before, from a current rate
unread (`b`) or not: a step with a call gives a new one. Its answer is whether the last rate is
unread. -/
def fresh : Bool → List Slot → Option Bool
  | b, [] => some b
  | b, .draw :: pat => if b then fresh false pat else none
  | b, .act c :: pat => fresh (b || decide (0 < c)) pat

theorem fresh_append : ∀ (b : Bool) (p q : List Slot),
    fresh b (p ++ q) = (fresh b p).bind (fresh · q)
  | _, [], _ => rfl
  | b, .draw :: p, q => by
    cases b
    · rfl
    · exact fresh_append false p q
  | b, .act c :: p, q => fresh_append _ p q

theorem draws_append : ∀ p q : List Slot, draws (p ++ q) = draws p + draws q
  | [], q => by simp [draws]
  | .draw :: p, q => by simp [draws, draws_append p q]; omega
  | .act _ :: p, q => by simp [draws, draws_append p q]

theorem costS_cons (x : Slot) (p : List Slot) : costS (x :: p) = x.cost + costS p := by
  simp [costS]

/-! ## Uniform rates -/

theorem ex_rateS (g : Half → ℚ) : Ex anyState (fun u => g (rateS u)) = avg g := by
  rw [ex_anyState, sum_states]
  simp only [rateS, Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_half', avg, stateCount_eq]
  rw [show (P : ℚ) ^ 16 = (P : ℚ) ^ 8 * (P : ℚ) ^ 8 by ring, mul_div_mul_left]
  have : (0 : ℚ) < P := by unfold P; norm_num
  positivity

/-- A uniform element, then a uniform list. -/
theorem avgList_cons {γ : Type} [Fintype γ] [Nonempty γ] (n : ℕ) (g : List γ → ℚ) :
    avgList (n + 1) g = avg fun x : γ => avgList n fun l => g (x :: l) := by
  rw [Nat.add_comm, avgList_add]
  unfold avgList
  have e (r : Fin 1 → γ) : List.ofFn r = [Equiv.funUnique (Fin 1) γ r] := by
    simp [Equiv.funUnique]
  simp only [e, List.singleton_append]
  exact avg_equiv (Equiv.funUnique (Fin 1) γ) fun x => avg fun r : Fin n → γ => g (x :: List.ofFn r)

theorem ex_statesC_rates : ∀ (n : ℕ) (h : List Half → ℚ),
    Ex (statesC n) (fun vs => h (vs.map rateS)) = avgList n h
  | 0, h => by rw [statesC.eq_1, ex_pure', avgList_zero]; rfl
  | n + 1, h => by
    rw [ex_statesC_succ, avgList_cons, ← ex_rateS]
    simp only [List.map_cons]
    exact congrArg (Ex anyState) (funext fun u => ex_statesC_rates n fun l => h (rateS u :: l))

theorem ex_lastRate : ∀ (c : ℕ), 0 < c → ∀ (r : Half) (g : Half → ℚ),
    Ex (statesC c) (fun vs => g (lastRate r vs)) = avg g
  | 0, h, _, _ => absurd h (lt_irrefl 0)
  | 1, _, r, g => by
    rw [ex_statesC_succ, ← ex_rateS]
    refine congrArg (Ex anyState) (funext fun u => ?_)
    rw [statesC.eq_1, ex_pure']
    rfl
  | c + 2, _, r, g => by
    rw [ex_statesC_succ]
    refine (congrArg (Ex anyState) (funext fun u => ?_)).trans (ex_const _ _)
    rw [← ex_lastRate (c + 1) (Nat.succ_pos c) r g]
    refine ex_congr_may _ fun vs hvs => ?_
    have : vs ≠ [] := by
      intro e; rw [e] at hvs; simpa using may_statesC_length _ _ hvs
    obtain ⟨v, vs', rfl⟩ := List.exists_cons_of_ne_nil this
    simp [lastRate, List.getLast?_cons_cons]

private theorem ex_reads_both : ∀ pat : List Slot,
    (∀ (r : Half) (h : List Half → ℚ), fresh false pat ≠ none →
      Ex (statesC (costS pat)) (fun us => h (reads pat r us)) = avgList (draws pat) h) ∧
    (∀ h : List Half → ℚ, fresh true pat ≠ none →
      Ex anyState (fun u => Ex (statesC (costS pat)) fun us => h (reads pat (rateS u) us)) =
        avgList (draws pat) h)
  | [] => ⟨fun r h _ => by simp [costS, reads, draws, statesC.eq_1, ex_pure', avgList_zero],
      fun h _ => by simp [costS, reads, draws, statesC.eq_1, avgList_zero, ex_const]⟩
  | .draw :: p => by
    refine ⟨fun r h hf => absurd rfl hf, fun h hf => ?_⟩
    rw [costS_cons, Slot.cost, Nat.zero_add, draws, avgList_cons, ← ex_rateS]
    simp only [reads]
    exact congrArg (Ex anyState) (funext fun u => (ex_reads_both p).1 _ (fun l => h (rateS u :: l)) hf)
  | .act c :: p => by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have e (r : Half) (us : List PoseidonState) : reads (.act 0 :: p) r us = reads p r us := by
        simp [reads, lastRate]
      simp only [costS_cons, Slot.cost, Nat.zero_add, draws, e]
      exact ⟨fun r h hf => (ex_reads_both p).1 r h (by simpa [fresh] using hf),
        fun h hf => (ex_reads_both p).2 h (by simpa [fresh] using hf)⟩
    · have key (r : Half) (h : List Half → ℚ) (hf : fresh true p ≠ none) :
          Ex (statesC (costS (.act c :: p))) (fun us => h (reads (.act c :: p) r us)) =
            avgList (draws p) h := by
        rw [costS_cons, Slot.cost, ex_statesC_append, ← (ex_reads_both p).2 h hf,
          ex_rateS (fun x => Ex (statesC (costS p)) fun us => h (reads p x us)),
          ← ex_lastRate c hc r]
        refine ex_congr_may _ fun vs hvs => ?_
        have hl := may_statesC_length _ _ hvs
        refine congrArg (Ex _) (funext fun us => ?_)
        simp only [reads, List.take_left' hl, List.drop_left' hl]
      have hf' (b : Bool) : fresh b (.act c :: p) = fresh true p := by simp [fresh, hc]
      refine ⟨fun r h hf => key r h (by rwa [hf'] at hf), fun h hf => ?_⟩
      rw [hf'] at hf
      exact (congrArg (Ex anyState) (funext fun u => key _ h hf)).trans (ex_const _ _)

/-- **On fresh rates, a schedule's challenges are uniform.** -/
theorem ex_reads {pat : List Slot} (hf : fresh false pat ≠ none) (r : Half) (h : List Half → ℚ) :
    Ex (statesC (costS pat)) (fun us => h (reads pat r us)) = avgList (draws pat) h :=
  (ex_reads_both pat).1 r h hf

/-! ## A segment's reads on uniform rates -/

namespace Seg

/-- The mean of `h` over what the segment reads from uniform rates. -/
noncomputable def mean (s : Seg α) (h : α → ℚ) : ℚ := avgList (draws s.pat) fun R => h (s.val R)

theorem mean_ret (a : α) (h : α → ℚ) : (ret a).mean h = h a := by
  simp [mean, ret, draws, avgList_zero]

theorem mean_act (x : Move) (h : Unit → ℚ) : (act x).mean h = h () := by
  simp [mean, act, draws, avgList_zero]

theorem mean_send (n : ℕ) (m : List F) (h : Unit → ℚ) : (send n m).mean h = h () := by
  simp [mean, send, draws, avgList_zero]

theorem mean_draw (h : Half → ℚ) : draw.mean h = avg h := by
  unfold mean draw
  simp only [draws, Nat.zero_add, avgList_cons, avgList_zero, List.headD_cons]

theorem mean_const (s : Seg α) (c : ℚ) : s.mean (fun _ => c) = c := avgList_const _ c

theorem mean_add (t : Seg α) (f g : α → ℚ) :
    t.mean (fun a => f a + g a) = t.mean f + t.mean g := by
  unfold mean avgList
  exact Whir.avg_add _ _

theorem mean_sum {ι : Type} [Fintype ι] (t : Seg α) (f : ι → α → ℚ) :
    t.mean (fun a => ∑ i, f i a) = ∑ i, t.mean (f i) := by
  unfold mean avgList avg
  rw [Finset.sum_comm]
  simp only [Finset.sum_div]

theorem mean_mono (s : Seg α) {h h' : α → ℚ} (hh : ∀ a, h a ≤ h' a) : s.mean h ≤ s.mean h' :=
  avgList_mono _ fun _ _ => hh _

/-- **What a segment and its continuation read**, the second's schedule fixed. -/
theorem mean_bind (s : Seg α) (f : α → Seg β)
    (hp : ∀ a, (f a).pat = (f (s.val (List.replicate (draws s.pat) default))).pat) (h : β → ℚ) :
    (s.bind f).mean h = s.mean fun a => (f a).mean h := by
  unfold mean bind
  simp only [draws_append]
  rw [avgList_add]
  refine avgList_congr _ fun l hl => ?_
  rw [← hp (s.val l)]
  refine avgList_congr _ fun l' _ => ?_
  simp only [List.take_left' hl, List.drop_left' hl]

/-- What the continuation reads, when `h` sees only the first's. -/
theorem mean_bind_left (s : Seg α) (f : α → Seg β) {h : β → ℚ} {g : α → ℚ}
    (hg : ∀ a R, h ((f a).val R) = g a) : (s.bind f).mean h = s.mean g := by
  unfold mean bind
  simp only [draws_append]
  rw [avgList_add]
  refine avgList_congr _ fun l hl => ?_
  simp only [List.take_left' hl, List.drop_left' hl, hg, avgList_const]

theorem mean_rates : ∀ (k : ℕ) (g : List F → ℚ), (rates k).mean g = avgList (8 * k) g
  | 0, g => by simp [rates, mean_ret, avgList_zero]
  | 1, g => by
    rw [rates, mean_bind _ _ (fun _ => rfl)]
    simp only [mean_ret, mean_draw]
    rfl
  | k + 2, g => by
    rw [rates, mean_bind _ _ (fun _ => rfl), show 8 * (k + 2) = 8 * (k + 1) + 8 by ring,
      avgList_add, ← mean_rates (k + 1)]
    refine congrArg (mean _) (funext fun first => ?_)
    rw [mean_bind _ _ (fun _ => rfl), mean_act, mean_bind _ _ (fun _ => rfl)]
    simp only [mean_ret, mean_draw]
    rfl

/-- **`n` extension challenges are `n` uniform extension elements.** -/
theorem mean_efs (n : ℕ) (g : List EF → ℚ) : (efs n).mean g = avgList n g := by
  rw [efs, mean_bind _ _ (fun _ => rfl)]
  simp only [mean_ret]
  rw [mean_rates]
  obtain ⟨j, hj⟩ : ∃ j, 8 * ((5 * n + rate - 1) / rate) = 5 * n + j :=
    ⟨8 * ((5 * n + rate - 1) / rate) - 5 * n, by simp only [rate]; omega⟩
  rw [hj, avgList_take (5 * n) j fun l => g (embedEF l), avgList_embedEF]

theorem mean_ef (g : EF → ℚ) : ef.mean g = avg g := by
  rw [ef, mean_bind _ _ (fun _ => rfl)]
  simp only [mean_ret]
  rw [mean_efs, avgList_cons]
  simp only [avgList_zero, List.headD_cons]

end Seg

/-- One element of a uniform list is uniform. -/
theorem avgList_getD {γ : Type} [Fintype γ] [Nonempty γ] (d : γ) :
    ∀ (n j : ℕ), j < n → ∀ g : γ → ℚ, avgList n (fun l => g (l.getD j d)) = avg g
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _, g => by
    rw [avgList_cons]
    simp only [List.getD_cons_zero, avgList_const]
  | n + 1, j + 1, h, g => by
    rw [avgList_cons]
    simp only [List.getD_cons_succ, avgList_getD d n j (by omega) g, avg_const]

end LeanVM.Hiding
