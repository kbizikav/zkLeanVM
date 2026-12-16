module

public import ZkLeanVM.Chain.Composition
public import ZkLeanVM.Chain.Fixed

@[expose] public section

/-!
# The terminal and recursion errors on one probability space

First a game queries a random permutation in either direction. A terminal
experiment can depend on its entire outcome, including the log. A separate
term records the probability that terminal evidence cannot be linked to
this log. In particular a fixed VM permutation is not silently identified
with the random permutation of the game.
-/

namespace ZkLeanVM.Chain.Protocol

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

variable {α β : Type}

theorem pr_cover (coins : Coins α) {p q r : α → Prop}
    (h : ∀ a, p a → q a ∨ r a) : Pr coins p ≤ Pr coins q + Pr coins r := by
  classical
  rw [pr_eq_ex, pr_eq_ex, pr_eq_ex, ← ex_add]
  refine ex_mono _ fun a => ?_
  by_cases hp : p a
  · rcases h a hp with hq | hr <;> simp [*] <;> split <;> norm_num
  · rw [ite_eq_right hp]
    split_ifs <;> norm_num

variable (D : Protocol) (game : Comp α) {N : ℕ}

/-- A query is counted once for each of the two layer families and each
fixed reduction key, regardless of the number of sessions in the log. -/
noncomputable def logError (N : ℕ) : ℚ :=
  N * fsDelta D.lift.ε N + N * fsDelta D.step.ε N +
    D.keys.length * (N * fsDelta Reduction.error N)

private theorem pr_bad_keys (hN : N < stateCount) (hc : game.QueryCostAtMost permutationCallCost N)
    (keys : List Reduction.Key) :
    Pr ((game.interp lazyPermutation).run []) (fun a => ¬ ∀ k ∈ keys, k.Good a.2) ≤
      keys.length * (N * fsDelta Reduction.error N) := by
  induction keys with
  | nil => simp [pr_eq_ex, ex_const]
  | cons k keys ih =>
    have hk : Pr ((game.interp lazyPermutation).run []) (fun a => ¬ k.Good a.2) ≤
        N * fsDelta Reduction.error N :=
      pr_not_reliable (Reduction.family (progTable k.table) k.n) (Reduction.rename k.iv) game hN hc
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    refine le_trans (pr_cover _ ?_) (add_le_add hk ih)
    intro a h
    rw [List.forall_mem_cons] at h
    exact Classical.or_iff_not_imp_left.mpr fun h' h'' => h ⟨not_not.mp h', h''⟩

theorem pr_bad_log (hN : N < stateCount) (hc : game.QueryCostAtMost permutationCallCost N) :
    Pr ((game.interp lazyPermutation).run []) (fun a => ¬ D.Good a.2) ≤ D.logError N := by
  have hl := pr_not_reliable D.lift.family (Equiv.refl _) game hN hc
  have hs := pr_not_reliable D.step.family (Equiv.refl _) game hN hc
  simp only [relabel_refl, Layer.family_error] at hl hs
  unfold logError
  refine le_trans (pr_cover _ (q := fun a => ¬ (Reliable D.lift.family a.2 ∧
    Reliable D.step.family a.2)) ?_) (add_le_add ?_ (pr_bad_keys game hN hc D.keys))
  · intro a h
    by_cases hr : Reliable D.lift.family a.2 ∧ Reliable D.step.family a.2
    · exact .inr fun hk => h ⟨hr.1, hr.2, hk⟩
    · exact .inl hr
  · refine le_trans (pr_cover _ ?_) (add_le_add hl hs)
    intro a h
    by_cases hr : Reliable D.lift.family a.2
    · exact .inr fun h' => h ⟨hr, h'⟩
    · exact .inl hr

variable (finish : α × Edges → Coins β)

noncomputable def joint : Coins (Edges × β) :=
  (game.interp lazyPermutation).run [] >>= fun a => finish a >>= fun b => pure (a.2, b)

private theorem pr_log (p : Edges → Prop) :
    Pr (joint game finish) (fun o => p o.1) =
      Pr ((game.interp lazyPermutation).run []) (fun a => p a.2) := by
  simp only [joint, pr_eq_ex, ex_bind, ex_pure']
  congr 1
  funext a
  by_cases h : p a.2 <;> simp only [h, ↓reduceIte] <;> exact ex_const _ _

private theorem pr_finish (p : Edges → β → Prop) {ε : ℚ}
    (h : ∀ a, Pr (finish a) (p a.2) ≤ ε) :
    Pr (joint game finish) (fun o => p o.1 o.2) ≤ ε := by
  simp only [joint, pr_eq_ex, ex_bind, ex_pure']
  exact ex_le_const _ fun a => by simpa only [pr_eq_ex] using h a

def Replayed (C : Programs BClaim) (E : Edges) (st : List F) : Prop :=
  ∃ e, NodeEvidence C e st ∧ (D.observed C E e).Spec

/-- The same accounting applies to replay of the abstract specifications
and to the stronger requirement of checking the compiled call sites. -/
def Gap (E : Edges) (evidence linked : Prop) : Prop :=
  D.Good E ∧ evidence ∧ ¬ linked

def Missing (C : Programs BClaim) (E : Edges) (st : List F) : Prop :=
  D.Gap E (∃ e, NodeEvidence C e st) (D.Replayed C E st)

theorem pr_unlinked (hN : N < stateCount) (hc : game.QueryCostAtMost permutationCallCost N)
    (accepted : β → Prop) (evidence : Edges → β → Prop) {ε : ℚ}
    (ht : ∀ a, Pr (finish a) (fun b => accepted b ∧ ¬ evidence a.2 b) ≤ ε)
    (linked : Edges → β → Prop) :
    Pr (joint game finish) (fun o => accepted o.2 ∧ ¬ (D.Good o.1 ∧ linked o.1 o.2)) ≤
      ε + D.logError N + Pr (joint game finish) (fun o => accepted o.2 ∧
        D.Gap o.1 (evidence o.1 o.2) (linked o.1 o.2)) := by
  have hl : Pr (joint game finish) (fun o => ¬ D.Good o.1) ≤ D.logError N := by
    rw [pr_log game finish (fun E => ¬ D.Good E)]
    exact D.pr_bad_log game hN hc
  have hb := pr_finish game finish (fun E b => accepted b ∧ ¬ evidence E b) ht
  refine le_trans (pr_cover _ (q := fun o => (accepted o.2 ∧ ¬ evidence o.1 o.2) ∨ ¬ D.Good o.1) ?_)
    (add_le_add (le_trans (pr_cover _ (fun _ h => h)) (add_le_add hb hl)) le_rfl)
  rintro ⟨E, b⟩ ⟨ha, hd⟩
  by_cases hg : D.Good E
  · by_cases he : evidence E b
    · exact .inr ⟨ha, hg, he, fun hr => hd ⟨hg, hr⟩⟩
    · exact .inl (.inl ⟨ha, he⟩)
  · exact .inl (.inr hg)

section

variable (C : Edges → Programs BClaim) (hN : N < stateCount)
  (hc : game.QueryCostAtMost permutationCallCost N)
  (accepted : β → Prop) (st : β → List F) {ε : ℚ}
  (ht : ∀ a, Pr (finish a) (fun b => accepted b ∧ ¬ ∃ e, NodeEvidence (C a.2) e (st b)) ≤ ε)

include hN hc ht

/-- **Recursive composition.** The hash functions in the program specification
can depend on the log. A fixed choice has the limitation below. -/
theorem pr_not_derived (hT : ∀ E, (C E).TrueOf = trueOf) :
    Pr (joint game finish) (fun o => accepted o.2 ∧
        ¬ ∀ i, Derivable ((C o.1).rule i) ((C o.1).maxChildren i) (st o.2)) ≤
      ε + D.logError N +
        Pr (joint game finish) (fun o => accepted o.2 ∧ D.Missing (C o.1) o.1 (st o.2)) := by
  refine le_trans (Terminal.pr_mono _ ?_) (D.pr_unlinked game finish hN hc accepted
    (fun E b => ∃ e, NodeEvidence (C E) e (st b)) ht (fun E b => D.Replayed (C E) E (st b)))
  rintro ⟨E, b⟩ ⟨ha, hd⟩
  refine ⟨ha, ?_⟩
  rintro ⟨hg, e, h, hr⟩
  exact hd (derived_of_covered (C := D.observed (C E) E e) (covered (hT E) hg h hr))

/-- A replay need be supplied only on outcomes the experiment can return,
and only when the oracle bounds have not already charged a failure. -/
theorem pr_not_derived_of_replay (hT : ∀ E, (C E).TrueOf = trueOf)
    (hr : ∀ E b, May (joint game finish) (E, b) → accepted b → D.Good E →
      (∃ e, NodeEvidence (C E) e (st b)) → D.Replayed (C E) E (st b)) :
    Pr (joint game finish) (fun o => accepted o.2 ∧
        ¬ ∀ i, Derivable ((C o.1).rule i) ((C o.1).maxChildren i) (st o.2)) ≤
      ε + D.logError N := by
  refine le_trans (D.pr_not_derived game finish C hN hc accepted st ht hT) ?_
  apply add_le_of_nonpos_right
  rw [pr_eq_ex]
  refine le_trans (ex_mono_may _ (g := fun _ => 0) ?_) (le_of_eq (ex_const _ 0))
  rintro ⟨E, b⟩ h
  split
  · next hp => exact absurd (hr E b h hp.1 hp.2.1 hp.2.2.1) hp.2.2.2
  · exact le_rfl

end

theorem Replayed.match_leaf {D : Protocol} {C : Programs BClaim} {E st}
    (h : D.Replayed C E st) : ∃ tag a, InfoHash E tag a (C.hashLeaf a) := by
  obtain ⟨e, he, hs⟩ := h
  obtain ⟨l, _, hl, _⟩ := hs.node e _ he.valid
  obtain ⟨tag, hh⟩ := (hl 0).2.2.1.2 Visit.node.seen
  exact ⟨tag, l 0, hh⟩

variable (C : Programs BClaim) (hN : N < stateCount)
  (hc : game.QueryCostAtMost permutationCallCost N)

include hN hc

/-- A node hashes at least one leaf. Reproducing even that digest under
a fixed hash function is unlikely for the separate random permutation. -/
theorem pr_link (linked : Edges → β → Prop)
    (hm : ∀ {E x}, linked E x → ∃ tag a, InfoHash E tag a (C.hashLeaf a)) :
    Pr (joint game finish) (fun o => linked o.1 o.2) ≤
      N * fsDelta InfoHash.matchError N := by
  have h := InfoHash.pr_match C.hashLeaf game hN hc
  rw [← pr_log game finish (fun E => ∃ tag s, InfoHash E tag s (C.hashLeaf s))] at h
  exact le_trans (Terminal.pr_mono _ (fun _ h => hm h)) h

theorem pr_fixed_replay (st : β → List F) :
    Pr (joint game finish) (fun o => D.Replayed C o.1 (st o.2)) ≤
      N * fsDelta InfoHash.matchError N :=
  pr_link game finish C hN hc (fun E b => D.Replayed C E (st b)) (fun h => h.match_leaf)

/-- **Limit of the fixed-hash application.** Except for the explicit error
terms, acceptance itself is a lower bound for the missing-replay term.
It cannot be dropped on the strength of the permutation bounds. -/
theorem pr_gap_lower (accepted : β → Prop) (evidence : Edges → β → Prop) {ε : ℚ}
    (ht : ∀ a, Pr (finish a) (fun b => accepted b ∧ ¬ evidence a.2 b) ≤ ε)
    (linked : Edges → β → Prop)
    (hm : ∀ {E x}, linked E x → ∃ tag a, InfoHash E tag a (C.hashLeaf a)) :
    Pr (joint game finish) (fun o => accepted o.2) -
        (ε + D.logError N + N * fsDelta InfoHash.matchError N) ≤
      Pr (joint game finish) (fun o => accepted o.2 ∧ D.Gap o.1 (evidence o.1 o.2) (linked o.1 o.2)) := by
  rw [sub_le_iff_le_add, ← add_assoc, add_comm _ (ε + _)]
  refine le_trans (pr_cover _ ?_) (add_le_add
    (D.pr_unlinked game finish hN hc accepted evidence ht linked)
    (pr_link game finish C hN hc linked hm))
  intro o ha
  by_cases h : linked o.1 o.2
  · exact .inr h
  · exact .inl ⟨ha, fun h' => h h'.2⟩

theorem pr_missing_lower (accepted : β → Prop) (st : β → List F) {ε : ℚ}
    (ht : ∀ a, Pr (finish a) (fun b => accepted b ∧ ¬ ∃ e, NodeEvidence C e (st b)) ≤ ε) :
    Pr (joint game finish) (fun o => accepted o.2) -
        (ε + D.logError N + N * fsDelta InfoHash.matchError N) ≤
      Pr (joint game finish) (fun o => accepted o.2 ∧ D.Missing C o.1 (st o.2)) :=
  D.pr_gap_lower game finish C hN hc accepted (fun _ b => ∃ e, NodeEvidence C e (st b)) ht
    (fun E b => D.Replayed C E (st b)) (fun h => h.match_leaf)

end ZkLeanVM.Chain.Protocol
