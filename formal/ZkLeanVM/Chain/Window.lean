module

public import ZkLeanVM.Chain.Breach

@[expose] public section

/-!
# A short witness to an ordering violation

One new edge can fail the forward and inverse conditions for different
reasons. Each reason uses at most one older edge. Preserving the order
of all three suffices, even when the original walk is arbitrarily long.
-/

namespace ZkLeanVM.Chain.Protocol

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

private theorem pair {E : Edges} {a b : Edge} (ha : a ∈ E) (hb : b ∈ E) :
    ∃ L : Edges, L.Sublist E ∧ L.length ≤ 2 ∧ a ∈ L ∧ b ∈ L := by
  induction E with
  | nil => contradiction
  | cons e E ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨[_], List.singleton_sublist.mpr (.head _), by simp, .head _, .head _⟩
      · exact ⟨[a, b], (List.singleton_sublist.mpr hb').cons_cons _, le_rfl, .head _, .tail _ (.head _)⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨[b, a], (List.singleton_sublist.mpr ha').cons_cons _, le_rfl, .tail _ (.head _), .head _⟩
      obtain ⟨L, sub, rest⟩ := ih ha' hb'
      exact ⟨L, sub.cons _, rest⟩

private theorem timely {E : Edges}
    (small : ∀ L : Edges, L.Sublist E → L.length ≤ 3 → Reduction.Timely L) :
    Reduction.Timely E := by
  induction E with
  | nil => trivial
  | cons e E ih =>
    refine ⟨ih fun L sub => small L (sub.cons _), ?_⟩
    rintro ⟨a, ha, eq⟩ b hb
    obtain ⟨L, sub, len, h₁, h₂⟩ := pair ha hb
    exact (small _ (sub.cons_cons e) (Nat.succ_le_succ len)).2 ⟨a, h₁, eq⟩ b h₂

private theorem failed {E : Edges} (ne : E ≠ []) (p : Prop) (f : Edge → Prop)
    (h : ¬ (p ∧ ∀ a ∈ E, f a)) : ∃ a ∈ E, ¬ (p ∧ f a) := by
  by_contra! hn
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ne
  exact h ⟨(hn a ha).1, fun b hb => (hn b hb).2⟩

private theorem no_fail {E : Edges} (small : ∀ L : Edges, L.Sublist E → L.length ≤ 3 → NoFail L) :
    NoFail E := by
  induction E with
  | nil => trivial
  | cons e E ih =>
    by_cases empty : E = []
    · subst E
      exact small _ (List.Sublist.refl _) (by simp)
    refine ⟨?_, ?_, ih fun L sub => small L (sub.cons _)⟩
    · by_contra! bad
      obtain ⟨a, ha, hf⟩ := failed empty (Sane e) (fun u => ∀ v ∈ news e, v ∉ vals u) bad.1
      obtain ⟨b, hb, hi⟩ := failed empty (¬ IVform (capX e))
        (fun u => capX e ∉ vals u ∧ rateX e ∉ vals u) bad.2
      obtain ⟨L, sub, len, h₁, h₂⟩ := pair ha hb
      rcases (small _ (sub.cons_cons e) (Nat.succ_le_succ len)).1 with h | h
      · exact hf ⟨h.1, h.2 a h₁⟩
      · exact hi ⟨h.1, h.2 b h₂⟩
    · intro dup
      obtain ⟨b, hb, he⟩ := List.mem_map.mp dup
      have sub := (List.singleton_sublist.mpr hb).cons_cons e
      exact (small _ sub (by simp)).2.1 (List.mem_map.mpr ⟨b, .head _, he⟩)

theorem order_witness {D : Protocol} {E : Edges} (bad : ¬ D.Ordered E) :
    ∃ L : Edges, L.Sublist E ∧ L.length ≤ 3 ∧ ¬ D.Ordered L := by
  by_contra! small
  refine bad ⟨timely (fun L s n => (small L s n).1), fun k hk => no_fail ?_⟩
  intro L sub n
  obtain ⟨H, s, rfl⟩ := List.sublist_map_iff.mp sub
  exact (small H s (by simpa using n)).2 k hk

variable {D : Protocol} {E H : Edges}

private theorem timely_sublist (sub : H.Sublist E) (h : Reduction.Timely E) :
    Reduction.Timely H := by
  induction sub with
  | slnil => trivial
  | cons _ _ ih => exact ih h.1
  | cons_cons _ sub ih =>
    refine ⟨ih h.1, ?_⟩
    rintro ⟨a, ha, eq⟩ b hb
    exact h.2 ⟨a, sub.subset ha, eq⟩ b (sub.subset hb)

private theorem safe_sublist (sub : H.Sublist E) (h : NoFail E) : NoFail H := by
  induction sub with
  | slnil => trivial
  | cons _ _ ih => exact ih h.2.2
  | cons_cons _ sub ih =>
    refine ⟨?_, fun mem => h.2.1 ((sub.map Prod.fst).subset mem), ih h.2.2⟩
    rcases h.1 with f | i
    · exact .inl ⟨f.1, fun e he => f.2 e (sub.subset he)⟩
    · exact .inr ⟨i.1, fun e he => i.2 e (sub.subset he)⟩

theorem Ordered.sublist (h : D.Ordered E) (sub : H.Sublist E) : D.Ordered H :=
  ⟨timely_sublist sub h.1, fun k hk =>
    safe_sublist (sub.map (Prod.map _ _)) (h.2 k hk)⟩

private theorem answers {α : Type} {x : Comp α} {v : α}
    (sub : H ⊆ E) (h : MayIn H x v) : MayIn E x v := by
  induction x with
  | pure => exact h
  | query q _ ih =>
    obtain ⟨r, hr, next⟩ := h
    refine ⟨r, ?_, ih r next⟩
    cases q with
    | coin => trivial
    | permutation p => cases p <;> exact sub hr

private theorem rounds {e : Edge} {x y p} (sub : H ⊆ E)
    (h : Reduction.Rounds H e x p y) : Reduction.Rounds E e x p y := by
  induction h with
  | done => exact .done
  | step a b pad value _ ih =>
    exact .step ⟨sub a.1, a.2⟩ ⟨sub b.1, b.2⟩ pad value ih

private theorem hash {t a d} (sub : H ⊆ E) (h : InfoHash H t a d) : InfoHash E t a d := by
  obtain ⟨p, c, s, e, seen, value⟩ := h
  exact ⟨p, c, s, e, Fs.Chain.mono (fun _ he => sub he) seen, value⟩

/-- Only the order test cares about the positions of the selected edges.
A witness may be chosen after seeing the entire chronological log. -/
theorem Breach.of_sublist (bad : D.Breach H) (sub : H.Sublist E) : D.Breach E := by
  cases bad with
  | reader layer checked no =>
    obtain ⟨wf, proof, run⟩ := checked
    exact .reader layer ⟨wf, proof, answers sub.subset run⟩ no
  | reduction key checked good no =>
    obtain ⟨s, e, cs, n, seen, h⟩ := checked
    exact .reduction key ⟨s, e, cs, n, Fs.Chain.mono (fun _ he => sub.subset he) seen,
      rounds sub.subset h⟩ good no
  | collision a b ne => exact .collision (hash sub.subset a) (hash sub.subset b) ne
  | order bad => exact .order fun ok => bad (ok.sublist sub)

/-- The budget is on the whole game, including discarded calls. -/
theorem pr_sublist {α : Type} (D : Protocol) (game : Comp α) {q : ℕ}
    (hq : q < stateCount) (cost : game.QueryCostAtMost permutationCallCost q) :
    Pr ((game.interp lazyPermutation).run [])
      (fun a => ∃ L : Edges, L.Sublist a.2 ∧ D.Breach L) ≤ D.recursionError q := by
  refine le_trans (Terminal.pr_mono _ ?_) (D.pr_breach game hq cost)
  rintro a ⟨_, sub, bad⟩
  exact bad.of_sublist sub

end ZkLeanVM.Chain.Protocol
