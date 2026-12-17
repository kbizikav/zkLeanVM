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

end ZkLeanVM.Chain.Protocol
