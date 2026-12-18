module

public import ZkGuest.ReaderMaskedAirSum

@[expose] public section

/-! At the allocation cursor the verifier truncates the pad vector. The ledger bound lets us recover both guest dot products without imposing zeros on unused memory. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {l : Ledger} {n N : ℕ}

theorem finish_eval (pad : ℕ → EF) (l : Ledger) (eta : EF)
    (hl : Bounded l.next l.relations) :
    (finishOut l eta).1.size = l.next ∧
    padDot pad (finishOut l eta).1 - (finishOut l eta).2 =
      Verifier.dotProduct (powers eta l.relations.length) (l.relations.map (padEval pad)) := by
  let cut (i : ℕ) := if i < l.next then pad i else 0
  have same : ∀ r ∈ l.relations, padEval cut r = padEval pad r := fun r hr =>
    hl _ hr cut pad fun i hi => ite_eq_left hi
  have bounded : ∀ i, (Array.replicate l.next (0 : EF)).size ≤ i → cut i = 0 := by
    simp [cut]
    intro i hi
    omega
  obtain ⟨size, h⟩ := finish_fold cut (List.zip l.relations (powers eta l.relations.length))
    (Array.replicate l.next 0) 0 bounded
  have len : (finishOut l eta).1.size = l.next := size.trans Array.size_replicate
  have dot : padDot cut (finishOut l eta).1 = padDot pad (finishOut l eta).1 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [len, Finset.mem_range] at hi
    simp [cut, hi]
  have zero : padDot cut (Array.replicate l.next 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [Array.getElem?_replicate]
      split <;> simp
  rw [zero, sub_zero, zero_add, sum_zip_powers, List.map_congr_left same] at h
  rw [← dot]
  exact ⟨len, h⟩

theorem recorded.map {a c w : F} {rs : List Affine} (h : recorded m a c w n rs)
    (f : Affine → EF) (g : ℕ → EF)
    (agree : ∀ i r, Stored m a (MaskedLayer.atPad c i) (MaskedLayer.atPad w i) r → f r = g i) :
    rs.map f = (List.range n).map g := by
  apply List.ext_getElem
  · simp [h.1]
  intro i ha hb
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  exact agree _ _ (h.2 i _ (List.getElem?_eq_getElem _))

theorem dot_sub (x : List EF) (f g : ℕ → EF) (n : ℕ) :
    Verifier.dotProduct x ((List.range n).map (fun i => f i - g i)) =
      Verifier.dotProduct x ((List.range n).map f) - Verifier.dotProduct x ((List.range n).map g) := by
  generalize List.range n = is
  induction is generalizing x with
  | nil => simp [Air.dotProduct_nil_right]
  | cons i is ih =>
    cases x with
    | nil => simp [Air.dotProduct_nil_left]
    | cons a x =>
      simp only [List.map_cons, Air.dotProduct_cons, ih]
      ring

theorem LedgerAt.finish (state : LedgerAt m fp n N l) {t p : F} (powersAt : Powers m n t p) :
    (finishOut l (ef m t)).1.size = N ∧
    (finishOut l (ef m t)).2 = 0 - dotSum m false (cell m (fp + 9084)) p n ∧
    padDot (pad m (cell m (fp + 123))) (finishOut l (ef m t)).1 =
      0 - dotSum m false (cell m (fp + 9300)) p n := by
  let w := pad m (cell m (fp + 123))
  let c := pad m (cell m (fp + 9084))
  let v := pad m (cell m (fp + 9300))
  have ok : Bounded l.next l.relations := state.next.symm ▸ state.kept
  obtain ⟨size, full⟩ := finish_eval w l (ef m t) ok
  have zero := (finish_eval (fun _ => 0) l (ef m t) ok).2
  have cs : l.relations.map (padEval (fun _ => 0)) = (List.range n).map c := by
    apply recorded.map state.checked
    intro i r h
    simpa [padEval, c, pad, MaskedLayer.atPad] using h.1
  have ws : l.relations.map (padEval w) = (List.range n).map fun i => c i - v i :=
    recorded.map state.checked _ _ (fun _ _ h => h.2)
  rw [state.checked.1, ← powers_efs powersAt, cs] at zero
  rw [state.checked.1, ← powers_efs powersAt, ws, dot_sub] at full
  simp only [padDot, zero_mul, Finset.sum_const_zero] at zero
  rw [dot_ext, dot_ext]
  refine ⟨size.trans state.next, ?_, ?_⟩
  · change _ = 0 - Verifier.dotProduct _ ((List.range n).map c)
    rw [← zero]
    ring
  · rw [← zero] at full
    change padDot w _ = 0 - Verifier.dotProduct _ ((List.range n).map v)
    rw [← sub_eq_zero]
    linear_combination full

end ZkGuest.Reader.Masked
