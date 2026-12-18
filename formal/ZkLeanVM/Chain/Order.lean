module

public import ZkLeanVM.Chain.Timing

@[expose] public section

/-!
# The order of claims in a chain of reductions

Index each claim by the first permutation input carrying the first
coordinate of its point. In a timely log, every absorbed claim precedes
the reduced claim. The index is independent of the key and the proof
that produced the claim.
-/

namespace ZkLeanVM.Chain.Reduction

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM.Fs

def inputs (E : Edges) := (E.map inputEF).reverse

def rank (E : Edges) (c : BClaim) := (inputs E).idxOf (c.1.headD 0)

private theorem inputs_cons (E : Edges) (e : Edge) :
    inputs (e :: E) = inputs E ++ [inputEF e] := by
  simp [inputs]

private theorem rank_mono {l : List EF} {x y : EF} (h : l.idxOf x < l.idxOf y)
    (a : EF) : (l ++ [a]).idxOf x < (l ++ [a]).idxOf y := by
  have hx := List.idxOf_lt_length_iff.mp (h.trans_le List.idxOf_le_length)
  rw [List.idxOf_append_of_mem hx]
  by_cases hy : y ∈ l
  · rwa [List.idxOf_append_of_mem hy]
  · rw [List.idxOf_append_of_notMem hy]
    exact (List.idxOf_lt_length_iff.mpr hx).trans_le (Nat.le_add_right _ _)

private theorem inputs_relabel (iv : Half) (E : Edges) :
    inputs (relabel (rename iv) E) = inputs E := by
  have same (a : Edge) : inputEF (Prod.map (rename iv) (rename iv) a) = inputEF a := by
    change efOf (rateH (splitEquiv.symm (Equiv.swap iv unitIv (capH a.1), rateH a.1))) = _
    rw [rateH_symm]
    rfl
  simp only [inputs, relabel, List.map_map, Function.comp_def, same]

private theorem Timely.rename {E : Edges} (h : Timely E) (iv : Half) :
    Timely (relabel (Reduction.rename iv) E) := by
  induction E with
  | nil => trivial
  | cons e E ih =>
    rw [Timely] at h
    refine ⟨ih h.1, ?_⟩
    rintro ⟨a, ha, hx⟩ b hb
    obtain ⟨a, ha₀, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, hb₀, rfl⟩ := List.mem_map.mp hb
    change capOf (splitEquiv.symm (Equiv.swap iv unitIv (capH e.1), rateH e.1)) =
      capOf (splitEquiv.symm (Equiv.swap iv unitIv (capH a.2), rateH a.2)) at hx
    rw [capOf_split, capOf_split] at hx
    have hc := (Equiv.swap iv unitIv).injective (List.ofFn_injective hx)
    change efOf (rateH (splitEquiv.symm (Equiv.swap iv unitIv (capH e.2), rateH e.2))) ≠
      efOf (rateH (splitEquiv.symm (Equiv.swap iv unitIv (capH b.1), rateH b.1)))
    rw [rateH_symm, rateH_symm]
    exact h.2 ⟨a, ha₀, by rw [capX, capY, capOf_eq, capOf_eq, hc]⟩ b hb₀

private theorem absorbed {E : Edges} {iv c xs e x}
    (h : Fs.Chain E iv c xs e) (hm : absStep x ∈ xs) :
    ∃ d ∈ E, rateX d = x := by
  induction h with
  | first => simp at hm
  | @step _ a b act _ hb hi ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · exact ⟨_, hb, ((input_halves hi).1 rfl).2⟩
    · exact ih h

private theorem earlier {E : Edges} {iv c x y xs e} (h : Timely E) (good : NoFail E)
    (hi : IVform iv) (chain : Fs.Chain E iv c (absStep y :: xs) e) (mem : absStep x ∈ xs)
    (u : EF) (hu : ∀ d, rateX d = x → inputEF d = u) :
    (inputs E).idxOf u < (inputs E).idxOf (challenge e) := by
  induction E with
  | nil => exact absurd chain.mem List.not_mem_nil
  | cons a E ih =>
    rw [Timely] at h
    rw [inputs_cons]
    rcases chain_cons good hi chain with ch | ⟨rfl, _, _, d, hd, he⟩
    · exact rank_mono (ih h.1 good.2.2 ch) _
    · have fresh := h.2 ⟨d, hd.mem, ((input_halves he).1 rfl).1⟩
      have hy : challenge e ∉ inputs E := by
        rw [inputs, List.mem_reverse]
        rintro hx
        obtain ⟨b, hb, eq⟩ := List.mem_map.mp hx
        exact fresh b hb eq.symm
      obtain ⟨b, hb, hr⟩ := absorbed hd mem
      have hx : u ∈ inputs E := List.mem_reverse.mpr (List.mem_map.mpr ⟨b, hb, hu b hr⟩)
      rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem hy]
      exact (List.idxOf_lt_length_iff.mpr hx).trans_le (Nat.le_add_right _ _)

private theorem aligned (pre rest : List F) (k : ℕ) (hlen : pre.length = 8 * k)
    (hr : 8 ≤ rest.length) : rest.take 8 ∈ chunks8 (pre ++ rest) := by
  induction k generalizing pre with
  | zero =>
    obtain rfl : pre = [] := List.length_eq_zero_iff.mp (by omega)
    rw [List.nil_append, chunks8]
    split
    · next h =>
      have ht : rest.take 8 = rest := List.take_of_length_le h
      have hn : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
      simp [ht, hn]
    · exact .head _
  | succ k ih =>
    rw [chunks8, dite_eq_right (show ¬ (pre ++ rest).length ≤ rate by
      rw [List.length_append, hlen]; unfold rate; omega)]
    refine List.mem_cons_of_mem _ ?_
    rw [List.drop_append_of_le_length (by unfold rate; omega)]
    exact ih _ (by rw [List.length_drop]; unfold rate; omega)

private theorem point_chunk {cs : List BClaim} {c : BClaim} (hc : c ∈ cs)
    (width : ∀ a ∈ cs, a.1.length = 21) :
    (flatClaim c).take 8 ∈ chunks8 (cs.flatMap flatClaim) := by
  have len (xs : List BClaim) (h : ∀ a ∈ xs, a.1.length = 21) :
      (xs.flatMap flatClaim).length = 8 * (14 * xs.length) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.forall_mem_cons] at h
      rw [List.flatMap_cons, List.length_append, flatClaim_length h.1, ih h.2, List.length_cons]
      omega
  have ht : 8 ≤ (flatClaim c).length := by rw [flatClaim_length (width c hc)]; decide
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hc
  rw [List.flatMap_append, List.flatMap_cons]
  have h := aligned _ (flatClaim c ++ post.flatMap flatClaim) _ (len pre
    (fun a ha => width a (List.mem_append_left _ ha))) (by rw [List.length_append]; omega)
  rwa [List.take_append_of_le_length ht] at h

private theorem first_coordinate {c : BClaim} (width : c.1.length = 21) (d : Edge)
    (h : rateX d = (flatClaim c).take 8) : inputEF d = c.1.headD 0 := by
  have hd : embedEF ((rateX d).take 5) = [inputEF d] := by
    rw [rateX, rateOf_eq]
    simp [List.ofFn_succ, embedEF, inputEF, efOf]
  rw [h, List.take_take, flatClaim] at hd
  cases c with
  | mk point v =>
    cases point with
    | nil => simp at width
    | cons a point =>
      simp [EF.toList, embedEF] at hd
      exact hd.symm

/-- A nonempty step reduction absorbs both claims for each child. Its
output has higher rank than each one, even across different programs. -/
theorem Key.Checked.rank_lt {k : Key} {E : Edges} {cs : List BClaim} {out c : BClaim}
    (hc : k.Checked E cs out) (hn : k.n = 21) (ht : Timely E)
    (hf : NoFail (relabel (rename k.iv) E)) (hmem : c ∈ cs) :
    rank E c < rank E out := by
  obtain ⟨e, x, y, nonce, he, ch⟩ := hc.first (by omega)
  obtain ⟨s, _, hcs, _⟩ := hc
  have width (a) (ha : a ∈ cs) : a.1.length = 21 := (s.width a (hcs.symm ▸ ha)).trans hn
  unfold rank
  rw [he, ← inputs_relabel k.iv E]
  refine earlier (ht.rename _) hf ⟨1, rfl⟩ ch ?_ _ (first_coordinate (width c hmem))
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem
    (List.mem_reverse.mpr (point_chunk hmem width)))

end ZkLeanVM.Chain.Reduction
