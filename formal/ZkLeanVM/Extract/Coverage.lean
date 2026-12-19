module

public import ZkLeanVM.Extract.Source

@[expose] public section

/-! A missing row defaults to zero. A nonzero table can agree with that
default on fewer positions than the dimension of one column. -/

namespace ZkLeanVM.Extract.Plain

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Whir ZkLeanVM.Terminal

private theorem zero_leaf (s m : ℕ) (x : EF) :
    encLeaf m s (List.replicate (2 ^ (s + m)) 0) x = List.replicate (2 ^ s) 0 := by
  have block (b : ℕ) :
      blockAt (List.replicate (2 ^ (s + m)) 0) m b = List.replicate (2 ^ m) 0 := by
    simp [blockAt]
  have eval := evalML_replicate_zero (expandFromUnivariate x m)
  rw [length_expand] at eval
  simp [encLeaf, block, eval]

/-- Positions whose decoded row differs from the missing-row default. Repeated paths
need not correspond to distinct permutation calls. -/
def nonzeroRows (w : Word) (h s : ℕ) : Finset (Fin (2 ^ h)) :=
  Finset.univ.filter fun j => tableOf w h true s j ≠ List.replicate (2 ^ s) 0

private theorem close_coverage {h m s a : ℕ} {w : Word} {p : List EF}
    (small : h ≤ 24)
    (close : Close (2 ^ h) m s (domPt h) a (tableOf w h true s) p)
    (ne : p ≠ List.replicate (2 ^ (s + m)) 0) :
    a ≤ (nonzeroRows w h s).card + (2 ^ m - 1) := by
  let A := AgrF (2 ^ h) m s (domPt h) (tableOf w h true s)
  let z := List.replicate (2 ^ (s + m)) (0 : EF)
  have overlap := card_inter_AgrF_le (s := s) (m := m) (domPt_inj small)
    (tableOf w h true s) close.1 (List.length_replicate ..) ne
  have subset : A p ⊆ nonzeroRows w h s ∪ (A p ∩ A z) := by
    intro j hj
    refine Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun zero => ?_)
    refine Finset.mem_inter.mpr ⟨hj, mem_AgrF.mpr ?_⟩
    unfold z
    rw [zero_leaf]
    simpa [nonzeroRows] using zero
  have enough : a ≤ (A p).card := by
    unfold A
    rw [card_AgrF]
    exact close.2
  exact enough.trans ((Finset.card_le_card subset).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left overlap _)))

private theorem recover_zero (d : ZkHeader) (lb n i : ℕ) :
    (d.recover lb (List.replicate n 0)).memory.cell i = 0 := by
  rw [← unpack_eq]
  simp only [unpack, List.getElem?_toArray, List.getElem?_map, List.getElem?_take,
    List.getElem?_replicate]
  split_ifs <;> rfl

theorem committed_coverage {cfg : WhirConfig} {a mult lb : ℕ} {t : Array F}
    {get : List F → Word} {e : Execution} (ok : checks cfg a mult = true)
    (src : Committed cfg a lb t get e) {i : ℕ} (nonzero : e.memory.cell i ≠ 0) :
    a ≤ (nonzeroRows (get (firstRoot t)) (lh cfg 0) (cfg.factorAt 0)).card + (2 ^ nv cfg 1 - 1) := by
  obtain ⟨d, p, _, _, _, close, rfl⟩ := src
  refine close_coverage (by simp only [checks, decide_eq_true_eq] at ok; exact ok.1) close ?_
  rintro rfl
  exact nonzero (recover_zero d _ _ _)

theorem read_of_positive {w : Word} {h s : ℕ} (enough : 0 < (nonzeroRows w h s).card) :
    ∃ j : Fin (2 ^ h), (w h j).isSome = true := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp enough
  refine ⟨j, Option.isSome_iff_ne_none.mpr fun miss => ?_⟩
  exact (Finset.mem_filter.mp hj).2 (by simp [tableOf, leafOf, miss])

end ZkLeanVM.Extract.Plain
