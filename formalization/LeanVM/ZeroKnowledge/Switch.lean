module

public import LeanVM.ZeroKnowledge.Batch
public import LeanVM.ZeroKnowledge.Folding

@[expose] public section

/-!
# Correctness of the switch answers

An OOD answer uses all the low coefficients of the switch mask. An ordinary
query uses only the old folded blinding. Neither uses the high coefficients.
-/

namespace LeanVM.ZeroKnowledge.Opening

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir Polynomial

variable {c : WhirConfig} {d : Draws c} {v : Input c}

theorem next_vars (c : WhirConfig) (i : ℕ) :
    (c.oracle (i + 1)).vars = (c.oracle i).vars - (c.oracle i).fold :=
  oracle_vars_succ c i

private theorem trn_low (low high : List EF) :
    trn low.length (ofCoeffs (low ++ high)) = ofCoeffs low := by
  ext i
  rw [coeff_trn, coeff_ofCoeffs, coeff_ofCoeffs]
  by_cases h : i < low.length
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · simp [h, List.getD_eq_getElem?_getD]

private theorem from_zip {α β : Type} {n : ℕ} {f : Vec n α} {g : Vec n β} {x : α × β}
    (h : x ∈ (List.ofFn f).zip (List.ofFn g)) : ∃ i, x = (f i, g i) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨j, by simpa using hj⟩, by simp⟩

def switchLow (d : Draws c) (b : Initial c) (e : Later c) (o : OOD c) (i : Switch c) :
    List EF :=
  List.ofFn (folded i.castSucc (d.gammas i.castSucc) b e) ++ List.ofFn (o i)

private theorem switch_vals (he : Encoding d v) (rho : OOD c)
    (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) (i : Switch c)
    (high : List EF) (x : EF × EF × ℕ) (hx : x ∈ answers d rho (beforeBase d rho v b e o r) i) :
    x.2.2 ≤ (c.oracle i.val).randomness + oodCount c i ∧
    swVal (c.oracle (i.val + 1)).vars (List.ofFn (v.tables i.castSucc))
      (ofCoeffs (switchLow d b e o i ++ high)) x = x.2.1 := by
  have ht : (List.ofFn (v.tables i.castSucc)).length = 2 ^ (c.oracle (i.val + 1)).vars := by
    rw [List.length_ofFn, next_vars]; rfl
  unfold answers swAnswers at hx
  rw [swVal, eval_swPoly ht]
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    obtain ⟨j, rfl⟩ := from_zip ha
    refine ⟨le_rfl, ?_⟩
    have hp := trn_low (switchLow d b e o i) high
    simp only [switchLow, List.length_append, List.length_ofFn, Fin.val_castSucc] at hp
    simp only [switchLow, hp, eval_ofCoeffs, evalUnivariate_append, List.length_ofFn,
      beforeBase, Code.rows, Pi.map, Code.opened, ood, oodPolynomial, Base.eval_vec, pow_add]
    ring_nf
    rfl
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    obtain ⟨j, rfl⟩ := from_zip ha
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have hp := trn_low (List.ofFn (folded i.castSucc (d.gammas i.castSucc) b e))
      (List.ofFn (o i) ++ high)
    simp only [List.length_ofFn, Fin.val_castSucc] at hp
    simp only [switchLow, List.append_assoc, hp, eval_ofCoeffs, next_vars]
    exact (he.fold b e i.castSucc j).symm

private theorem eval_errors (x : EF) (ys : List (EF × EF × ℕ)) (f : EF × EF × ℕ → EF)
    (h : ∀ y ∈ ys, f y = y.2.1) :
    evalUnivariate (0 :: ys.map fun y => f y - y.2.1) x = 0 := by
  have he : (ys.map fun y => f y - y.2.1) = List.replicate ys.length 0 := by
    apply List.ext_getElem
    · simp
    intro i hi _
    rw [List.getElem_map, h _ (List.getElem_mem _), sub_self, List.getElem_replicate]
  rw [he, ← List.replicate_succ]
  exact evalUnivariate_replicate_zero _ _

/-- All the answers added in a switch are correct with the *same* committed mask. -/
theorem switch_advance (he : Encoding d v) (rho : OOD c)
    (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) (i : Switch c)
    {ξ : List EF[X]} {rel : Relation} {future : List (List EF)}
    (hp : Batch.Pending ξ rel (switchLow d b e o i :: future))
    (hr : RelAt (c.oracle (i.val + 1)).vars rel (List.ofFn (v.tables i.castSucc)) ξ) :
    let out := switchRel d rho (beforeBase d rho v b e o r) rel i
    RelAt (c.oracle (i.val + 1)).vars out (List.ofFn (v.tables i.castSucc)) ξ ∧
      Batch.Pending ξ out future := by
  obtain ⟨hlen, hmask⟩ := hp
  obtain ⟨_, rest, ⟨high, rfl⟩, hrest, hdrop⟩ := List.forall₂_cons_left_iff.mp hmask
  have hlt : rel.masks.length < ξ.length := by
    have ht := congrArg List.length hdrop
    rw [List.length_drop, List.length_cons] at ht
    omega
  rw [List.drop_eq_getElem_cons hlt, List.cons.injEq] at hdrop
  constructor
  · have h := switch_vals he rho b e o r i high
    have ht : (List.ofFn (v.tables i.castSucc)).length = 2 ^ (c.oracle (i.val + 1)).vars := by
      rw [List.length_ofFn, next_vars]; rfl
    apply (switch_rel _ ht rel hlen _ (fun x hx => (h x hx).1)).mpr
    unfold RelAt at hr
    rw [hr, sub_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      hdrop.1]
    exact eval_errors _ _ _ fun x hx => (h x hx).2
  · simp only [Batch.Pending, switchRel, swRel, List.length_append, List.length_singleton,
      hdrop.2]
    exact ⟨hlt, hrest⟩

end LeanVM.ZeroKnowledge.Opening
