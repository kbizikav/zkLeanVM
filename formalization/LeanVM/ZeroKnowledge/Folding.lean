module

public import LeanVM.ZeroKnowledge.Whir

@[expose] public section

/-!
# Folding a blinded oracle row

The same public linear map folds the messages and their high coefficients.
It suffices to check the ordinary encoding, before adding any randomness.
-/

namespace LeanVM.ZeroKnowledge.Opening

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir

variable {c : WhirConfig}

private def ml {n : ℕ} (point : List EF) : Vec n EF →ₗ[EF] EF where
  toFun a := evalMultilinearByEvals (List.ofFn a) point
  map_add' a b := by simpa using Base.ml_mix a b 1 point
  map_smul' g a := by
    have hz : evalMultilinearByEvals (List.ofFn (0 : Vec n EF)) point = 0 := by
      simpa using (Base.ml_mix (0 : Vec n EF) 0 1 point).symm
    simpa [hz] using Base.ml_mix (0 : Vec n EF) a g point

def query (p : Positions c) (i : Round c) (j : Fin (c.oracle i.val).randomness) : EF :=
  domPt (c.oracle i.val).logHeight (p.oracle i j)

private theorem linear_row (p : Positions c) (v : Input c) (b : Initial c) (e : Later c)
    (i : Round c) (j : Fin (c.oracle i.val).randomness) :
    row (Code.rows (initial p) v.first b) (Code.rows (later p) v.next e) i j =
      row (Code.rows (initial p) v.first 0) (Code.rows (later p) v.next 0) i j +
        query p i j ^ size (c.oracle i.val) •
          ∑ k, query p i j ^ k.val • row b e i k := by
  induction i using Fin.cases with
  | zero =>
    funext a
    simp only [row, Fin.cases_zero, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [show (0 : Initial c) = fun _ _ => (0 : F) from rfl, Code.rows, initial,
      Code.opened, Pi.map, query, domPt, zero_mul,
      Finset.sum_const_zero, mul_zero, add_zero, ← ofBaseHom_apply, map_add, map_mul, map_pow, map_sum]
    exact congrArg (_ + ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
  | succ i =>
    funext a
    simp only [row, Fin.cases_succ, Code.rows, later, Code.opened, Pi.map, query, Fin.val_succ,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, mul_zero, add_zero, mul_comm (e _ _)]

/-- The ordinary code of the folded table agrees with the folded unblinded symbols. -/
def Encoding (d : Draws c) (v : Input c) : Prop :=
  ∀ i : Round c, ∀ j,
    folded i (d.gammas i) (Code.rows (initial d.positions) v.first 0)
      (Code.rows (later d.positions) v.next 0) j =
    evalMultilinearByEvals (List.ofFn (v.tables i))
      (expandFromUnivariate (query d.positions i j) ((c.oracle i.val).vars - (c.oracle i.val).fold))

theorem Encoding.fold {d : Draws c} {v : Input c} (h : Encoding d v)
    (b : Initial c) (e : Later c) (i : Round c) (j : Fin (c.oracle i.val).randomness) :
    folded i (d.gammas i) (Code.rows (initial d.positions) v.first b)
      (Code.rows (later d.positions) v.next e) j =
    evalMultilinearByEvals (List.ofFn (v.tables i))
      (expandFromUnivariate (query d.positions i j) ((c.oracle i.val).vars - (c.oracle i.val).fold)) +
      query d.positions i j ^ size (c.oracle i.val) *
        evalUnivariate (List.ofFn (folded i (d.gammas i) b e)) (query d.positions i j) := by
  rw [← h i j, Base.eval_vec]
  change ml (List.ofFn (d.gammas i)) (row (Code.rows (initial d.positions) v.first b)
    (Code.rows (later d.positions) v.next e) i j) = _
  rw [linear_row, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, ml, LinearMap.coe_mk, AddHom.coe_mk, folded,
    mul_comm (query _ _ _ ^ _)]

theorem Encoding.last {d : Draws c} {v : Input c} (h : Encoding d v)
    (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) (m : MaskRows c) :
    Base.lastRows d.positions (secret d v b e o r m) =
      lastFold d (Code.rows (initial d.positions) v.first b) (Code.rows (later d.positions) v.next e) := by
  funext j
  have he := h.fold b e (Fin.last _) j
  rw [Base.eval_vec] at he
  exact he.symm

end LeanVM.ZeroKnowledge.Opening
