module

public import LeanVM.ZeroKnowledge.Batch

@[expose] public section

/-!
# Honest ordinary sumcheck

Use the existing degree-two round polynomial of the product summand. Only its
two nonconstant coefficients are needed on the wire.
-/

namespace LeanVM.ZeroKnowledge.Batch

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir LeanVM.Fs Polynomial

private def tail (p : EF[X]) : Vec 2 EF := fun i => p.coeff i.val.succ

private theorem restore_poly (p : EF[X]) (h : p.natDegree ≤ 2) :
    ofCoeffs (restore (p.eval 0 + p.eval 1) (List.ofFn (tail p))) = p := by
  have hp : ofCoeffs (p.coeff 0 :: List.ofFn (tail p)) = p := by
    ext i
    rw [coeff_ofCoeffs]
    match i with
    | 0 | 1 | 2 => rfl
    | i + 3 =>
      rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i + 3 by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp), Option.getD_none]
  have hsum := congrArg (fun f : EF[X] => f.eval 0 + f.eval 1) hp
  simp only [eval_ofCoeffs, evalUnivariate_zero, evalUnivariate_one, List.headD_cons] at hsum
  rw [restore, ← div_eq_mul_inv, recover hsum]
  exact hp

/-- Interpolate only the two transmitted coefficients from evaluations at 0, 1 and -1. -/
def quadratic (f : EF → EF) : Vec 2 EF :=
  let a := f 1
  let b := f (-1)
  ![(a - b) / 2, (a + b) / 2 - f 0]

private theorem quadratic_eq {g : List EF → EF} (hg : DegLE 2 g) (n : ℕ) (bound : List EF) :
    quadratic (fun x => cubeSum n fun y => g (y ++ x :: bound)) = tail (roundPoly 2 g n bound) := by
  let p := roundPoly 2 g n bound
  let q := restore (p.eval 0 + p.eval 1) (List.ofFn (tail p))
  have he (x : EF) : p.eval x = (p.coeff 2 * x + p.coeff 1) * x + q.headD 0 := by
    have hq : ofCoeffs q = p := restore_poly _ (natDegree_roundPoly_le ..)
    conv_lhs => rw [← hq, eval_ofCoeffs]
    simp only [q, restore, tail, List.ofFn_succ, List.ofFn_zero, evalUnivariate, List.foldr_cons,
      List.foldr_nil, List.headD_cons, zero_mul, zero_add, Fin.val_succ, Fin.val_zero]
  have h2 : (2 : EF) ≠ 0 := by simpa using two_pow_ne_zero_EF 1
  have hx : (fun x => cubeSum n fun y => g (y ++ x :: bound)) = fun x => p.eval x :=
    funext fun x => (eval_roundPoly hg n bound x).symm
  rw [hx]
  change _ = tail p
  funext i
  fin_cases i <;> simp [quadratic, tail, he] <;> field_simp <;> ring

/-- Tails of the honest rounds. A round uses only the previously bound challenges. -/
def plain (g : List EF → EF) (bound : List EF) :
    {n : ℕ} → Vec n EF → Tails n 2 EF
  | 0, _ => Fin.elim0
  | n + 1, xs => Fin.cons (quadratic fun x => cubeSum n fun y => g (y ++ x :: bound))
      (plain g (xs 0 :: bound) (fun i : Fin n => xs i.succ))

theorem replay_plain {g : List EF → EF} (hg : DegLE 2 g) (bound : List EF)
    {n : ℕ} (xs : Vec n EF) :
    (replay (cubeSum n fun z => g (z ++ bound)) (rounds (plain g bound xs) xs)).2 =
      g ((List.ofFn xs).reverse ++ bound) := by
  induction n generalizing bound with
  | zero => simp [rounds, replay, cubeSum]
  | succ n ih =>
    rw [rounds, List.ofFn_succ, replay, ← roundPoly_zero_add_one hg]
    simp only [plain, Fin.cons_zero, Fin.cons_succ]
    rw [quadratic_eq hg, ← eval_ofCoeffs, restore_poly _ (natDegree_roundPoly_le _ _ _ _), eval_roundPoly hg]
    simpa only [rounds, List.ofFn_succ (f := xs), List.reverse_cons, List.append_assoc,
      List.singleton_append] using ih (xs 0 :: bound) (fun i => xs i.succ)

def product (m : ℕ) (rel : Relation) (T : List EF) {k : ℕ} (xs : Vec k EF) :
    Tails k 2 EF :=
  plain (gSum m k (fun y => tW rel.terms (rel.challenges ++ y)) T) [] xs

/-- The ordinary product sumcheck on the table leaves precisely the inner product
on the table with the first coordinates bound. -/
theorem product_correct {m k : ℕ} {rel : Relation} {T : List EF} (xs : Vec k EF)
    (hk : k ≤ m) (hT : T.length = 2 ^ m)
    (ha : Aff m (fun y => tW rel.terms (rel.challenges ++ y))) :
    Ordinary m k rel T (bindAll (List.ofFn xs) T) (product m rel T xs) xs := by
  have h := replay_plain (degLE_gSum ha k T) [] xs
  rw [gSum_start hk, gSum_end hk _ _ (List.length_ofFn (f := xs))] at h
  refine h.trans ?_
  unfold tableSum
  refine cubeSum_congr fun y _ hy => ?_
  rw [List.append_assoc, evalML_bindAll _ _ _ (by rw [hT, List.length_ofFn, hy, Nat.add_sub_cancel' hk])]

end LeanVM.ZeroKnowledge.Batch
