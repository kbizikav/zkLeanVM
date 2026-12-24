module

public import LeanVM.ZeroKnowledge.Opening
public import LeanVM.Whir.ZkSwitch

@[expose] public section

/-!
# The correlated reveals in the WHIR base case

The verifier gets a claim and openings of the *same* blind that is added to the secrets.
The simulator first chooses the revealed vector and then backs out the blind claim and
all blind rows. It uses the public relation and the already opened symbols.
-/

namespace LeanVM.ZeroKnowledge.Opening.Base

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs LeanVM.Whir LeanVM.Air Polynomial

def lastOracle (c : WhirConfig) := c.oracle c.nRounds
def finalVars (c : WhirConfig) := (lastOracle c).vars - (lastOracle c).fold
abbrev Message (c : WhirConfig) := Vec (2 ^ finalVars c) EF
abbrev Last (c : WhirConfig) := Vec (lastOracle c).randomness EF

/-- The folded table, its code randomness, and all masks including their high coefficients.
The reveal is in evaluation coordinates before the public change to univariate coefficients. -/
abbrev Secret (c : WhirConfig) := Message c × Last c × MaskValues c × MaskRows c
abbrev View (c : WhirConfig) := EF × Secret c × Last c × MaskRows c

variable {c : WhirConfig} {n : ℕ}

/-- All coefficients of one mask, the high ones last. -/
def reveal (s : Secret c) (i : Mask c) : List EF :=
  List.ofFn (Fin.append (s.2.2.1 i) (s.2.2.2 i))

noncomputable def polynomials (s : Secret c) : List EF[X] :=
  List.ofFn fun i => ofCoeffs (reveal s i)

/-- Compute the linear functional directly on vectors, with the high coefficients
outside the matching covectors. -/
def claim (rel : Relation) (s : Secret c) : EF :=
  (cubeSum (finalVars c) fun y =>
    tW rel.terms (rel.challenges ++ y) * evalMultilinearByEvals (List.ofFn s.1) y) +
      (List.zipWith Verifier.dotProduct (List.ofFn (reveal s)) rel.masks).sum

private theorem dot_eq : ∀ u v : List EF, Verifier.dotProduct u v = pdot (ofCoeffs u) v
  | _, [] => by rw [dotProduct_nil_right]; rfl
  | [], _ => by rw [dotProduct_nil_left, ofCoeffs_nil, pdot_zero]
  | a :: u, b :: v => by
    rw [dotProduct_cons, pdot, coeff_ofCoeffs, divX_ofCoeffs_cons, dot_eq u v]
    rfl

private theorem sum_dot : ∀ u v : List (List EF),
    (List.zipWith Verifier.dotProduct u v).sum = mdot (u.map ofCoeffs) v
  | [], _ => by simp [mdot]
  | _ :: _, [] => by simp [mdot_nil_right]
  | a :: u, b :: v => by
    rw [List.zipWith_cons_cons, List.sum_cons, dot_eq, sum_dot u v, List.map_cons, mdot]

theorem claim_eq (rel : Relation) (s : Secret c) :
    claim rel s =
    (cubeSum (finalVars c) fun y =>
      tW rel.terms (rel.challenges ++ y) * evalMultilinearByEvals (List.ofFn s.1) y) +
        mdot (polynomials s) rel.masks := by
  rw [claim, sum_dot, List.map_ofFn]
  rfl

def lastRows (p : Positions c) (s : Secret c) : Last c :=
  Code.opened (size (lastOracle c))
    (fun j => domPt (lastOracle c).logHeight (p.oracle (Fin.last _) j))
    (fun x => evalMultilinearByEvals (List.ofFn s.1) (expandFromUnivariate x (finalVars c))) s.2.1

def maskRows (p : Positions c) (s : Secret c) : MaskRows c :=
  Code.rows (masks p) (fun i => evalUnivariate (List.ofFn (s.2.2.1 i))) s.2.2.2

theorem ml_mix (a b : Vec n EF) (g : EF) (y : List EF) :
    evalMultilinearByEvals (List.ofFn (a + g • b)) y =
      evalMultilinearByEvals (List.ofFn a) y + g * evalMultilinearByEvals (List.ofFn b) y := by
  have h : List.ofFn (a + g • b) =
      List.zipWith (fun x z => 1 * x + g * z) (List.ofFn a) (List.ofFn b) := by
    apply List.ext_getElem <;> simp
  rw [h, evalML_zipWith _ _ _ _ _ (by simp), one_mul]

private theorem polynomial_mix (a b : Vec n EF) (g : EF) :
    ofCoeffs (List.ofFn (a + g • b)) =
      ofCoeffs (List.ofFn a) + C g * ofCoeffs (List.ofFn b) := by
  ext j
  simp only [coeff_add, coeff_C_mul, coeff_ofCoeffs, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> simp

private theorem polynomials_mix (a b : Secret c) (g : EF) :
    polynomials (a + g • b) =
      List.zipWith (fun x y => x + C g * y) (polynomials a) (polynomials b) := by
  unfold polynomials reveal
  apply List.ext_getElem
  · simp
  intro i hi hi'
  rw [List.getElem_ofFn, List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn,
    ← polynomial_mix]
  congr 2
  funext j
  induction j using Fin.addCases <;> simp

private theorem claim_mix (rel : Relation) (a b : Secret c) (g : EF) :
    claim rel (a + g • b) = claim rel a + g * claim rel b := by
  simp only [claim_eq]
  rw [polynomials_mix, mdot_lin _ _ _ _ (by simp [polynomials])]
  simp only [Prod.fst_add, Prod.smul_fst, ml_mix, mul_add, mul_left_comm _ g,
    cubeSum_add, cubeSum_mul_left]
  ring

theorem eval_vec (a : Vec n EF) (x : EF) :
    evalUnivariate (List.ofFn a) x = ∑ j, a j * x ^ j.val := Code.horner_eq a x

private theorem last_mix (p : Positions c) (a b : Secret c) (g : EF) :
    lastRows p (a + g • b) = lastRows p a + g • lastRows p b := by
  funext i
  simp only [lastRows, Code.opened, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    ml_mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem mask_mix (p : Positions c) (a b : Secret c) (g : EF) :
    maskRows p (a + g • b) = maskRows p a + g • maskRows p b := by
  funext i j
  simp only [maskRows, Code.rows, Pi.map_apply, Code.opened, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, eval_vec, smul_eq_mul,
    add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

def real (p : Positions c) (rel : Relation) (g : EF) (s blind : Secret c) : View c :=
  (claim rel blind, blind + g • s, lastRows p blind, maskRows p blind)

def simulator (p : Positions c) (rel : Relation) (g : EF)
    (last : Last c) (ms : MaskRows c) (reveal : Secret c) : View c :=
  (claim rel reveal - g * rel.target, reveal,
   lastRows p reveal - g • last, maskRows p reveal - g • ms)

/-- For any mixing challenge, including zero, and every true final relation. -/
theorem simulate (p : Positions c) (rel : Relation) (g : EF) (s : Secret c)
    (h : RelAt (finalVars c) rel (List.ofFn s.1) (polynomials s)) (test : View c → ℚ) :
    avg (fun b => test (real p rel g s b)) =
      avg (fun r => test (simulator p rel g (lastRows p s) (maskRows p s) r)) := by
  have he : claim rel s = rel.target := (claim_eq rel s).trans h
  refine Eq.trans ?_ (avg_equiv (Equiv.addRight (g • s))
    (test ∘ simulator p rel g (lastRows p s) (maskRows p s)))
  refine congrArg avg (funext fun b => ?_)
  change test (real p rel g s b) =
    test (simulator p rel g (lastRows p s) (maskRows p s) (b + g • s))
  simp only [real, simulator, claim_mix, last_mix, mask_mix, he, add_sub_cancel_right]

end LeanVM.ZeroKnowledge.Opening.Base
