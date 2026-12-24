module

public import LeanVM.ZeroKnowledge.Messages
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# Opened symbols of the hiding WHIR codes

The simulator encodes zero with fresh blinding coefficients. This keeps repeated positions
consistent, even when two columns have different message lengths. No distinctness or
uniformity of the queried positions is needed.
-/

namespace LeanVM.ZeroKnowledge.Code

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs Polynomial

variable {K : Type} [Field K] {t : ℕ}

/-- `encode`, `encode_masks` and `code_at`: the random part starts at exponent `offset`. -/
def opened (offset : ℕ) (x : Vec t K) (p : K → K) (r : Vec t K) : Vec t K :=
  fun i => p (x i) + x i ^ offset * ∑ j, r j * x i ^ j.val

/-- Horner evaluation avoids recomputing the point and its powers for every coefficient. -/
def horner (a : Vec t K) (x : K) : K :=
  (List.ofFn a).foldr (fun c acc => acc * x + c) 0

theorem horner_eq (a : Vec t K) (x : K) : horner a x = ∑ j, a j * x ^ j.val := by
  induction t with
  | zero => simp [horner]
  | succ n ih =>
    unfold horner
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change horner (fun i : Fin n => a i.succ) x * x + a 0 = _
    rw [ih, Finset.sum_mul]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc, add_comm]

def openedHorner (offset : ℕ) (x : Vec t K) (p : K → K) (r : Vec t K) : Vec t K :=
  fun i =>
    let z := x i
    p z + npowBinRec offset z * horner r z

@[csimp] theorem opened_eq_horner : @opened = @openedHorner := by
  funext K inst t offset x p r i
  have h (k : ℕ) (z : K) : npowBinRec k z = z ^ k := by
    induction k with
    | zero => rw [npowBinRec_zero, pow_zero]
    | succ k ih => rw [npowBinRec_succ, ih, pow_succ]
  simp only [openedHorner, horner_eq, opened, h]

/-- Interpolate on the set of distinct points. It has at most `t` elements. -/
private theorem interpolate (x : Vec t K) (f : K → K) :
    ∃ d : Vec t K, ∀ i, ∑ j, d j * x i ^ j.val = f (x i) := by
  classical
  let s := Finset.univ.image x
  let p := Lagrange.interpolate s id f
  have deg : p.degree < (t : WithBot ℕ) := by
    refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt f (Set.injOn_id (s : Set K))) ?_
    exact_mod_cast (show s.card ≤ t from Finset.card_image_le.trans_eq (by simp))
  have support : p.support ⊆ Finset.range t := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun ge =>
      (mem_support_iff.mp hi) ((degree_lt_iff_coeff_zero _ _).mp deg i ge))
  refine ⟨fun j => p.coeff j.val, fun i => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j * x i ^ j),
    ← Polynomial.sum_eq_of_subset (fun j a => a * x i ^ j) (fun _ => zero_mul _) support,
    ← eval_eq_sum]
  exact Lagrange.eval_interpolate_at_node f (Set.injOn_id (s : Set K))
    (Finset.mem_image_of_mem x (Finset.mem_univ i))

private theorem shift (offset : ℕ) (x : Vec t K) (hx : ∀ i, x i ≠ 0) (p : K → K) :
    ∃ d : Vec t K, ∀ r, opened offset x p r = opened offset x 0 (r + d) := by
  obtain ⟨d, hd⟩ := interpolate x (fun a => p a / a ^ offset)
  refine ⟨d, fun r => ?_⟩
  funext i
  simp only [opened, Pi.zero_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, hd]
  rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero _ (hx i)), zero_add, add_comm]

/-- All columns in a collection of trees, including the shared mask-query positions. -/
structure Queries (K : Type) (I : Type) (count : I → ℕ) where
  offset : I → ℕ
  point : ∀ i, Vec (count i) K

variable {I : Type} {count : I → ℕ}

abbrev Tape (K : Type) {I : Type} (count : I → ℕ) := ∀ i, Vec (count i) K

def Queries.Good (q : Queries K I count) : Prop := ∀ i j, q.point i j ≠ 0

def rows (q : Queries K I count) (p : I → K → K) : Tape K count → Tape K count :=
  Pi.map fun i => opened (q.offset i) (q.point i) (p i)

/-- Joint simulation over the base field for the first tree and over the extension for
all other trees. For OOD answers, `p` may include *all* the folded old randomness. -/
theorem simulate [Fintype K] [Fintype I] [DecidableEq I]
    {q : Queries K I count} (hq : q.Good) (p : I → K → K) (test : Tape K count → ℚ) :
    avg (fun r => test (rows q p r)) = avg (fun r => test (rows q 0 r)) := by
  choose d hd using fun i => shift (q.offset i) (q.point i) (hq i) (p i)
  have eq (r) : rows q p r = rows q 0 (r + d) := funext fun i => hd i (r i)
  simp only [eq]
  exact avg_equiv (Equiv.addRight d) (test ∘ rows q 0)

end LeanVM.ZeroKnowledge.Code
