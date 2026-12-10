module

public import ZkGuest.Chain
public import ZkLeanVM.Poly

@[expose] public section

/-!
# The guest's sumcheck rounds

A round as the recursive verifier runs it (`sumcheck_verify_reversed_helper_const`, whir.py):
the round's polynomial is read from the transcript by its coefficients, its values at zero and
one sum to the target (a dot product with the ones `main` lays down, plus the first
coefficient), the challenge is the rate of the state after it, and the next target is the
polynomial at the challenge, by Horner's rule (`Round`, `round_of`). The compiler unrolls the
rounds: a function by count (`Rounds`).
-/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable (permute : List F → List F) (m : Memory)

/-- The guest's ones (`REPEATED_ONES_PTR`): 32 cells from `37`, which `main` lays down. -/
def Ones : Prop := ∀ i < 32, cell m (37 + natToF i) = 1

/-- A dot product with the ones is a sum. -/
theorem extVal_ones (h : Ones m) (c : F) : ∀ (n i : ℕ), i + n ≤ 32 →
    extVal m .dotProduct true 37 c i n
      = ((List.range n).map fun j => ef m (c + natToF (5 * (i + j)))).sum
  | 0, _, _ => rfl
  | 1, i, hi => by
    simp only [extVal, ExtensionOp.term, extA, ↓reduceIte, h i (by omega), ofBase_one, one_mul,
      List.range_one, List.map_cons, List.map_nil, List.sum_singleton, Nat.add_zero]
  | n + 2, i, hi => by
    have e : extVal m .dotProduct true 37 c i (n + 2)
        = ExtensionOp.term .dotProduct (extA m true 37 i) (ef m (c + natToF (5 * i)))
          + extVal m .dotProduct true 37 c (i + 1) (n + 1) := rfl
    have t : ExtensionOp.term .dotProduct (extA m true 37 i) (ef m (c + natToF (5 * i)))
        = ef m (c + natToF (5 * (i + 0))) := by
      simp only [ExtensionOp.term, extA, ↓reduceIte, h i (by omega), ofBase_one, one_mul,
        Nat.add_zero]
    rw [e, t, extVal_ones h c (n + 1) (i + 1) (by omega), List.range_succ_eq_map (n := n + 1),
      List.map_cons, List.sum_cons, List.map_map]
    congr 2
    exact List.map_congr_left fun j _ => by
      rw [Function.comp_apply, show i + 1 + j = i + (j + 1) by omega]

/-- **Horner's rule as the guest runs it**, on the coefficients at `c`, five cells each: from
the value at `acc`, for each of the `j` coefficients left, the highest first, a product with
`x` at some address and its sum with the coefficient at another; `out` is the last. -/
def HornerAt (x : EF) (c : F) : ℕ → F → F → Prop
  | 0, acc, out => acc = out
  | j + 1, acc, out => ∃ a b, ef m a = ef m acc * x
      ∧ ef m b = ef m a + ef m (c + natToF (5 * j)) ∧ HornerAt x c j b out

theorem HornerAt.zero {x : EF} {c out : F} : HornerAt m x c 0 out out := rfl

theorem HornerAt.succ {x : EF} {c acc out a b : F} {j : ℕ} (h1 : ef m a = ef m acc * x)
    (h2 : ef m b = ef m a + ef m (c + natToF (5 * j))) (h : HornerAt m x c j b out) :
    HornerAt m x c (j + 1) acc out := ⟨a, b, h1, h2, h⟩

theorem HornerAt.eval {x : EF} {c : F} : ∀ {j : ℕ} {acc out : F}, HornerAt m x c j acc out →
    ef m out = ((List.range j).reverse.map fun i => ef m (c + natToF (5 * i))).foldl
      (fun a e => a * x + e) (ef m acc)
  | 0, _, _, h => by
    rw [← h]
    rfl
  | j + 1, acc, out, ⟨a, b, h1, h2, h⟩ => by
    rw [HornerAt.eval h, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.foldl_cons, h2, h1]

/-- The polynomial of `deg + 1` coefficients at `c`, by Horner's rule from the highest. -/
theorem evalUnivariate_efs (c : F) (deg : ℕ) (x : EF) :
    evalUnivariate (efs m c (deg + 1)) x
      = ((List.range deg).reverse.map fun i => ef m (c + natToF (5 * i))).foldl
        (fun a e => a * x + e) (ef m (c + natToF (5 * deg))) := by
  unfold evalUnivariate efs
  rw [← List.foldl_reverse, ← List.map_reverse, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons, List.foldl_cons, zero_mul,
    zero_add]

/-- **A round of sumcheck** as the guest checks it: `deg + 1` coefficients read from the
transcript at `tp`, in chunks, what pads the last being zero; the polynomial's values at zero
and one sum to the target at `target`; the challenge, copied at `r`, is the rate of the state
after them, at `new`; and the polynomial at the challenge is at `target'`. -/
def Round (deg : ℕ) (fs target new target' r : F) : Prop :=
  ∃ tp, Received permute m ((5 * (deg + 1) + 7) / 8) fs new tp
    ∧ (∀ i, 5 * (deg + 1) ≤ i → i < 8 * ((5 * (deg + 1) + 7) / 8) → cell m (tp + natToF i) = 0)
    ∧ (efs m tp (deg + 1)).headD 0 + Verifier.sum (efs m tp (deg + 1)) = ef m target
    ∧ ef m target' = evalUnivariate (efs m tp (deg + 1)) (ef m (new + 8))
    ∧ ef m r = ef m (new + 8)

/-- A round, from what its instructions say. -/
theorem round_of {deg k : ℕ} {fs T new T' R S c : F} (hones : Ones m) (h32 : ef m 32 = 1)
    (hdeg : deg < 32) (hr : Received permute m k fs new c) (hk : k = (5 * (deg + 1) + 7) / 8)
    (hz : ∀ i, 5 * (deg + 1) ≤ i → i < 8 * k → cell m (c + natToF i) = 0)
    (hsum : ef m S = extVal m .dotProduct true 37 c 0 (deg + 1))
    (hadd : ef m T = ef m S + ef m c)
    (hh : HornerAt m (ef m (new + 8)) c deg (c + natToF (5 * deg)) T')
    (hcopy : ef m R = ef m (new + 8) * ef m 32) : Round permute m deg fs T new T' R := by
  subst hk
  have hhead : (efs m c (deg + 1)).headD 0 = ef m c := by
    simp [efs, List.range_succ_eq_map, natToF_zero]
  refine ⟨c, hr, hz, ?_, ?_, by rw [hcopy, h32, mul_one]⟩
  · rw [hadd, hsum, extVal_ones m hones c (deg + 1) 0 (by omega), sum_eq, hhead, add_comm]
    simp only [efs, Nat.zero_add]
  · rw [HornerAt.eval m hh, evalUnivariate_efs]

/-- **The rounds of a sumcheck**, as the guest unrolls them: the challenges are written at
`ch` from the last round's up, and with no round nothing changes. -/
def Rounds (deg : ℕ) : ℕ → F → F → F → F → F → Prop
  | 0, fs, target, new, target', _ => new = fs ∧ target' = target
  | k + 1, fs, target, new, target', ch => ∃ mid tmid,
      Round permute m deg fs target mid tmid (ch + natToF (5 * k))
        ∧ Rounds deg k mid tmid new target' ch

end ZkGuest
