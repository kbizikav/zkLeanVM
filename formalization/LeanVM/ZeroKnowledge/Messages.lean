module

public import LeanVM.ZeroKnowledge.PadRank
public import LeanVM.Whir.ZkRel

@[expose] public section

/-!
# The field messages of the masked protocols

A view is grouped by source of randomness. Wire ordering and deriving the running
sumcheck claims from these values and the verifier coins are public computations.
-/

namespace LeanVM.ZeroKnowledge

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs

abbrev Vec (n : ℕ) (A : Type) := Fin n → A

/-- Linear claims in `ZkProver::seal`. -/
theorem seal_uniform {n : ℕ} (values : Vec n EF) : Uniform (fun pads => values + pads) :=
  uniform_equiv (Equiv.addLeft values)

namespace Line

abbrev Coins (n d : ℕ) (A : Type) := Vec n A × Vec d A

/-- Any coefficients computed from the private values and the direction are allowed. -/
structure Input (n d : ℕ) where
  values : Vec n EF
  coeffs : Vec n EF → Vec d EF

variable {n d : ℕ}

/-- `ZkProver::line` sends the sealed coefficients first, then the point. -/
def sent (v : Input n d) (t : EF) (r : Coins n d EF) : Coins n d EF :=
  ((fun i => v.values i + t * r.1 i), v.coeffs r.1 + r.2)

/-- Joint law of the point and the coefficients, for each fixed nonzero challenge. -/
theorem uniform (v : Input n d) {t : EF} (ht : t ≠ 0) : Uniform (sent v t) := by
  have point : Uniform (fun m : Vec n EF => fun i => v.values i + t * m i) :=
    uniform_equiv (Equiv.piCongrRight fun i : Fin n =>
      (Equiv.mulLeft₀ t ht).trans (Equiv.addLeft (v.values i)))
  exact point.pair (g := fun m c => v.coeffs m + c) fun m => seal_uniform _

end Line

namespace Batch

/-- `tails i` stores the nonconstant coefficients, in increasing order. -/
abbrev Tails (n d : ℕ) (A : Type) := Vec n (Vec d A)
abbrev Coins (n d : ℕ) (A : Type) := Tails n d A × Vec n A
abbrev View (n d : ℕ) := Tails n d EF × EF

structure Input (n d : ℕ) where
  claim : EF
  eps : EF
  plain : Tails n d EF

variable {n d : ℕ}

/-- Sum of the mask polynomials over the Boolean cube. -/
def total (r : Coins n d EF) : EF :=
  2 ^ (n - 1) * ∑ i, (2 * r.2 i + ∑ j, r.1 i j)

/-- `add_sumcheck_polynomial` transmits all coefficients except the constant.
For WHIR's `sumcheck_batch` the transmitted initial scalar is just the mask sum
(set `claim = 0`). The contribution from earlier masks affects only constants. -/
def sent (v : Input n d) (r : Coins n d EF) : View n d :=
  (fun i j => v.eps * v.plain i j + 2 ^ (n - 1 - i.val) * r.1 i j,
   v.eps * v.claim + total r)

private theorem two_ne : (2 : EF) ≠ 0 := by simpa using Whir.two_pow_ne_zero_EF 1

private theorem heads_uniform (hn : 0 < n) : Uniform (fun r : Vec n EF => ∑ i, r i) := by
  apply uniform_of_surjective
  · intro a b
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  · intro x
    exact ⟨fun i => if i = ⟨0, hn⟩ then x else 0, by simp⟩

/-- The initial scalar and every transmitted coefficient are jointly uniform.
The constants of the masks supply one independent scalar even after fixing every tail. -/
theorem uniform (hn : 0 < n) (v : Input n d) : Uniform (sent v) := by
  have h2 := two_ne
  have tails : Uniform (fun r : Tails n d EF => fun i j =>
      v.eps * v.plain i j + 2 ^ (n - 1 - i.val) * r i j) :=
    uniform_equiv (Equiv.piCongrRight fun i : Fin n => Equiv.piCongrRight fun j : Fin d =>
      (Equiv.mulLeft₀ _ (pow_ne_zero (n - 1 - i.val) h2)).trans (Equiv.addLeft (v.eps * v.plain i j)))
  refine tails.pair (g := fun r h => v.eps * v.claim + total (r,h)) fun r => ?_
  let e := (Equiv.mulLeft₀ 2 h2).trans ((Equiv.addRight (∑ i, ∑ j, r i j)).trans
    ((Equiv.mulLeft₀ _ (pow_ne_zero (n - 1) h2)).trans (Equiv.addLeft (v.eps * v.claim))))
  simp only [total, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (uniform_equiv e).comp (heads_uniform hn)

/-- The field relation checked by the Lean verifier determines the omitted coefficient. -/
theorem recover {c target : EF} {rest : List EF}
    (h : c + Verifier.sum (c :: rest) = target) : (target - Verifier.sum rest) / 2 = c := by
  rw [← h, sum_eq, sum_eq, List.sum_cons, div_eq_iff two_ne]
  ring

private theorem sum_indices (k : ℕ) (f : ℕ → EF) :
    ((List.range k).map f).sum = ∑ i : Fin k, f i.val := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-- The sum used in the experiment agrees with the verifier on a flat ledger,
including the constant at the start of each block of `d + 1` pads. -/
theorem total_eq_maskSum (pad : ℕ → EF) (first n d : ℕ) :
    total (n := n) (d := d)
      (fun i j => pad (first + (i.val * (d + 1) + j.val.succ)),
       fun i => pad (first + (i.val * (d + 1) + 0))) =
      padEval pad (maskSum first n d) := by
  simp only [maskSum, padEval, List.map_map, Function.comp_def, zero_add, ofBase_two, EF_pow_eq]
  rw [sum_range_blocks _ (d + 1), sum_indices]
  unfold total
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_indices, Fin.sum_univ_succ]
  simp only [Nat.mul_add_mod_self_right, Fin.val_zero, Fin.val_succ, Nat.zero_mod, ↓reduceIte]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt), ite_eq_right (Nat.succ_ne_zero _)]

end Batch
end LeanVM.ZeroKnowledge
