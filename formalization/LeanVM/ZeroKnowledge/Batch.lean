module

public import LeanVM.ZeroKnowledge.Replay

@[expose] public section

/-!
# Correctness of replaying the masked coefficients

Only the nonconstant coefficients are sent. Recovering the constant from the
running target spreads earlier masks over the remaining cube. Each round halves
the old offset and adds the value of its live mask times the remaining cube size.
-/

namespace LeanVM.ZeroKnowledge.Batch

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir Opening.Base

variable {n d : ℕ}

def value (r : Coins n d EF) (i : Fin n) (x : EF) : EF :=
  evalUnivariate (r.2 i :: List.ofFn (r.1 i)) x

private def rest (r : Coins (n+1) d EF) : Coins n d EF :=
  (fun i => r.1 i.succ, fun i => r.2 i.succ)

private theorem total_succ (r : Coins (n+1) d EF) :
    total r = 2 ^ n * (2 * r.2 0 + ∑ j, r.1 0 j) + 2 * total (rest r) := by
  unfold total rest
  rw [Fin.sum_univ_succ, Nat.add_sub_cancel, mul_add]
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_succ', mul_assoc]

private theorem eval_cons (a : EF) (v : Vec d EF) (x : EF) :
    evalUnivariate (a :: List.ofFn v) x = (∑ i, v i * x ^ i.val) * x + a := by
  rw [← eval_vec]
  rfl

private theorem step (eps target delta : EF) (p : Vec d EF) (r : Coins (n+1) d EF) (x : EF) :
    evalUnivariate (restore (eps * target + delta + total r)
      (List.ofFn fun j => eps * p j + 2 ^ n * r.1 0 j)) x =
    eps * evalUnivariate (restore target (List.ofFn p)) x +
      (delta / 2 + 2 ^ n * value r 0 x) + total (rest r) := by
  have h2 : (2 : EF) ≠ 0 := by simpa using two_pow_ne_zero_EF 1
  simp only [restore, value, eval_cons, sum_eq, List.sum_ofFn, total_succ, add_mul,
    mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp
  ring

/-- For arbitrary plain tails and a correction `delta` from previous batches. -/
theorem replay_masked (eps target delta : EF) (p : Tails n d EF) (r : Coins n d EF) (xs : Vec n EF) :
    (replay (eps * target + delta + total r) (rounds (sent ⟨0, eps, p⟩ r).1 xs)).2 =
      eps * (replay target (rounds p xs)).2 + (2 ^ n)⁻¹ * delta + ∑ i, value r i (xs i) := by
  induction n generalizing target delta with
  | zero => simp [rounds, total, replay]
  | succ n ih =>
    have h2 : (2 : EF) ≠ 0 := by simpa using two_pow_ne_zero_EF 1
    have hn := two_pow_ne_zero_EF n
    rw [rounds, rounds, List.ofFn_succ, List.ofFn_succ, replay, replay]
    simp only [sent, Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    rw [step, Fin.sum_univ_succ]
    have h := ih (evalUnivariate (restore target (List.ofFn (p 0))) (xs 0))
      (delta / 2 + 2 ^ n * value r 0 (xs 0)) (fun i => p i.succ) (rest r) (fun i => xs i.succ)
    simp only [rounds, sent, rest, Nat.sub_sub, Nat.add_comm 1] at h
    refine h.trans ?_
    rw [pow_succ]
    simp only [value]
    field_simp
    ring

open Polynomial

/-- The committed polynomials still to be used, including their high coefficients. -/
def Pending (ξ : List EF[X]) (rel : Relation) (low : List (List EF)) : Prop :=
  rel.masks.length ≤ ξ.length ∧
    List.Forall₂ (fun a p => ∃ high, p = ofCoeffs (a ++ high)) low (ξ.drop rel.masks.length)

def lows (r : Coins n 2 EF) : List (List EF) :=
  List.ofFn fun i => r.2 i :: List.ofFn (r.1 i)

private theorem sum_values (r : Coins n 2 EF) (xs : Vec n EF) {ξ : List EF[X]}
    {future : List (List EF)}
    (h : List.Forall₂ (fun a p => ∃ high, p = ofCoeffs (a ++ high)) (lows r ++ future) ξ) :
    mdot ξ ((List.ofFn xs).map (powers · zkWhirEll)) = ∑ i, value r i (xs i) := by
  induction n generalizing ξ with
  | zero => simp [mdot_nil_right]
  | succ n ih =>
    rw [lows, List.ofFn_succ, List.cons_append] at h
    obtain ⟨_, tail, ⟨high, rfl⟩, ht, rfl⟩ := List.forall₂_cons_left_iff.mp h
    rw [List.ofFn_succ (f := xs), List.map_cons, mdot, Fin.sum_univ_succ,
      ih (rest r) (fun i => xs i.succ) (ξ := tail) ht]
    congr 1
    simp only [zkWhirEll, pdot_powers, coeff_ofCoeffs, value, List.ofFn_succ, List.ofFn_zero,
      List.cons_append, List.nil_append, evalUnivariate, List.foldr_cons, List.foldr_nil]
    change r.2 0 + r.1 0 0 * xs 0 + r.1 0 (Fin.succ 0) * xs 0 ^ 2 = _
    ring

/-- The table side of the relation. -/
def tableSum (m : ℕ) (terms : List Term) (ch T : List EF) : EF :=
  cubeSum m fun y => tW terms (ch ++ y) * evalMultilinearByEvals T y

/-- Only the ordinary inner product sumcheck, without any masking terms. -/
def Ordinary (m k : ℕ) (rel : Relation) (T T' : List EF) (p : Tails k 2 EF)
    (xs : Vec k EF) : Prop :=
  (replay (tableSum m rel.terms rel.challenges T) (rounds p xs)).2 =
    tableSum (m - k) rel.terms (rel.challenges ++ List.ofFn xs) T'

/-- The masked batch preserves the verifier's relation whenever the ordinary batch
takes the table inner product to its folded value. -/
theorem advance {m : ℕ} {rel : Relation} {T T' : List EF} {ξ : List EF[X]}
    {p : Tails n 2 EF} (r : Coins n 2 EF) (eps : EF) (xs : Vec n EF)
    {future : List (List EF)} (hp : Pending ξ rel (lows r ++ future))
    (hrel : RelAt m rel T ξ) (h : Ordinary m n rel T T' p xs) :
    let out := finish rel eps xs (sent ⟨0, eps, p⟩ r)
    RelAt (m - n) out T' ξ ∧ Pending ξ out future := by
  change tableSum m rel.terms rel.challenges T + mdot ξ rel.masks = rel.target at hrel
  obtain ⟨hlen, hmask⟩ := hp
  constructor
  · unfold RelAt finish batchRel
    simp only [sent, mul_zero, zero_add, tW_scale, mul_assoc, cubeSum_mul_left]
    rw [mdot_append _ _ _ (by simpa using hlen), List.length_map, mdot_scale, scale_eq,
      sum_values r xs hmask, ← hrel, mul_add]
    have he := replay_masked eps (tableSum m rel.terms rel.challenges T)
      (eps * mdot ξ rel.masks) p r xs
    simp only [sent] at he
    rw [he]
    unfold Ordinary at h
    rw [h]
    unfold tableSum
    ring
  · have hl := hmask.length_eq
    simp only [List.length_append, lows, List.length_ofFn, List.length_drop] at hl
    simp only [Pending, finish, batchRel, List.length_append, List.length_map, List.length_ofFn]
    refine ⟨by omega, ?_⟩
    have hh := List.forall₂_drop n hmask
    simpa only [List.drop_drop, List.drop_append_of_le_length
      (show n ≤ (lows r).length by simp [lows]),
      List.drop_eq_nil_of_le (show (lows r).length ≤ n by simp [lows]), List.nil_append] using hh

end LeanVM.ZeroKnowledge.Batch
