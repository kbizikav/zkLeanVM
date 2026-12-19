module

public import ZkSolidity.Weights
public import ZkSolidity.SumcheckProof
import ZkLeanVM.Whir.Uni

@[expose] public section

namespace ZkSolidity.Weight

open ZkStatement ZkStatement.Verifier
open ZkLeanVM (EF_pow_eq)
open ZkLeanVM.Whir (evalUnivariate_append)

private def series (pt : List EF) (depth first count : Nat) (g : EF) : EF :=
  evalUnivariate ((selectors first count).map fun i => eqAtIndex pt i depth) g

private theorem add_count (pt : List EF) (d i a b : Nat) (g : EF) :
    series pt d i (a+b) g = series pt d i a g + g^a * series pt d (i+a) b g := by
  simp [series, selectors, List.range_add, evalUnivariate_append, Function.comp_def, Nat.add_assoc]

private theorem even (pt : List EF) (i d : Nat) :
    eqAtIndex pt (2*i) (d+1) = eqAtIndex pt i d * (1 - pt.getD d 0) := by
  rw [eqAtIndex_succ, Nat.shiftRight_eq_div_pow, show 2*i/2^1 = i by omega,
    ite_eq_right (by omega)]

private theorem odd (pt : List EF) (i d : Nat) :
    eqAtIndex pt (2*i+1) (d+1) = eqAtIndex pt i d * pt.getD d 0 := by
  rw [eqAtIndex_succ, Nat.shiftRight_eq_div_pow, show (2*i+1)/2^1 = i by omega,
    ite_eq_left (by omega)]

/-- An aligned block evaluates all possible low bits of the selector.
The cached suffix is precisely their geometric-weighted sum. -/
private theorem aligned (pt : List EF) (d : Nat) (g : EF) (k : Nat) (hk : k ≤ d) (i : Nat) :
    series pt d (i * 2^k) (2^k) g =
      eqAtIndex pt i (d-k) * suffix pt d g k := by
  induction k generalizing i with
  | zero => simp [series, selectors, suffix, evalUnivariate]
  | succ k ih =>
    have le : k ≤ d := by omega
    have depth : d-k = d-(k+1)+1 := by omega
    rw [show i * 2^(k+1) = 2*i * 2^k by ring, pow_succ, Nat.mul_two, add_count,
      show 2*i * 2^k + 2^k = (2*i+1) * 2^k by ring, ih le, ih le, depth, even, odd,
      suffix, factor, EF_pow_eq]
    ring

private theorem width_ok {i n k : Nat} (size : 2^k ≤ n) (start : i % 2^k = 0) :
    2^widthLog i n k ≤ n ∧ i % 2^widthLog i n k = 0 := by
  induction k using widthLog.induct i n with
  | case1 k choose ih =>
    rw [widthLog, ite_eq_left choose]
    exact ih choose.1 choose.2
  | case2 k stop =>
    rw [widthLog, ite_eq_right stop]
    exact ⟨size, start⟩

private theorem range_eq (pt : List EF) (d : Nat) (g : EF) (i n : Nat) (a p : EF)
    (bound : i+n ≤ 2^d) :
    rangeSumFrom pt d g i n a p = (p * series pt d i n g + a, p * g^n) := by
  induction n using Nat.strong_induction_on generalizing i a p with
  | ind n ih =>
    rw [rangeSumFrom]
    split
    · subst n
      simp [series, selectors, evalUnivariate]
    · rename_i nz
      let k := widthLog i n 0
      obtain ⟨le, div⟩ : 2^k ≤ n ∧ i % 2^k = 0 :=
        width_ok (by simp; omega) (by rw [pow_zero, Nat.mod_one])
      have pos : 0 < 2^k := Nat.two_pow_pos _
      have depth : k ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      have block := aligned pt d g k depth (i / 2^k)
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero div)] at block
      have split := add_count pt d i (2^k) (n-2^k) g
      have power := pow_add g (2^k) (n-2^k)
      rw [Nat.add_sub_of_le le] at split power
      rw [ih _ (show n-2^k < n by omega) (i + 2^k) _ _ (by omega),
        Nat.shiftRight_eq_div_pow, ← block, EF_pow_eq, split, power]
      congr 1 <;> ring

private theorem alternate (a b : Nat → EF) (is : List Nat) (g : EF) :
    evalUnivariate (is.flatMap fun i => [a i, b i]) g =
      evalUnivariate (is.map a) (g*g) + g * evalUnivariate (is.map b) (g*g) := by
  induction is with
  | nil => simp [evalUnivariate]
  | cons i is ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      evalUnivariate, List.foldr_cons] at ih ⊢
    rw [ih]
    ring

private theorem interleaved_eq (pt : List EF) (g : EF) (d first : Nat) (depth : 4 ≤ d)
    (align : first % 16 = 0) :
    interleavedWeight pt d first g =
      evalUnivariate ((interleaved first).map fun i => eqAtIndex pt i d) g := by
  let q := first / 16
  have split : first = 2*q * 2^3 := by dsimp [q]; omega
  have a := aligned pt d (g*g) 3 (by omega) (2*q)
  have b := aligned pt d (g*g) 3 (by omega) (2*q+1)
  rw [← split, show d-3 = d-4+1 by omega, even] at a
  rw [show (2*q+1)*2^3 = first+8 by omega, show d-3 = d-4+1 by omega, odd] at b
  have eq : evalUnivariate ((interleaved first).map fun i => eqAtIndex pt i d) g =
      series pt d first 8 (g*g) + g * series pt d (first+8) 8 (g*g) := by
    simp only [interleaved, series, selectors, List.map_flatMap, List.map_cons, List.map_nil,
      List.map_map, Function.comp_def]
    exact alternate (fun i => eqAtIndex pt (first+i) d) (fun i => eqAtIndex pt (first+8+i) d) _ g
  rw [show (2 : Nat)^3 = 8 by rfl] at a b
  rw [eq, a, b]
  simp only [interleavedWeight, show List.range 4 = [0,1,2,3] by rfl,
    show first >>> 4 = q by rw [Nat.shiftRight_eq_div_pow], List.foldl_cons, List.foldl_nil,
    Nat.reduceSub, Nat.reduceAdd, Nat.add_zero, Nat.succ_ne_zero, ↓reduceIte,
    suffix, EF_pow_eq, show d-1 = d-4+3 by omega, show d-2 = d-4+2 by omega,
    show d-3 = d-4+1 by omega]
  simp only [Nat.reducePow, pow_one]
  rw [show factor (pt.getD (d-4) 0) g = pt.getD (d-4) 0 * (g - 1) + 1 by rfl]
  ring_nf

private theorem inner_eq (pt : List EF) (d : Nat) (g power : EF) (xs : List Nat) :
    inner pt d g power xs =
      (power * evalUnivariate (xs.map fun i => eqAtIndex pt i d) g, power * g^xs.length) := by
  unfold inner
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [range_eq _ _ _ _ _ _ _ h.2, series, ← h.1.2, add_zero]
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rw [interleaved_eq _ _ _ _ h.1.2 h.1.1, ← h.2, EF_pow_eq]
    · rw [Polynomial.horner_eq, EF_pow_eq]

private theorem scale_terms (xs : List EF) (g c : EF) :
    evalUnivariate (xs.map (· * c)) g = evalUnivariate xs g * c := by
  induction xs with
  | nil => simp [evalUnivariate]
  | cons x xs ih =>
    simp only [List.map_cons, evalUnivariate, List.foldr_cons] at ih ⊢
    rw [ih]
    ring

def terms (pt : List EF) (s : SparseStatement) : List EF :=
  s.values.map fun v =>
    eqAtIndex pt v.1 (s.totalNumVariables - s.point.length) * common pt s

theorem group_eq (pt : List EF) (g : EF) (group : List SparseStatement) :
    groupWeightShared pt g group = Polynomial.horner (group.flatMap (terms pt)) g := by
  have fold (a p : EF) : (group.foldl (step pt g) (a,p)).1 =
      p * evalUnivariate (group.flatMap (terms pt)) g + a := by
    induction group generalizing a p with
    | nil => simp [evalUnivariate]
    | cons s xs ih =>
      have expansion : terms pt s =
          ((s.values.map Prod.fst).map fun i => eqAtIndex pt i (s.totalNumVariables - s.point.length)).map
            (· * common pt s) := by simp [terms, Function.comp_def]
      rw [List.foldl_cons, step, inner_eq, ih, List.flatMap_cons, evalUnivariate_append,
        expansion, scale_terms]
      simp only [List.length_map]
      ring
  rw [groupWeightShared, fold, one_mul, add_zero, Polynomial.horner_eq]

end ZkSolidity.Weight
