module

public import Solidity.Sumcheck

@[expose] public section

/-!
# Shared WHIR statement weights

`rangeSumFrom` splits a consecutive run into aligned power-of-two blocks.
`interleavedWeight` uses a different order for the four low selector bits.
The cache entries are represented by the values stored at their indices.
-/

namespace Solidity.Weight

open LeanVMStatement LeanVMStatement.Verifier

/-- One more coordinate of a selector: the index's last bit picks its factor. -/
theorem eqAtIndex_succ (pt : List EF) (I d : Nat) :
    eqAtIndex pt I (d + 1) = eqAtIndex pt (I >>> 1) d *
      (if I % 2 = 1 then pt.getD d 0 else 1 - pt.getD d 0) := by
  have prod_snoc (xs : List EF) (x : EF) : prod (xs ++ [x]) = prod xs * x := by
    unfold prod
    rw [List.foldl_append]
    rfl
  unfold eqAtIndex
  rw [List.range_succ, List.map_append, List.map_singleton, prod_snoc]
  congr 1
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    show (if (I >>> (d + 1 - 1 - j)) % 2 = 1 then _ else _) =
      if ((I >>> 1) >>> (d - 1 - j)) % 2 = 1 then _ else _
    rw [← Nat.shiftRight_add, show 1 + (d - 1 - j) = d + 1 - 1 - j from by omega]
  · show (if (I >>> (d + 1 - 1 - d)) % 2 = 1 then _ else _) = _
    rw [show d + 1 - 1 - d = 0 from by omega, Nat.shiftRight_zero]

def selectors (first count : Nat) : List Nat := (List.range count).map (first + ·)

def interleaved (first : Nat) : List Nat :=
  (List.range 8).flatMap fun i => [first+i, first+8+i]

def factor (p square : EF) : EF := p * (square - 1) + 1

def suffix (point : List EF) (depth : Nat) (gamma : EF) : Nat → EF
  | 0 => 1
  | k+1 => suffix point depth gamma k *
      factor (point.getD (depth-(k+1)) 0) (gamma.pow (2^k))

def widthLog (first count k : Nat) : Nat :=
  if 2^(k+1) ≤ count ∧ first % 2^(k+1) = 0 then widthLog first count (k+1) else k
termination_by count - 2^k
decreasing_by
  have := Nat.two_pow_pos k
  rw [Nat.pow_succ] at *
  omega

def rangeSumFrom (point : List EF) (depth : Nat) (gamma : EF) (first count : Nat)
    (total power : EF) : EF × EF :=
  if count = 0 then (total, power) else
    let k := widthLog first count 0
    let width := 2^k
    let prefixWeight := eqAtIndex point (first >>> k) (depth-k)
    let weight := prefixWeight * suffix point depth gamma k
    rangeSumFrom point depth gamma (first + width) (count - width)
      (power * weight + total) (power * gamma.pow width)
termination_by count
decreasing_by
  have := Nat.two_pow_pos (widthLog first count 0)
  omega

def interleavedWeight (point : List EF) (depth first : Nat) (gamma : EF) : EF :=
  let initial := eqAtIndex point (first >>> 4) (depth-4)
  (List.range 4).foldl (fun acc i =>
    let exponent := if i = 0 then 0 else 4-i
    acc * factor (point.getD (depth-4+i) 0) (gamma.pow (2^exponent))) initial

def common (point : List EF) (s : SparseStatement) : EF :=
  let part := point.drop (point.length - s.point.length)
  if s.isNext then nextMle s.point part else eqPoly s.point part

def inner (point : List EF) (depth : Nat) (gamma power : EF) (xs : List Nat) : EF × EF :=
  let first := xs.headD 0
  let count := xs.length
  if count ≥ 4 && xs == selectors first count && first + count ≤ 2^depth then
    rangeSumFrom point depth gamma first count 0 power
  else
    let w := if first % 16 = 0 && depth ≥ 4 && xs == interleaved first then
        interleavedWeight point depth first gamma
      else Polynomial.horner (xs.map fun i => eqAtIndex point i depth) gamma
    (power * w, power * gamma.pow count)

def step (point : List EF) (gamma : EF) (acc : EF × EF) (s : SparseStatement) : EF × EF :=
  let depth := s.totalNumVariables - s.point.length
  let (w, power) := inner point depth gamma acc.2 (s.values.map Prod.fst)
  (w * common point s + acc.1, power)

def groupWeightShared (point : List EF) (gamma : EF) (group : List SparseStatement) : EF :=
  (group.foldl (step point gamma) (0,1)).1

end Solidity.Weight
