module

public import LeanVMStatement.Field

@[expose] public section

/-!
# Multilinear polynomials, as the verifier evaluates them

The evaluations the verifier computes itself, as the Python reference has them
(`leanvm/crates/lean_prover/python-verifier/verifier.py`). A point's first coordinate is the most
significant bit of an index.
-/

namespace LeanVMStatement.Verifier

/-- The least `k` with `x ≤ 2^k`. -/
def log2Ceil (x : Nat) : Nat := if x ≤ 1 then 0 else Nat.log2 (x - 1) + 1

/-- The last `n` elements. -/
def lastN (xs : List EF) (n : Nat) : List EF := xs.drop (xs.length - n)

def sum (xs : List EF) : EF := xs.foldl (· + ·) 0

/-- `start, start · x, ..., start · x^(n-1)`. -/
def geometric (start x : EF) : Nat → List EF
  | 0 => []
  | n + 1 => start :: geometric (start * x) x n

def prod (xs : List EF) : EF := xs.foldl (· * ·) 1

/-- `x, x^2, x^4, ..., x^(2^(n-1))`. -/
def expandFromUnivariate (x : EF) : Nat → List EF
  | 0 => []
  | n + 1 => x :: expandFromUnivariate (x * x) n

/-- `1, x, x^2, ..., x^(n-1)`. -/
def powers (x : EF) (n : Nat) : List EF :=
  (List.range n).map x.pow

/-- `eq(a, b)`, the product of the `a_i b_i + (1 - a_i)(1 - b_i)`. -/
def eqPoly (a b : List EF) : EF :=
  prod (List.zipWith (fun x y => x * y + (1 - x) * (1 - y)) a b)

/-- `eq(point, bits of idx)` on `n` coordinates, the index's most significant bit first. -/
def eqAtIndex (point : List EF) (idx n : Nat) : EF :=
  prod ((List.range n).map fun j =>
    let p := point.getD j 0
    if (idx >>> (n - 1 - j)) % 2 = 1 then p else 1 - p)

def dotProduct (a b : List EF) : EF := sum (List.zipWith (· * ·) a b)

/-- The multilinear extension, at `(x, y)`, of "`y` is the index after `x`", the last index
being its own successor. -/
def nextMle (x y : List EF) : EF :=
  let (s, _) := (List.zip x y).foldl
    (fun (acc : EF × EF) (xy : EF × EF) =>
      let (s, eqPrefix) := acc
      let (xi, yi) := xy
      (xi * (1 - yi) * s + eqPrefix * (1 - xi) * yi, eqPrefix * (xi * yi + (1 - xi) * (1 - yi))))
    (0, 1)
  s + prod (x ++ y)

/-- One variable of an evaluation table bound to `r`: the last one, pairs being neighbours. -/
def foldPairs (r : EF) : List EF → List EF
  | a :: b :: rest => (a + (b - a) * r) :: foldPairs r rest
  | _ => []

/-- The first layer on a compiled Lift folds over a million pairs. -/
def foldPairsTR.go (r : EF) : List EF → List EF → List EF
  | a :: b :: rest, acc => go r rest ((a + (b - a) * r) :: acc)
  | _, acc => acc.reverse

def foldPairsTR (r : EF) (xs : List EF) : List EF := foldPairsTR.go r xs []

@[csimp] theorem foldPairs_eq_foldPairsTR : foldPairs = foldPairsTR := by
  funext r xs
  suffices ∀ acc, foldPairsTR.go r xs acc = acc.reverse ++ foldPairs r xs from (this []).symm
  induction xs using foldPairs.induct with
  | case1 a b rest ih =>
    intro acc
    rw [foldPairsTR.go, ih, List.reverse_cons, List.append_assoc, List.singleton_append, foldPairs]
  | case2 xs h =>
    intro acc
    rw [foldPairsTR.go, foldPairs, List.append_nil]
    all_goals exact h

/-- The multilinear polynomial with evaluation table `evals`, at `point` (`2^|point|` values). -/
def evalMultilinearByEvals (evals point : List EF) : EF :=
  (point.reverse.foldl (fun cur r => foldPairs r cur) evals).headD 0

/-- The multilinear polynomial with coefficients `coeffs`, at `point`. -/
def evalMultilinearByCoeffs (coeffs : List EF) : List EF → EF
  | [] => coeffs.headD 0
  | p :: rest =>
    let half := coeffs.length / 2
    evalMultilinearByCoeffs (coeffs.take half) rest
      + evalMultilinearByCoeffs (coeffs.drop half) rest * p

/-- The univariate polynomial with coefficients `coeffs`, the constant first, at `x`. -/
def evalUnivariate (coeffs : List EF) (x : EF) : EF :=
  coeffs.foldr (fun c acc => acc * x + c) 0

/-- The multilinear extension of `i ↦ i`, at `point`. -/
def mleOfIndex (point : List EF) : EF :=
  let n := point.length
  sum ((List.range n).map fun i => point.getD i 0 * EF.ofBase (natToF (2 ^ (n - 1 - i))))

/-- The multilinear extension of `nZeros` zeros then ones, at `point` (`nZeros ≤ 2^|point|`). -/
def mleOfZerosThenOnes (nZeros : Nat) : List EF → EF
  | [] => if nZeros = 0 then 1 else 0
  | p :: tail =>
    let half := 2 ^ tail.length
    if nZeros = 0 then 1
    else if 2 * half ≤ nZeros then 0
    else if nZeros < half then (1 - p) * mleOfZerosThenOnes nZeros tail + p
    else p * mleOfZerosThenOnes (nZeros - half) tail

/-- The table of `eq(point, ·)`. -/
def evalEq (point : List EF) : List EF :=
  point.foldl (fun out p => out.flatMap fun v => [v * (1 - p), v * p]) [1]

end LeanVMStatement.Verifier
