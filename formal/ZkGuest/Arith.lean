module

public import ZkGuest.Sumcheck

@[expose] public section

/-!
# The guest's arithmetic leaves

What the recursive verifier's small unrolled functions (utils.py) leave in the memory:
`powers_const` (`Powers`), `expand_from_univariate_base_const` (`Squares`) and
`expand_from_univariate_ext_const` (`SquaresE`). Each with the lemma a compiled member's facts
give it by: they are of the cells at `res + natToF k`, as the frame's addresses normalise.
-/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable (m : Memory)

/-- `powers_const(alpha, n)`: the first `n` powers of the extension element at `alpha`, at
`res`. -/
def Powers (n : ℕ) (alpha res : F) : Prop :=
  ∀ i < n, ef m (res + natToF (5 * i)) = ef m alpha ^ i

theorem powers_of {n : ℕ} {alpha res : F} (h32 : ef m 32 = 1)
    (h0 : ef m (res + natToF (5 * 0)) = ef m 32 * ef m 32)
    (h1 : 2 ≤ n → ef m (res + natToF (5 * 1)) = ef m alpha * ef m 32)
    (h : ∀ i, 1 ≤ i → i + 1 < n → ef m (res + natToF (5 * (i + 1)))
      = ef m (res + natToF (5 * i)) * ef m (res + natToF (5 * 1))) : Powers m n alpha res := by
  intro i
  induction i with
  | zero => intro _; rw [h0, h32, mul_one, pow_zero]
  | succ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [h1 (by omega), h32, mul_one, pow_one]
    · rw [h i hpos hi, ih (by omega), h1 (by omega), h32, mul_one, pow_succ]

/-- `expand_from_univariate_base_const(alpha, n)`: `alpha`, a base field element, squared
again and again, `n` cells at `res`. -/
def Squares (n : ℕ) (alpha res : F) : Prop :=
  ∀ i < n, cell m (res + natToF i) = alpha ^ 2 ^ i

theorem squares_of {n : ℕ} {alpha res : F} (h0 : cell m (res + natToF 0) = alpha)
    (h : ∀ i, i + 1 < n → cell m (res + natToF (i + 1))
      = cell m (res + natToF i) * cell m (res + natToF i)) : Squares m n alpha res := by
  intro i
  induction i with
  | zero => intro _; rw [h0, pow_zero, pow_one]
  | succ i ih => intro hi; rw [h i hi, ih (by omega), pow_succ 2 i, pow_mul, pow_two]

/-- `expand_from_univariate_ext_const(alpha, n)`: the extension element at `alpha` squared
again and again, `n` elements at `res`. -/
def SquaresE (n : ℕ) (alpha res : F) : Prop :=
  ∀ i < n, ef m (res + natToF (5 * i)) = ef m alpha ^ 2 ^ i

theorem squaresE_of {n : ℕ} {alpha res : F} (h32 : ef m 32 = 1)
    (h0 : ef m (res + natToF (5 * 0)) = ef m alpha * ef m 32)
    (h : ∀ i, i + 1 < n → ef m (res + natToF (5 * (i + 1)))
      = ef m (res + natToF (5 * i)) * ef m (res + natToF (5 * i))) : SquaresE m n alpha res := by
  intro i
  induction i with
  | zero => intro _; rw [h0, h32, mul_one, pow_zero, pow_one]
  | succ i ih => intro hi; rw [h i hi, ih (by omega), pow_succ 2 i, pow_mul, pow_two]

/-! ## The table of `eq(point, ·)` -/

/-- The table of `eq(point, ·)` as the guest builds it (`compute_eq_mle_extension`): from the
last coordinate, each one more halving the weight of the index it is the bit of. -/
def eqTable : List EF → List EF
  | [] => [1]
  | p :: ps => (eqTable ps).map (fun e => e * (1 - p)) ++ (eqTable ps).map (fun e => e * p)

/-- `compute_eq_mle_extension(point, n)`: the table of the `n` coordinates at `point`, at
`res`. -/
def EqTable (n : ℕ) (point res : F) : Prop := efs m res (2 ^ n) = eqTable (efs m point n)

theorem eq_level_zero {a : F} (h32 : ef m 32 = 1)
    (h : ef m (a + natToF (5 * 0)) = ef m 32 * ef m 32) : efs m a 1 = eqTable [] := by
  rw [h32, mul_one] at h
  show [ef m (a + natToF (5 * 0))] = [1]
  rw [h]

/-- One more coordinate: the table so far is at `old`, and at `new` each entry times `p` is
written above what it leaves of the entry. -/
theorem eq_level {old new : F} {k : ℕ} {ps : List EF} (p : EF) (h : efs m old k = eqTable ps)
    (hmul : ∀ i < k, ef m (new + natToF (5 * (k + i))) = p * ef m (old + natToF (5 * i)))
    (hadd : ∀ i < k, ef m (old + natToF (5 * i))
      = ef m (new + natToF (5 * (k + i))) + ef m (new + natToF (5 * i))) :
    efs m new (k + k) = eqTable (p :: ps) := by
  have lo : ∀ i < k, ef m (new + natToF (5 * i)) = ef m (old + natToF (5 * i)) * (1 - p) :=
    fun i hi => by linear_combination -(hadd i hi) - hmul i hi
  unfold efs at h ⊢
  rw [eqTable, ← h, List.range_add, List.map_append, List.map_map, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left fun i hi => lo i (List.mem_range.mp hi)
  · exact List.map_congr_left fun i hi => by
      show ef m (new + natToF (5 * (k + i))) = ef m (old + natToF (5 * i)) * p
      rw [hmul i (List.mem_range.mp hi), mul_comm]

/-! ## The successor's multilinear extension -/

/-- An `eq` over the ones `main` lays down is a product. -/
theorem extVal_ones_eq (h : Ones m) (c : F) : ∀ (n i : ℕ), i + n ≤ 32 → 0 < n →
    extVal m .eq true 37 c i n = ((List.range n).map fun j => ef m (c + natToF (5 * (i + j)))).prod
  | 0, _, _, h0 => absurd h0 (lt_irrefl 0)
  | 1, i, hi, _ => by
    simp only [extVal, ExtensionOp.term, extA, ↓reduceIte, h i (by omega), ofBase_one,
      List.range_one, List.map_cons, List.map_nil, List.prod_singleton, Nat.add_zero]
    ring
  | n + 2, i, hi, _ => by
    have e : extVal m .eq true 37 c i (n + 2)
        = ExtensionOp.term .eq (extA m true 37 i) (ef m (c + natToF (5 * i)))
          * extVal m .eq true 37 c (i + 1) (n + 1) := rfl
    have t : ExtensionOp.term .eq (extA m true 37 i) (ef m (c + natToF (5 * i)))
        = ef m (c + natToF (5 * (i + 0))) := by
      simp only [ExtensionOp.term, extA, ↓reduceIte, h i (by omega), ofBase_one, Nat.add_zero]
      ring
    rw [e, t, extVal_ones_eq h c (n + 1) (i + 1) (by omega) (by omega),
      List.range_succ_eq_map (n := n + 1), List.map_cons, List.prod_cons, List.map_map]
    congr 2
    exact List.map_congr_left fun j _ => by
      rw [Function.comp_apply, show i + 1 + j = i + (j + 1) by omega]

theorem zip_map (X Y : ℕ → EF) (l : List ℕ) :
    List.zip (l.map X) (l.map Y) = l.map fun i => (X i, Y i) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, List.zip_cons_cons, ih, List.map_cons]

/-- A step of the statement's `nextMle`: the sum so far and the prefix's `eq`. -/
def nextStep (acc xy : EF × EF) : EF × EF :=
  (xy.1 * (1 - xy.2) * acc.1 + acc.2 * (1 - xy.1) * xy.2,
    acc.2 * (xy.1 * xy.2 + (1 - xy.1) * (1 - xy.2)))

theorem nextMle_eq (x y : List EF) :
    nextMle x y = ((List.zip x y).foldl nextStep (0, 1)).1 + prod (x ++ y) := rfl

/-- **The guest's three passes are the statement's one**: the prefixes' `eq` (`P`), the
suffixes' products of `x (1 - y)` (`L`) and the sum of the carries between them (`S`), against
the fold that carries the sum and the prefix along. -/
theorem next_fold (n : ℕ) (X Y P L S : ℕ → EF)
    (hP : ∀ i < n, P (i + 1) = P i * (X i * Y i + X i * Y i - X i - Y i + 1))
    (hLn : L n = 1) (hL : ∀ i < n, L i = L (i + 1) * (X i * (1 - Y i)))
    (hS : ∀ i < n, S (i + 1) = S i + P i * ((1 - X i) * Y i) * L (i + 1)) :
    ∀ k i s, i + k = n →
      (((List.range' i k).map fun j => (X j, Y j)).foldl nextStep (s, P i)).1
        = s * L i + (S n - S i)
  | 0, i, s, h => by
    obtain rfl : i = n := by omega
    rw [List.range'_zero, List.map_nil, List.foldl_nil, hLn, mul_one, sub_self, add_zero]
  | k + 1, i, s, h => by
    have e : nextStep (s, P i) (X i, Y i)
        = (X i * (1 - Y i) * s + P i * (1 - X i) * Y i, P (i + 1)) := by
      rw [hP i (by omega)]
      exact Prod.ext rfl (by show P i * _ = P i * _; ring)
    rw [List.range'_succ, List.map_cons, List.foldl_cons, e,
      next_fold n X Y P L S hP hLn hL hS k (i + 1) _ (by omega), hL i (by omega),
      hS i (by omega)]
    ring

/-- `next_mle_const(x, y, n)`: the successor's extension at the points at `x` and `y`, at
`res`. -/
def NextMle (n : ℕ) (x y res : F) : Prop := ef m res = nextMle (efs m x n) (efs m y n)

/-- What a compiled member's facts give `NextMle` by: the prefixes at `pb`, the suffixes at
`lb`, the sums where `sa` lists, the first being the zeros `main` lays down. -/
theorem next_mle_of (hones : Ones m) (h32 : ef m 32 = 1) (h8 : ef m 8 = 0) {n : ℕ} (hn : 0 < n)
    (hn' : n ≤ 32) {x y pb lb res pp px py : F} (sa : List F)
    (hP0 : ef m (pb + natToF (5 * 0)) = ef m 32 * ef m 32)
    (hP : ∀ i < n, ef m (pb + natToF (5 * (i + 1))) = ef m (pb + natToF (5 * i))
      * (ef m (x + natToF (5 * i)) * ef m (y + natToF (5 * i))
        + ef m (x + natToF (5 * i)) * ef m (y + natToF (5 * i))
        - ef m (x + natToF (5 * i)) - ef m (y + natToF (5 * i)) + 1))
    (hLn : ef m (lb + natToF (5 * n)) = ef m 32 * ef m 32)
    (hL : ∀ i < n, ef m (lb + natToF (5 * i)) = ef m (lb + natToF (5 * (i + 1)))
      * (ef m (x + natToF (5 * i)) * (1 - ef m (y + natToF (5 * i)))))
    (hS0 : sa.getD 0 0 = 8)
    (hS : ∀ i < n, ef m (sa.getD (i + 1) 0) = ef m (sa.getD i 0) + ef m (pb + natToF (5 * i))
      * ((1 - ef m (x + natToF (5 * i))) * ef m (y + natToF (5 * i)))
      * ef m (lb + natToF (5 * (i + 1))))
    (hpx : ef m px = extVal m .eq true 37 x 0 n) (hpy : ef m py = extVal m .eq true 37 y 0 n)
    (hpp : ef m pp = ef m px * ef m py) (hr : ef m res = ef m (sa.getD n 0) + ef m pp) :
    NextMle m n x y res := by
  have hx : extVal m .eq true 37 x 0 n = (efs m x n).prod := by
    rw [extVal_ones_eq m hones x n 0 (by omega) hn]
    simp only [Nat.zero_add]
    rfl
  have hy : extVal m .eq true 37 y 0 n = (efs m y n).prod := by
    rw [extVal_ones_eq m hones y n 0 (by omega) hn]
    simp only [Nat.zero_add]
    rfl
  have h1 : ef m (pb + natToF (5 * 0)) = 1 := by rw [hP0, h32, mul_one]
  have hf := next_fold n (fun i => ef m (x + natToF (5 * i))) (fun i => ef m (y + natToF (5 * i)))
    (fun i => ef m (pb + natToF (5 * i))) (fun i => ef m (lb + natToF (5 * i)))
    (fun i => ef m (sa.getD i 0)) hP (by rw [hLn, h32, mul_one]) hL hS n 0 0 (by omega)
  simp only [h1, hS0, h8, zero_mul, zero_add, sub_zero] at hf
  rw [NextMle, nextMle_eq, hr, hpp, hpx, hpy, hx, hy, prod_eq, List.prod_append, efs, efs,
    zip_map, List.range_eq_range', hf]

/-! ## `eq` of two points -/

/-- **`eq` of two points**, the first of base or of extension elements, as the precompile takes
it: a product, one over none. -/
def eqProd (baseA : Bool) (a b : F) (n : ℕ) : EF :=
  ((List.range n).map fun j =>
    ExtensionOp.term .eq (extA m baseA a (0 + j)) (ef m (b + natToF (5 * (0 + j))))).prod

theorem extVal_eq (baseA : Bool) (a b : F) : ∀ (n i : ℕ), 0 < n →
    extVal m .eq baseA a b i n = ((List.range n).map fun j =>
      ExtensionOp.term .eq (extA m baseA a (i + j)) (ef m (b + natToF (5 * (i + j))))).prod
  | 0, _, h0 => absurd h0 (lt_irrefl 0)
  | 1, i, _ => by
    simp only [extVal, List.range_one, List.map_cons, List.map_nil, List.prod_singleton,
      Nat.add_zero]
  | n + 2, i, _ => by
    have e : extVal m .eq baseA a b i (n + 2)
        = ExtensionOp.term .eq (extA m baseA a (i + 0)) (ef m (b + natToF (5 * (i + 0))))
          * extVal m .eq baseA a b (i + 1) (n + 1) := rfl
    rw [e, extVal_eq baseA a b (n + 1) (i + 1) (by omega),
      List.range_succ_eq_map (n := n + 1), List.map_cons, List.prod_cons, List.map_map]
    congr 2
    exact List.map_congr_left fun j _ => by
      rw [Function.comp_apply, show i + 1 + j = i + (j + 1) by omega]

theorem eqProd_of {n : ℕ} (hn : 0 < n) {baseA : Bool} {a b res : F}
    (h : ef m res = extVal m .eq baseA a b 0 n) : ef m res = eqProd m baseA a b n :=
  h.trans (extVal_eq m baseA a b n 0 hn)

/-- A product of elements in a row (`product_first_n`): their `eq` with the ones. -/
theorem prod_of (hones : Ones m) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 32) {c res : F}
    (h : ef m res = extVal m .eq true 37 c 0 n) : ef m res = (efs m c n).prod := by
  rw [h, extVal_ones_eq m hones c n 0 (by omega) hn]
  simp only [Nat.zero_add]
  rfl

end ZkGuest
