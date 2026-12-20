module
public import ZkLeanVM.Whir.ZkSteps
public import ZkGuest.ReaderWhirStart
public import ZkLeanVM.Fs.Zk
public import ZkGuest.MaskedAir
public import ZkLeanVM.Air
public import ZkLeanVM.Tables
public import ZkGuest.ReaderTailPadding
public import ZkGuest.ReaderItems
public import ZkGuest.ReaderMaskedWrites
public import ZkGuest.ReaderMaskedDirectory

@[expose] public section

/-! The switch adds the same powers to the target, to the weight of the new terms and to the revealed mask's dot product. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir Air

abbrev Answer := EF × EF × ℕ
abbrev Acc := List EF × List Term × EF × EF

variable {d n skip : ℕ} {nu : EF}

private theorem keep_size {s : Acc} {x : Answer} (size : s.1.length = n) (slots : x.2.2 ≤ n) :
    (swStep d n skip nu s x).1.length = n := by
  simp only [swStep, List.length_zipWith, List.length_append, length_geometric, List.length_replicate,
    size, Nat.add_sub_of_le slots, Nat.min_self]

theorem switch_size (xs : List Answer) (s : Acc)
    (size : s.1.length = n) (slots : ∀ x ∈ xs, x.2.2 ≤ n) :
    (xs.foldl (swStep d n skip nu) s).1.length = n := by
  induction xs generalizing s with
  | nil => exact size
  | cons x xs ih =>
    exact ih _ (keep_size size (slots x List.mem_cons_self))
      fun y hy => slots y (List.mem_cons_of_mem _ hy)

/-- Run the loop once for any of the three additive projections. -/
theorem contribution (get : Acc → EF) (value : Answer → EF)
    (step : ∀ (s : Acc) (x : Answer), s.1.length = n → x.2.2 ≤ n →
      get (swStep d n skip nu s x) = get s + s.2.2.2 * value x)
    (xs : List Answer) (s : Acc)
    (size : s.1.length = n) (slots : ∀ x ∈ xs, x.2.2 ≤ n) :
    get (xs.foldl (swStep d n skip nu) s) = get s +
      Verifier.dotProduct (geometric s.2.2.2 nu xs.length) (xs.map value) := by
  induction xs generalizing s with
  | nil => simp [geometric, dotProduct_nil_left]
  | cons x xs ih =>
    have cap := slots x List.mem_cons_self
    rw [List.foldl_cons, ih _ (keep_size size cap) (fun y hy => slots y (List.mem_cons_of_mem _ hy)),
      step s x size cap, List.length_cons, geometric, List.map_cons, dotProduct_cons, add_assoc]
    rfl

theorem weight_step (ch : List EF) (s : Acc) (x : Answer) :
    tW (swStep d n skip nu s x).2.1 ch =
      tW s.2.1 ch + s.2.2.2 * eqPoly (expandFromUnivariate x.1 d) (ch.drop skip) := by
  simp only [swStep, tW_append]
  simp only [tW, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Term.evaluate, Bool.false_eq_true, ↓reduceIte, eqAtIndex, List.range_zero,
    prod_eq, List.prod_nil, mul_one, List.drop_zero]

theorem add_dot (xs ys zs : List EF) (len : ys.length = zs.length) :
    Verifier.dotProduct xs (List.zipWith (· + ·) ys zs) =
      Verifier.dotProduct xs ys + Verifier.dotProduct xs zs := by
  induction xs generalizing ys zs with
  | nil => simp [dotProduct_nil_left]
  | cons x xs ih =>
    cases ys <;> cases zs <;> simp only [List.length_nil, List.length_cons] at len
    · simp [dotProduct_nil_right]
    · omega
    · omega
    · rw [List.zipWith_cons_cons, dotProduct_cons, dotProduct_cons, dotProduct_cons,
        ih _ _ (by omega), mul_add]
      ac_rfl

theorem zero_dot (xs : List EF) (k : ℕ) :
    Verifier.dotProduct xs (List.replicate k 0) = 0 := by
  simpa [dotProduct_nil_right] using dotProduct_drop_zeros xs [] k 0

theorem eval_dot (xs : List EF) (a x : EF) (k : ℕ) :
    Verifier.dotProduct xs (geometric a x k) = a * evalUnivariate (xs.take k) x := by
  induction k generalizing a xs with
  | zero => simp [geometric, dotProduct_nil_right, evalUnivariate]
  | succ k ih =>
    cases xs with
    | nil => simp [dotProduct_nil_left, evalUnivariate]
    | cons y ys =>
      rw [geometric, dotProduct_cons, ih, List.take_succ_cons]
      simp only [evalUnivariate, List.foldr_cons]
      ring

def maskValue (d : ℕ) (xs : List EF) (pt : EF) (k : ℕ) :=
  pt ^ (2 ^ d) * evalUnivariate (xs.take k) pt

theorem mask_step (r : List EF) (s : Acc) (x : Answer) (size : s.1.length = n) (slots : x.2.2 ≤ n) :
    Verifier.dotProduct r (swStep d n skip nu s x).1 =
      Verifier.dotProduct r s.1 + s.2.2.2 * maskValue d r x.1 x.2.2 := by
  simp only [swStep]
  rw [add_dot _ _ _ (by rw [size, List.length_append, length_geometric, List.length_replicate]; omega),
    dotProduct_append, zero_dot, add_zero, length_geometric, eval_dot, List.take_take, Nat.min_self,
    EF_pow_eq, mul_assoc, maskValue]

end ZkGuest.Reader.Masked
