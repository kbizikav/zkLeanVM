module

public import ZkGuest.ReaderSumcheck
public import ZkLeanVM.Layout

@[expose] public section

/-! A quotient layer in the guest fixes the statement verifier's point and claims. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

private theorem lastBit (q : List EF) (r : EF) :
    eqTable (q ++ [r]) = (eqTable q).flatMap fun v => [v * (1 - r), v * r] := by
  have distribute (l : List EF) (c : EF) :
      (l.flatMap (fun v => [v * (1 - r), v * r])).map (· * c) =
        (l.map (· * c)).flatMap (fun v => [v * (1 - r), v * r]) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons, List.map_cons, List.map_append, ih, List.map_nil]
      rw [mul_right_comm a (1 - r) c, mul_right_comm a r c]
  induction q with
  | nil => simp [eqTable]
  | cons x q ih =>
    rw [List.cons_append, eqTable, ih, distribute, distribute, eqTable, List.flatMap_append]

theorem eqTable_eval (q : List EF) : eqTable q = evalEq q := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton q r ih => rw [lastBit, ih]; simp [evalEq, List.foldl_append]

variable {m : Memory} {n : ℕ} {point table : F}

theorem powers_efs {gamma pw : F} (h : Powers m n gamma pw) : efs m pw n = powers (ef m gamma) n := by
  refine List.map_congr_left fun i hi => ?_
  exact (h i (List.mem_range.mp hi)).trans (EF_pow_eq _ _).symm

theorem dot_ext (m : Memory) (a b : F) (k : ℕ) :
    dotSum m false a b k = Verifier.dotProduct (efs m b k) (efs m a k) := by
  rw [dotSum, Verifier.dotProduct, sum_eq, efs, efs, List.zipWith_map, List.zipWith_self]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  simp only [ExtensionOp.term, extA, zero_add, Bool.false_eq_true, ↓reduceIte, mul_comm]

theorem dot_eval (h : EqTable m n point table) (a : F) :
    dotSum m false a table (2 ^ n) = evalMultilinearByEvals (efs m a (2 ^ n)) (efs m point n) := by
  rw [dot_ext, h, eqTable_eval, dotProduct_evalEq _ _ (by simp [efs])]

theorem eq_prod_mapped (m : Memory) (be : Bool) (a b : F) (k : ℕ) :
    eqProd m be a b k = eqPoly ((List.range k).map (extA m be a)) (efs m b k) := by
  rw [eqProd, eqPoly, prod_eq, efs, List.zipWith_map, List.zipWith_self]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  simp only [ExtensionOp.term, zero_add]
  ring

theorem eq_prod (m : Memory) (a b : F) (k : ℕ) :
    eqProd m false a b k = eqPoly (efs m a k) (efs m b k) :=
  eq_prod_mapped m false a b k

abbrev LayerData := List EF × EF × EF

def gkrLayer (k : ℕ) (s : LayerData) : VerifierM Id (ForInStep LayerData) := do
  Verifier.duplex Poseidon.permute
  let alpha ← sampleEF Poseidon.permute
  let (r, value) ← verifySumcheck Poseidon.permute (s.2.1 + alpha * s.2.2) k 3 0
  let p := r.reverse
  match ← nextEFs Poseidon.permute 4 with
  | [nl, nr, dl, dr] =>
    require (value == eqPoly s.1 p * (alpha * dl * dr + nl * dr + nr * dl))
    let beta ← sampleEF Poseidon.permute
    pure (.yield (p ++ [beta], (1 - beta) * nl + beta * nr, (1 - beta) * dl + beta * dr))
  | _ => do
    failure
    pure (.yield s)

theorem dot_pair {p w : F} (h : EqTable m 1 p w) (x : F) :
    dotSum m false x w 2 = (1 - ef m p) * ef m x + ef m p * ef m (x + 5) := by
  have h' : efs m w 2 = [1 - ef m p, ef m p] := by
    rw [show 2 = 2 ^ 1 from rfl, h, show efs m p 1 = [ef m p] by simp [efs, natToF_zero]]
    simp [eqTable]
  rw [dot_ext, h', show efs m x 2 = [ef m x, ef m (x + 5)] from by
    rw [efs_succ, efs_succ]; simp [efs, natToF_zero]; rfl]
  simp [Verifier.dotProduct, sum_eq]

theorem efs_four (m : Memory) (a : F) :
    efs m a 4 = [ef m a, ef m (a + 5), ef m (a + 10), ef m (a + 15)] := by
  rw [efs_succ, efs_succ, efs_succ, efs_succ]
  simp [efs, natToF_zero]
  exact ⟨rfl, rfl, rfl⟩

theorem layer_span {fp : F} (zero : cells m 8 8 = List.replicate 8 0)
    (h : GkrStep.Spec Poseidon.permute m fp) (size : n < 32) (arg : cell m (fp + 3) = natToF n) :
    Span m (cell m (fp + 2)) (cell m (fp + 7)) false false (n * 24 + 24)
      (gkrLayer n (efs m (cell m (fp + 4)) n, ef m (cell m (fp + 5)), ef m (cell m (fp + 6))))
      (.yield (efs m (cell m (fp + 8)) (n + 1), ef m (cell m (fp + 9)), ef m (cell m (fp + 10)))) := by
  obtain ⟨k, s1, s2, t, last, a, w, _, hk, eq, perm, tp, target, rounds, read, pad, value,
    table, num, den, beta⟩ := h
  have same : k = n := natToF_inj (by unfold P; omega) (by unfold P; omega) (eq.symm.trans arg)
  subst k
  have claim : ef m last = eqPoly (efs m (cell m (fp + 4)) n) (efs m (cell m (fp + 8)) n) *
      (ef m (s1 + 8) * ef m (a + 10) * ef m (a + 15) + ef m a * ef m (a + 15) +
        ef m (a + 5) * ef m (a + 10)) := by
    rw [value, eq_prod]
    ring
  rw [gkrLayer]
  refine (advanceSpan zero perm tp).start ?_
  refine squeeze.start ?_
  simp only [← target]
  refine (sumcheck_span rounds).bind (k := 24) ?_
  have hr := receive (n := 4) (b := false) (k := 2) rfl read pad
  rw [efs_four] at hr
  refine hr.bind (k := 0) ?_
  simp only [List.reverse_reverse, ← claim, beq_self_eq_true,
    show (require true : VerifierM Id Unit) = pure () from rfl, pure_bind]
  refine squeeze.bind (k := 0) ?_
  rw [num, den, dot_pair table, dot_pair table, efs_succ, natToF_mul, show natToF 5 = 5 from rfl,
    beta, add_assoc a (10 : F) 5, show (10 : F) + 5 = 15 from rfl]
  exact Span.result _

end ZkGuest.Reader
