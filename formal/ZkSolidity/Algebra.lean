module

public import ZkSolidity.Whir
public import ZkSolidity.BaseEqProof
import ZkLeanVM.Whir.Uni
public import ZkSolidity.WeightProof
import ZkLeanVM.Terminal.Batch
import ZkLeanVM.Run

@[expose] public section

/-!
# Equations for the two parts of WHIR's final check

The implementation accumulates three diagonal entries separately and transmits
only the other six. Its rounds contract has the continuation weights but never
sees the diagonals or the initial statements.
-/

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

theorem Transcript.readExtension_length {s t : State} {xs : List EF} {n : Nat}
    (run : (Transcript.readExtension n).run s = some (xs, t)) : xs.length = n := by
  obtain ⟨ys, _, h, eq⟩ := run_bind.mp run
  cases eq
  rw [ZkLeanVM.length_embedEF, Transcript.read_length h]
  omega

namespace Whir

open ZkLeanVM (sum_eq dotProduct_powers)
open ZkLeanVM.Whir (dotProduct_comm dotProduct_powers_drop)
open ZkLeanVM.Air (dotProduct_append)

abbrev Row := List EF × List SparseStatement

def groupPowers (groups : Groups) (gamma : EF) : List (List EF) :=
  (groups.list.map values).map fun vs => powers gamma vs.length

def firstRow (n : Nat) (groups : Groups) (initial : Initial) : Row :=
  let scales := powers initial.theta (n + 3)
  let coefficients := scales.take n ++ (List.range 3).flatMap fun i =>
    ((groupPowers groups initial.gamma).getD i []).map (scales.getD (n + i) 0 * ·)
  (coefficients, initial.ood ++ groups.list.flatten)

def Constraints.row (c : Constraints) : Row :=
  ((powers c.gamma ((values c.statements).length + 1)).drop 1, c.statements)

def firstClaim (n : Nat) (groups : Groups) (answers cross : List EF)
    (gamma lambda theta : EF) : EF :=
  let scalars := powers lambda 3
  let scales := powers theta (n + 3)
  let value (i j : Nat) :=
    if i = j then dotProduct ((groups.list.map values).getD i [])
      ((groupPowers groups gamma).getD i [])
    else cross.getD (i * 2 + (if j < i then j else j - 1)) 0
  dotProduct answers (scales.take n) + sum ((List.range 3).map fun i =>
    scales.getD (n + i) 0 * sum ((List.range 3).map fun j => scalars.getD j 0 * value i j))

private theorem mix_eq (x a b c : EF) :
    mix x a b c = evalUnivariate [a,b,c] x := by
  simp only [mix, evalUnivariate, List.foldr_cons, List.foldr_nil]
  ring

theorem mix_dot (x a b c : EF) : mix x a b c = dotProduct (powers x 3) [a,b,c] := by
  rw [mix_eq, dotProduct_powers _ _ _ (Nat.le_refl 3)]

private theorem diagonal_eq (xs : List EF) (gamma : EF) :
    dotProduct xs (powers gamma xs.length) = Polynomial.horner xs gamma := by
  rw [dotProduct_comm, dotProduct_powers _ _ _ (Nat.le_refl _), Polynomial.horner_eq]

theorem claims_eq {n : Nat} (groups : Groups) {answers : List EF} (ha : answers.length = n)
    (cross : List EF) (gamma lambda theta : EF) :
    Polynomial.accumulate (answers ++ claims groups gamma lambda cross) theta =
      firstClaim n groups answers cross gamma lambda theta := by
  let v := crossAt 3 (groups.list.map values) (groupPowers groups gamma) cross
  change _ = batchClaim n 3 answers v lambda theta
  rw [batchClaim_eq ha, Polynomial.accumulate_eq, Polynomial.horner_eq]
  congr 2
  have r3 : List.range 3 = [0, 1, 2] := rfl
  simp only [r3, List.map_cons, List.map_nil, claims, mix_eq]
  change _ = [evalUnivariate [dotProduct (values groups.execution)
        (powers gamma (values groups.execution).length), cross.getD 0 0, cross.getD 1 0] lambda,
      evalUnivariate [cross.getD 2 0, dotProduct (values groups.fixed)
        (powers gamma (values groups.fixed).length), cross.getD 3 0] lambda,
      evalUnivariate [cross.getD 4 0, cross.getD 5 0, dotProduct (values groups.helpers)
        (powers gamma (values groups.helpers).length)] lambda]
  rw [diagonal_eq, diagonal_eq, diagonal_eq]

theorem weights_length (point : List EF) (st : List SparseStatement) :
    (weights point st).length = (values st).length := by
  simp [weights, values, List.length_flatMap]

private theorem shift (x : EF) (vs : List EF) :
    x * Polynomial.horner vs x = dotProduct ((powers x (vs.length + 1)).drop 1) vs := by
  rw [dotProduct_powers_drop x 0 _ _ (Nat.le_refl _), Polynomial.horner_eq]
  change _ = evalUnivariate vs x * x + 0 - 0
  ring

private theorem answers (p : Round) (rows : List Nat) (folds : List EF) :
    List.zipWith (fun _ y => y) rows folds = values (queries p rows folds) := by
  induction rows generalizing folds with
  | nil => rfl
  | cons i rows ih =>
    cases folds with
    | nil => rfl
    | cons v vs => exact congrArg (v :: ·) (ih vs)

theorem combine_eq (c : Constraints) (target : EF) :
    (c.combine target, c.row.1) = combineWhirConstraints target c.statements c.gamma true := by
  rw [Constraints.combine, answers c.params,
    show values c.ood ++ values (queries c.params c.rows c.folds) = values c.statements from
      List.flatMap_append.symm, shift, add_comm]
  rfl

theorem contribution (c : Constraints) (point : List EF) :
    c.gamma * Polynomial.horner (weights point c.statements) c.gamma =
      roundWeights point c.row.1 c.row.2 := by
  rw [shift, dotProduct_comm, weights_length]
  rfl

theorem weights_append (point : List EF) (a b : List SparseStatement) :
    weights point (a ++ b) = weights point a ++ weights point b := List.flatMap_append

private theorem query_terms (p : Round) (rows : List Nat) (folds point : List EF) :
    List.zipWith (fun i _ => BaseEq.evaluate
      (BaseEq.prepare (point.drop (point.length - p.variables))) (basePoint p i)) rows folds =
    weights point (queries p rows folds) := by
  have fit : (point.drop (point.length - p.variables)).length ≤ p.variables := by
    rw [List.length_drop]
    omega
  induction rows generalizing folds with
  | nil => rfl
  | cons i rows ih =>
    cases folds with
    | nil => rfl
    | cons v vs =>
      rw [List.zipWith_cons_cons, ih, BaseEq.evaluate_eq _ _ fit]
      simp only [weights, queries, List.zipWith_cons_cons, List.flatMap_cons, List.map_cons,
        List.map_nil, List.singleton_append, ZkLeanVM.Whir.length_expand, Nat.sub_self,
        show ∀ pt, eqAtIndex pt 0 0 = 1 from fun _ => rfl, one_mul, Bool.false_eq_true, ↓reduceIte]

theorem cached_weight (c : Constraints) (point : List EF) :
    c.contribution point (BaseEq.prepare point) = roundWeights point c.row.1 c.row.2 := by
  rw [Constraints.contribution, BaseEq.skip_eq, query_terms, ← weights_append]
  exact contribution c point

theorem continuation_cons (cfg : Abi.Schedule) (i : Nat) (point : List EF) (c : Constraints)
    (rest : List Constraints) :
    continuation cfg i point (c :: rest) =
      let suffix := point.drop (cfg.factorAt i)
      roundWeights suffix c.row.1 c.row.2 + continuation cfg (i+1) suffix rest := by
  rw [continuation, cached, BaseEq.skip_eq, cached_weight]
  rfl

theorem weights_flatten (point : List EF) (groups : Groups) :
    weights point groups.list.flatten =
      (List.range 3).flatMap fun i => weights point (groups.list.getD i []) := by
  simp only [Three.list, List.flatten_cons, List.flatten_nil, weights_append,
    show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil]
  rfl

theorem initialWeights_eq {n : Nat} (groups : Groups) (initial : Initial) (point : List EF)
    (hood : (values initial.ood).length = n) :
    initialWeights initial groups point =
      roundWeights point (firstRow n groups initial).1 (firstRow n groups initial).2 := by
  have hl := (weights_length point initial.ood).trans hood
  have co : ∀ i < 3, (groupPowers groups initial.gamma).getD i [] =
      powers initial.gamma (values (groups.list.getD i [])).length := fun i hi => by
    have hg : i < groups.list.length := hi
    simp [groupPowers, List.getD_eq_getElem?_getD, hg]
  have idx : groups.list.map (Weight.groupWeightShared point initial.gamma) =
      (List.range 3).map fun i =>
        evalUnivariate (weights point (groups.list.getD i [])) initial.gamma := by
    simp only [Three.list, List.map_cons, List.map_nil, Weight.group_eq, Polynomial.horner_eq]
    rfl
  change _ = dotProduct (weights point (initial.ood ++ groups.list.flatten)) _
  rw [initialWeights, idx, Polynomial.accumulate_eq, Polynomial.horner_eq, dotProduct_comm,
    weights_append, ← dotProduct_powers initial.theta _ (n + 3) (by simp [hl]),
    dotProduct_append, dotProduct_append, hl, firstRow]
  dsimp only
  rw [List.take_left' (by simp [powers]), List.drop_left' (by simp [powers]),
    weights_flatten, dotProduct_map_range, dotProduct_flatMap _ _ _ fun i hi => by
      rw [List.length_map, co i (List.mem_range.mp hi), weights_length]
      simp [powers]]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  rw [dotProduct_map_mul, co i (List.mem_range.mp hi), getD_drop,
    dotProduct_powers _ _ _ (by rw [weights_length])]

def accumulate (cfg : WhirConfig) (row : Row) (s : List EF × EF × Nat) :
    KM Id (ForInStep (List EF × EF × Nat)) :=
  if s.2.2 > 0 then
    let suffix := s.1.drop (cfg.factorAt (s.2.2-1))
    pure (.yield (suffix, s.2.1 + roundWeights suffix row.1 row.2, s.2.2 + 1))
  else pure (.yield (s.1, s.2.1 + roundWeights s.1 row.1 row.2, s.2.2 + 1))

private theorem accumulate_tail (cfg : WhirConfig) (rows : List Constraints) (point : List EF)
    (acc : EF) (i : Nat) (finish : EF → KM Id Unit) :
    (forIn (rows.map Constraints.row) (point, acc, i+1) (accumulate cfg) >>=
        fun s => finish s.2.1) =
      finish (acc + continuation (encodeSchedule cfg) i point rows) := by
  induction rows generalizing i point acc with
  | nil => simp [continuation, cached]
  | cons c rest ih =>
    rw [List.map_cons, List.forIn_cons, bind_assoc, continuation_cons, ← add_assoc]
    simp only [accumulate, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, pure_bind]
    exact ih _ _ _

theorem accumulate_all (cfg : WhirConfig) (n : Nat) (groups : Groups) (initial : Initial)
    (rows : List Constraints) (point : List EF) (finish : EF → KM Id Unit)
    (hood : (values initial.ood).length = n) :
    (forIn (firstRow n groups initial :: rows.map Constraints.row) (point, (0 : EF), 0)
      (accumulate cfg) >>= fun s => finish s.2.1) =
    finish (continuation (encodeSchedule cfg) 0 point rows + initialWeights initial groups point) := by
  rw [List.forIn_cons, bind_assoc, initialWeights_eq groups initial point hood, add_comm]
  simp only [accumulate, Nat.lt_irrefl, ↓reduceIte, pure_bind, zero_add]
  exact accumulate_tail cfg rows point _ 0 finish

end Whir

end ZkSolidity
