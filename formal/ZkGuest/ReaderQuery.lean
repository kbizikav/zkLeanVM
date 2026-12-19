module

public import ZkGuest.ReaderMerkle
public import ZkGuest.ReaderPaths
public import ZkGuest.ReaderWhirStart

@[expose] public section

/-! Each sampled index gives one sparse statement from a base-field or extension-field leaf. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {a root leaf w point r table : F} {H n k : ℕ} {be : Bool}

def queryStatement (vars : ℕ) (point : F) (value : EF) : SparseStatement :=
  { totalNumVariables := vars, point := expandFromUnivariate (EF.ofBase point) vars,
    values := [(0, value)] }

def queryOne (root : List F) (H : ℕ) (be : Bool) (k vars : ℕ) (point : List EF)
    (idx : ℕ) : VerifierM Id SparseStatement := do
  let opening ← nextMerkleOpening
  merkleVerifyPath Poseidon.permute root H idx opening
  require (opening.leafData.length == (if be then 1 else 5) * 2 ^ k)
  let row := if be then opening.leafData.map EF.ofBase else embedEF opening.leafData
  pure (queryStatement vars ((twoAdicGenerator H).pow idx) (evalMultilinearByEvals row point))

theorem folded_leaf (size : 8 * n = (if be then 1 else 5) * 2 ^ k)
    (eq : EqTable m k r table) :
    evalMultilinearByEvals
        (if be then (cells m leaf (8 * n)).map EF.ofBase else embedEF (cells m leaf (8 * n)))
        (efs m r k) = dotSum m be leaf table (2 ^ k) := by
  cases be with
  | true =>
    change 8 * n = 1 * 2 ^ k at size
    rw [one_mul] at size
    rw [ite_eq_left rfl, size, base_dot, eq, eqTable_eval, dotProduct_evalEq _ _ (by simp [efs, length_cells])]
  | false =>
    change 8 * n = 5 * 2 ^ k at size
    have embed := parsed m leaf size.symm.le
    rw [← size, List.take_of_length_le (length_cells _ _ _).le] at embed
    simp only [Bool.false_eq_true, ↓reduceIte, embed, dot_eval eq]

theorem query_read (positive : 0 < n) (gen : w = twoAdicGenerator H)
    (size : 8 * n = (if be then 1 else 5) * 2 ^ k)
    (eq : EqTable m k r table)
    (h : Opened Poseidon.permute m H n w (natToF (8 * n) :: List.replicate 7 0)
      root a leaf point) (vars : ℕ) :
    ReadsPaths [readOpening m leaf (8 * n) H]
      (queryOne (cells m root 8) H be k vars (efs m r k) (a.val % 2 ^ H))
      (queryStatement vars point (dotSum m be leaf table (2 ^ k))) := by
  obtain ⟨val, ok⟩ := opened_path positive gen h
  let proof := readOpening m leaf (8 * n) H
  intro s rest ho
  change s.openings = [proof] ++ rest at ho
  have get : (nextMerkleOpening (m := Id)).run s =
      pure (proof, { s with openings := rest }) := by
    simp only [nextMerkleOpening, StateT.run_bind, StateT.run_get, pure_bind, ho,
      List.singleton_append, StateT.run_set, StateT.run_pure]
  unfold queryOne
  rw [StateT.run_bind, get, pure_bind, ok, pure_bind]
  simp only [proof, readOpening, folded_leaf size eq, val]
  simp only [length_cells, size, beq_self_eq_true,
    show (require true : VerifierM Id Unit) = pure () from rfl, pure_bind, StateT.run_pure]

end ZkGuest.Reader
