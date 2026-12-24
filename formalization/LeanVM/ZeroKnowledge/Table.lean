module

public import LeanVM.ZeroKnowledge.Folding
public import LeanVM.Whir.Base

@[expose] public section

/-!
# The honest WHIR table and code columns

Use the existing `bindAll` and `encLeaf` on the committed base-field table.
The first rows really lie in the base field, by equivariance under Frobenius.
-/

namespace LeanVM.ZeroKnowledge.Opening

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir LeanVM.Fs

def Fits (c : WhirConfig) : Prop :=
  ∀ i : Round c, (c.oracle i.val).fold ≤ (c.oracle i.val).vars

variable {c : WhirConfig}

/-- The message on entry to a batch. -/
def table (d : Draws c) (t : List F) (n : ℕ) : List EF :=
  ((List.finRange (c.nRounds + 1)).take n).foldl
    (fun u i => bindAll (List.ofFn (d.gammas i)) u) (t.map EF.ofBase)

theorem table_step (d : Draws c) (t : List F) (i : Round c) :
    table d t (i.val + 1) = bindAll (List.ofFn (d.gammas i)) (table d t i.val) := by
  have hi : i.val < (List.finRange (c.nRounds + 1)).length := by rw [List.length_finRange]; exact i.isLt
  unfold table
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getElem_finRange]
  rfl

variable {t : List F}

theorem table_length (d : Draws c) (hc : Fits c) (ht : t.length = 2 ^ c.numVariables)
    (i : Round c) : (table d t i.val).length = 2 ^ (c.oracle i.val).vars := by
  induction i using Fin.induction with
  | zero =>
    change (t.map EF.ofBase).length = 2 ^ (c.oracle 0).vars
    rw [List.length_map, ht, oracle_vars_zero]
  | succ i ih =>
    rw [Fin.val_succ, oracle_vars_succ, show table d t (i.val + 1) = _ from table_step d t i.castSucc,
      length_bindAll _ ih (by rw [List.length_ofFn]; exact hc _), List.length_ofFn]
    rfl

def foldedTable (d : Draws c) (t : List F) (i : Round c) : Vec (size (c.oracle i.val)) EF :=
  fun j => (table d t (i.val + 1)).getD j.val 0

private theorem ofFn_getD {l : List EF} {n : ℕ} (h : l.length = n) :
    (List.ofFn fun i : Fin n => l.getD i.val 0) = l := by
  subst n
  apply List.ext_getElem
  · simp
  intro i _ _
  simp [List.getD_eq_getElem?_getD]

theorem folded_table (d : Draws c) (hc : Fits c) (ht : t.length = 2 ^ c.numVariables)
    (i : Round c) : List.ofFn (foldedTable d t i) = table d t (i.val + 1) := by
  refine ofFn_getD ?_
  rw [table_step, length_bindAll _ (table_length d hc ht i) (by rw [List.length_ofFn]; exact hc i),
    List.length_ofFn]
  rfl

def column (d : Draws c) (t : List F) (i : Round c) (k : Columns c i.val) (x : EF) : EF :=
  let o := c.oracle i.val
  (encLeaf (o.vars - o.fold) o.fold (table d t i.val) x).getD k.val 0

private theorem first_base (d : Draws c) (t : List F) (k : Columns c 0) (x : F) :
    Vm.IsBase (column d t 0 k (EF.ofBase x)) := by
  let o := c.oracle 0
  have h := encLeaf_map frob (o.vars - o.fold) o.fold (t.map EF.ofBase) (EF.ofBase x)
  have hm : (t.map EF.ofBase).map frob = t.map EF.ofBase := by
    simp only [List.map_map, Function.comp_def, frob_ofBase]
  rw [frob_ofBase, hm] at h
  apply isBase_of_frob
  have he := congrArg (fun l => l.getD k.val 0) h
  have hk : k.val < (encLeaf (o.vars - o.fold) o.fold (t.map EF.ofBase) (EF.ofBase x)).length := by
    rw [length_encLeaf]; exact k.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some, Option.getD_some] at he
  change frob ((encLeaf (o.vars - o.fold) o.fold (t.map EF.ofBase) (EF.ofBase x)).getD k.val 0) =
    (encLeaf (o.vars - o.fold) o.fold (t.map EF.ofBase) (EF.ofBase x)).getD k.val 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, ← he]

abbrev Plain (c : WhirConfig) := ∀ i : Round c, Batch.Tails (c.oracle i.val).fold 2 EF

def fromTable (d : Draws c) (t : List F) (plain : Plain c) : Input c where
  first k x := (column d t 0 k (EF.ofBase x)).c0
  next i := column d t i.1.succ i.2
  tables := foldedTable d t
  plain _ _ _ := plain

private theorem unblinded (d : Draws c) (t : List F) (plain : Plain c) (i : Round c)
    (j : Fin (c.oracle i.val).randomness) :
    let v := fromTable d t plain
    row (Code.rows (initial d.positions) v.first 0) (Code.rows (later d.positions) v.next 0) i j =
      fun k => column d t i k (query d.positions i j) := by
  induction i using Fin.cases with
  | zero =>
    funext k
    simp only [row, Fin.cases_zero, fromTable, show (0 : Initial c) = fun _ _ => (0 : F) from rfl,
      Code.rows, Code.opened, Pi.map, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    exact (first_base d t k _).symm
  | succ i =>
    funext k
    simp only [row, Fin.cases_succ, fromTable, Code.rows, Code.opened, Pi.map, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    rfl

theorem fromTable_encoding (d : Draws c) (hc : Fits c) (ht : t.length = 2 ^ c.numVariables)
    (plain : Plain c) : Encoding d (fromTable d t plain) := by
  intro i j
  let o := c.oracle i.val
  let x := query d.positions i j
  let gs := List.ofFn (d.gammas i)
  have hg : gs.length = o.fold := List.length_ofFn
  have he := bindAll_encLeaf (o.vars - o.fold) x gs 0 (table d t i.val)
    (by rw [table_length d hc ht i, hg, Nat.add_zero o.fold,
      Nat.add_sub_cancel' (show o.fold ≤ o.vars from hc i)])
  rw [Nat.add_zero gs.length, hg, bindAll_eq_singleton _ _ (by rw [length_encLeaf, hg]),
    encLeaf_zero (by rw [length_bindAll _ (table_length d hc ht i) (by rw [hg]; exact hc i), hg]),
    List.singleton_inj] at he
  unfold folded
  rw [unblinded, show List.ofFn (fun k => column d t i k x) =
      encLeaf (o.vars - o.fold) o.fold (table d t i.val) x from ofFn_getD (length_encLeaf ..)]
  change _ = evalMultilinearByEvals (List.ofFn (foldedTable d t i)) _
  rw [folded_table d hc ht, table_step]
  exact he

end LeanVM.ZeroKnowledge.Opening
