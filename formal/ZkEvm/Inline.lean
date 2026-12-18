module

public import ZkEvm.Code
public import ZkLeanVM.Evm.Logic

@[expose] public section

/-!
# Blocks in the optimized Yul

For an inlined operation, select its statements directly from the caller. The proofs use the
selected block by definitional equality, so a change in the generated Yul checks the proof
against the new statements.
-/

namespace ZkEvm

open ZkLeanVM.Evm

def yesAt (ss : List Stmt) (i : Nat) : List Stmt :=
  match ss[i]? with
  | some (.ite _ yes _) => yes
  | _ => []

def noAt (ss : List Stmt) (i : Nat) : List Stmt :=
  match ss[i]? with
  | some (.ite _ _ no) => no
  | _ => []

def loopAt (ss : List Stmt) (i : Nat) : List Stmt :=
  match ss[i]? with
  | some (.loop _ _ body) => body
  | _ => []

/-- A block acts on the enclosing function's locals, including unrelated variables. -/
theorem getD_set_self {l : List Word} {i : Nat} {w : Word} (hi : i < l.length) :
    (l.set i w).getD i 0 = w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
  rfl

theorem getD_set_ne {l : List Word} {i j : Nat} {w : Word} (h : i ≠ j) :
    (l.set i w).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, List.getD_eq_getElem?_getD]

/-- Resolve reads from an arbitrary list of locals by the bounds on its length. -/
macro "yul_locals" : tactic => `(tactic|
  simp (disch := first | decide | (try simp only [List.length_set]); omega)
    only [getD_set_self, getD_set_ne, List.length_set] at *)

end ZkEvm
