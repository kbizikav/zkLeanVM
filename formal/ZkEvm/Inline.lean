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

namespace ZkLeanVM.Evm

private theorem execs_append (n : Nat) (env : Env) (a b : List Stmt) (l : Array Word) (m : Machine) :
    execs n env (a ++ b) l m =
      (do match ← execs n env a l m with
          | (.next, l', m') => execs (n - a.length) env b l' m'
          | r => pure r) := by
  induction n generalizing a l m with
  | zero => simp only [execs]; rfl
  | succ n ih =>
    cases a with
    | nil => simp only [List.nil_append, List.length_nil, Nat.sub_zero, execs]; rfl
    | cons x xs =>
      simp only [List.cons_append, List.length_cons, Nat.succ_sub_succ_eq_sub, execs]
      cases exec n env x l m with
      | error _ => rfl
      | ok r =>
        rcases r with ⟨fl, l', m'⟩
        cases fl with
        | next => exact ih xs l' m'
        | _ => rfl

/-- In an inlined block the suffix has the fuel left by the prefix. Only a normal
fall-through runs that suffix. -/
theorem SExecs.append {R : Array UInt8 → Prop} {env : Env} {a b : List Stmt}
    {l : List Word} {m : Machine} {Q : Flow → List Word → Machine → Prop}
    (h : SExecs R env a l m (andThen R env b Q)) :
    SExecs R env (a ++ b) l m Q := by
  intro n
  rw [execs_append]
  refine Spec.bind ((h n).mono ?_)
  rintro ⟨fl, l', m'⟩ hf
  cases fl with
  | next =>
    rw [andThen_next] at hf
    simpa only [Array.toArray_toList] using hf (n - a.length)
  | _ => exact Spec.ok hf

end ZkLeanVM.Evm
