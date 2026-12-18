module

import ZkLeanVM.Evm.ReadOnly
import ZkLeanVM.Evm.Checkpoint

/-! Small kernel checks on the transactional entry point. -/

open ZkLeanVM.Evm

namespace ZkEvm.Stateful

private def ctx : Context :=
  ⟨1, 2, 3, 4, 5, fun _ => none, fun _ => none, fun _ _ => none⟩

private def code (ss : List Stmt) : Contract := ⟨0, ss, fun _ => none, fun _ => 0⟩

private def test (ss : List Stmt) : Halt :=
  runTransaction 24 (fun _ => none) (code ss) #[] 0 ctx

private def save := Stmt.expr (.op .sstore [.lit 3, .lit 0])
private def read := Stmt.expr (.op .sload [.lit 3])

-- Clearing a slot overrides even an unknown entry value.
example : test [save, read, .expr (.op .ret [.lit 0, .lit 0])] =
    .committed #[] [.read 3 0, .store 3 0] := by rfl

example : test [save, .expr (.op .revert [.lit 0, .lit 0])] = .reverted #[] := by rfl

example : test [read] = .bad := by rfl

example : test [save, .expr (.op .call [.lit 0, .lit 1, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0])] =
    .bad := by rfl

example : runTransaction 24 (fun _ => some (code [.expr (.op .revert [.lit 0, .lit 0])]))
    (code [.expr (.op .staticcall [.lit 0, .lit 8, .lit 0, .lit 0, .lit 0, .lit 0])])
    #[] 0 ctx = .committed #[] [.invoke true ⟨8, 0, #[]⟩ ⟨false, #[]⟩] := by rfl

private def event := Stmt.expr (.op .log2 [.lit 0, .lit 0, .lit 7, .lit 1])

private def early : Fun := ⟨0, [], 0, [save, event, .leave, save]⟩

private def caller : Contract :=
  ⟨0, [.expr (.call 0 []), .expr (.op .ret [.lit 0, .lit 0]), save],
    fun _ => some early, fun _ => 0⟩

-- The local leave skips one store, and the caller's return skips the other.
example : runTransaction 24 (fun _ => none) caller #[] 0 ctx =
    .committed #[] [.emit [7, 1] #[], .store 3 0] := by rfl

example {n : Nat} {j : List Effect} {out : Array UInt8}
    (h : runTransaction n (fun _ => none) caller #[] 0 ctx = .committed out j) :
    j = [.emit [7, 1] #[], .store 3 0] := by
  let done := fun journal : List Effect => journal = [.emit [7, 1] #[], .store 3 0]
  refine JournalSpec.transaction (P := done) (Q := fun _ => False) (fun _ => False.elim) ?_ h
  refine JournalSpec.invoke (A := done) (g := early) rfl (fun _ hp => JournalSpec.return_empty hp) ?_
  refine SArgs.nil (fun _ => ?_)
  refine JournalSpec.sequence (xs := early.body) (ys := []) ?_
  refine SExecs.sstore (ctx := ctx) rfl ?_
  yul_run
  refine SExecs.log2 (ctx := ctx) rfl ?_
  yul_run
  rfl

private def untilSaved : Contract :=
  ⟨1, [.set [0] (.lit 1), .loop (.var 0) [event, .set [0] (.lit 0)] [save, .cont]],
    fun _ => none, fun _ => 0⟩

example : runTransaction 24 (fun _ => none) untilSaved #[] 0 ctx =
    .committed #[] [.emit [7, 1] #[], .store 3 0] := by rfl

example {n : Nat} {j : List Effect} {out : Array UInt8}
    (h : runTransaction n (fun _ => none) untilSaved #[] 0 ctx = .committed out j) :
    Reached (fun past => past = [.store 3 0]) j := by
  refine Checkpoint.transaction ?_ h
  refine Checkpoint.cut (xs := [.set [0] (.lit 1)])
    (ys := [.loop (.var 0) [event, .set [0] (.lit 0)] [save, .cont]]) ?_
  yul_run
  subst_vars
  refine ⟨trivial, JournalSpec.loop (fun a t => a.getD 0 0 = 1 ∧ t.journal = [])
    ⟨rfl, rfl⟩ (fun _ h => h) ?_⟩
  rintro a t ⟨one, empty⟩
  refine SEval1.var ?_
  constructor
  · intro zero
    exact absurd (one.symm.trans zero) (by decide)
  · intro _
    right
    refine Checkpoint.cut (xs := [save]) (ys := [.cont]) ?_
    refine SExecs.sstore (ctx := ctx) rfl ?_
    yul_run
    exact ⟨trivial, Checkpoint.done (Reached.now (by simp only [empty]; rfl))⟩

/-- info: 'ZkLeanVM.Evm.JournalSpec.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms JournalSpec.loop
/-- info: 'ZkLeanVM.Evm.JournalSpec.transaction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms JournalSpec.transaction
/-- info: 'ZkLeanVM.Evm.Recorded.transaction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Recorded.transaction
/-- info: 'ZkLeanVM.Evm.Recorded.checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Recorded.checked
/-- info: 'ZkLeanVM.Evm.Checkpoint.transaction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Checkpoint.transaction
/-- info: 'ZkLeanVM.Evm.ReadOnly.checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ReadOnly.checked
/-- info: 'ZkLeanVM.Evm.runTransaction_committed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runTransaction_committed
end ZkEvm.Stateful
