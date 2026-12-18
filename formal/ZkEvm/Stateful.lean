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
