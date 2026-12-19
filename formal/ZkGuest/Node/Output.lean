module

public import ZkGuest.Node.Extract
public import ZkGuest.Node.Readers
public import ZkGuest.Node.ReductionProof

@[expose] public section

/-! Check the public claims of the selected parent before releasing its witnesses.
The three VM replays and the two record comparisons are already part of extraction. -/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Terminal ZkLeanVM.Extract

variable {b : TInput}

abbrev LiftCapacity := Reader.capacityFor Reader.liftProfile Lift.program = some liftCap

def LiftAccepted (e : Execution) (j : Fin 2) : Prop :=
  (requests e j).verify (m := Id) Poseidon.permute = true

def CheckedParent (b : TInput) (e : Execution) : Prop :=
  ParentClaims b e ∧ ∀ j, LiftAccepted e j ∧ trueOf Lift.program (claims e j) ∧
    trueOf (programs.step j) (leaves e j).claim

/-- Both proofs, bytecode claims and full child records refer to this one parent. -/
def OneLevel.Sound (b : TInput) (w : OneLevel) : Prop :=
  w.Valid b ∧ CheckedParent b w.parent

/-- Both sides carry the public statement of the Node but different Step capacities. -/
theorem OneLevel.Valid.endpoints {w : OneLevel} (v : w.Valid b) (j : Fin 2) :
    let a := Lift.leaf (w.children j)
    let c := Lift.child (w.children j)
    a.statement = b.publicInput ∧ a.cap = halfCap j ∧
      c.statement = b.publicInput ∧ c.cap = halfCap j := by
  obtain ⟨key, st, _⟩ := node_calls v.1.1 j
  obtain ⟨_, _, _, cap, statement, _⟩ := lift_calls (v.2 j).1
  rw [← (v.2 j).2, capOf_step] at key
  rw [← (v.2 j).2] at st
  exact ⟨st, key, statement.trans st, cap.trans key⟩

theorem OneLevel.Valid.distinct {w : OneLevel} (v : w.Valid b) :
    w.children 0 ≠ w.children 1 := by
  intro same
  have left := (v.endpoints 0).2.1
  rw [same, (v.endpoints 1).2.1] at left
  exact (by decide +kernel : halfCap 1 ≠ halfCap 0) left

def matchesInput (b : TInput) (e : Execution) : Bool :=
  decide (readClaims b = some (nodePair e, nodeLift e))

def claimHolds (p : Program) (c : BClaim) : Bool :=
  @decide (trueOf p c) (by unfold trueOf; infer_instance)

def checkBytecode (b : TInput) (e : Execution) : Bool :=
  matchesInput b e && claimHolds Lift.program (nodeLift e) &&
    claimHolds pairKey.table (nodePair e) &&
    (List.finRange 2).all (fun j =>
      claimHolds Lift.program (claims e j) &&
      claimHolds (![Step0.program, Step1.program] j) (leaves e j).claim)

/-- Only start the verifiers once both Lift bytecode claims are known to hold. -/
def checkClaims (b : TInput) (e : Execution) : Bool :=
  checkBytecode b e && Id.run (verifyBoth (m := Id) Poseidon.permute (requests e))

theorem checkClaims_iff (b : TInput) (e : Execution) :
    checkClaims b e = true ↔ CheckedParent b e := by
  have both : Id.run (verifyBoth (m := Id) Poseidon.permute (requests e)) = true ↔
      ∀ j, LiftAccepted e j := by
    change ((requests e 0).verify (m := Id) Poseidon.permute &&
      (requests e 1).verify (m := Id) Poseidon.permute) = true ↔ _
    rw [Bool.and_eq_true]
    exact ⟨fun ⟨l, r⟩ j => by fin_cases j; exact l; exact r, fun h => ⟨h 0, h 1⟩⟩
  simp only [checkClaims, checkBytecode, matchesInput, claimHolds, Bool.and_eq_true, decide_eq_true_iff,
    readClaims_iff, List.all_eq_true, List.mem_finRange, forall_const, both]
  constructor
  · rintro ⟨⟨⟨⟨input, lift⟩, pair⟩, checked⟩, read⟩
    exact ⟨⟨input, lift, pair⟩, fun j => ⟨read j, checked j⟩⟩
  · rintro ⟨p, h⟩
    exact ⟨⟨⟨⟨p.input, p.lift⟩, p.pair⟩, fun j => (h j).2⟩, fun j => (h j).1⟩

end ZkGuest.Node
