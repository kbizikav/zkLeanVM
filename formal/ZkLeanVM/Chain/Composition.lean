module

public import ZkLeanVM.Chain.Layer
public import ZkLeanVM.Chain.Transcript

@[expose] public section

/-!
# Visiting child executions along a log

A Node execution is the root. A child is visited on the strictly shorter
log `cut.tail`, under the program and input of a verified call with a true
claim, at a committed word that decodes to a valid execution. `FixedLog`
turns the visited executions into an ideal family.
-/

namespace ZkLeanVM.Fs

open ZkStatement.Rpm

theorem Reliable.tail {S : Type} {f : Family S} {E : Edges} (h : Reliable f E) :
    Reliable f E.tail := by
  cases E with
  | nil => exact h
  | cons _ _ => exact ⟨h.1.2.2, fun ha => h.2 (ha.cons h.1)⟩

end ZkLeanVM.Fs

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

/-- Fix the two verifiers and the reduction tables and capacities before
the game. Every use of one of them shares its family's error budget. -/
structure Protocol where
  lift : Layer
  step : Layer
  keys : List Reduction.Key

namespace Protocol

variable (D : Protocol) (C : Programs BClaim) (E : Edges) (root : Execution)

def Good : Prop :=
  Reliable D.lift.family E ∧ Reliable D.step.family E ∧ ∀ k ∈ D.keys, k.Good E

open Classical in
noncomputable def layer (P : Program) : Layer := if P = C.lift then D.lift else D.step

/-- A child may be visited only at a committed word of the shorter log,
under the same program and input as a checked call. -/
inductive Visit : Edges → Execution → Prop
  | node : Visit E root
  | child {cut e P x c e'} : Visit cut e → (P = C.lift ∨ ∃ i, P = C.step i) →
      C.Verified e (C.capOf P) x c → C.TrueOf P c →
      (D.layer C P).Checked cut P x → (D.layer C P).Candidate cut.tail P x e' →
      Execution.Valid Poseidon.permute P x e' → Visit cut.tail e'

def lengths (e : Execution) : Set ℕ := {m | ∃ cut, D.Visit C E root cut e ∧ cut.length = m}

def seen (e : Execution) : Prop := (D.lengths C E root e).Nonempty

variable {D C E root}

theorem Visit.seen {cut e} (h : D.Visit C E root cut e) : D.seen C E root e :=
  ⟨cut.length, cut, h, rfl⟩

end Protocol

end ZkLeanVM.Chain
