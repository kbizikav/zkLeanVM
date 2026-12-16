module

public import ZkGuest.ClaimReduction

@[expose] public section

/-!
# The records used by the four programs

A readable memory window need not have been hashed. The main-function
proofs identify the records, including the outputs of proof readers,
at these particular frame offsets. The two steps share the same layout.
-/

namespace ZkGuest

open ZkStatement ZkLeanVM.Guest ZkLeanVM.Chain

def readerClaim (m : Memory) (fp : F) : BClaim := claimAt m (cell m (fp + 4)) 21

/-- The caller chooses the frame. Another suffix with the same arguments
and claim could read a different proof. -/
def ReaderFrame (π : List F → List F) (p : Program) (pc : F) (e : Execution)
    (fp : F) (cap x : List F) (c : BClaim) : Prop :=
  ∃ d, After π p e.memory e.steps d ⟨pc, fp⟩ ∧
    cells e.memory (cell e.memory (fp + 2)) 8 = x ∧
    cells e.memory (cell e.memory (fp + 3)) 8 = cap ∧ readerClaim e.memory fp = c

def Node.leaves (e : Execution) : Fin 2 → StepInfo BClaim :=
  ![infoAt e.memory (e.fp + 22), infoAt e.memory (e.fp + 329)]

def Node.reader (e : Execution) : Fin 2 → F :=
  ![cell e.memory (e.fp + 326), cell e.memory (e.fp + 633)]

def Node.claims (e : Execution) (i : Fin 2) : BClaim := readerClaim e.memory (reader e i)

def Lift.leaf (e : Execution) : StepInfo BClaim := infoAt e.memory (e.fp + 7)

def Lift.child (e : Execution) : StepInfo BClaim := infoAt e.memory (e.fp + 147)

def Lift.reader (e : Execution) : F := cell e.memory (e.fp + 452)

def Lift.childClaim (e : Execution) : BClaim := readerClaim e.memory (reader e)

def Step.record (e : Execution) : StepInfo BClaim := infoAt e.memory (e.fp + 18)

/-- The next frame is indirect. Reading the two potential children at
a fixed stride would allow the second record to come from unused memory. -/
def Step.callsFrom (m : Memory) : ℕ → F → List ((StepInfo BClaim × BClaim) × F)
  | 0, _ => []
  | k + 1, fp =>
    let reader := cell m (fp + 317)
    ((infoAt m (fp + 12), readerClaim m reader), reader) :: callsFrom m k (cell m (fp + 324))

def Step.calls (e : Execution) : List ((StepInfo BClaim × BClaim) × F) :=
  callsFrom e.memory (min (cell e.memory (e.fp + 155)).val 2) (cell e.memory (e.fp + 178))

def Step.children (e : Execution) : List (StepInfo BClaim × BClaim) :=
  (calls e).map Prod.fst

/-- Retain the caller's frame pointer and capacity together. A different
suffix with the same claims could start from a different sponge state. -/
def ReductionFrame (π : List F → List F) (p : Program) (pc : F) (n : ℕ)
    (e : Execution) (fp : F) (cap : List F) (cs : List BClaim) (out : BClaim) : Prop :=
  ∃ d, After π p e.memory e.steps d ⟨pc, fp⟩ ∧
    ClaimReduction.inputs e.memory n (cell e.memory (fp + 2)) (cell e.memory (fp + 3)).val = cs ∧
    claimAt e.memory (cell e.memory (fp + 4)) n = out ∧
    cells e.memory (cell e.memory (fp + 5)) 8 = cap

theorem ReductionFrame.reducedAt {π p pc n e fp cap cs out}
    (h : ReductionFrame π p pc n e fp cap cs out) : ReducedAt π p pc n e cs out := by
  obtain ⟨d, hcall, hin, hout, _⟩ := h
  exact ⟨d, fp, hcall, hin, hout⟩

end ZkGuest
