module

public import Results.ZeroKnowledge
public meta import Results.ZeroKnowledge

@[expose] public section

/-!
# Executable check of the fixed-input simulator

Use Step heights and WHIR parameters, synthetic bytecode of the Step length
and both repeated and distinct positions.
The deterministic input exercises indexing and correlations, not randomness quality.
-/

namespace ZeroKnowledgeCheck

open LeanVMStatement LeanVMStatement.Verifier LeanVM.ZeroKnowledge Guest.Reader
open Results (stepShape)

def bytecodeLength : ℕ := 2 ^ (17 + 4)

-- Check the shape on the length alone, so Lean never normalizes the synthetic bytecode.
def inputsFor (eps : EF) (bytecode : List F) (size : bytecode.length = bytecodeLength) :
    Public stepShape stepConfig :=
  { program := ⟨bytecode, 0, 20, ![19, 18, 15]⟩
    shape := by
      simp only [Piop.Instance.shape, Piop.Instance.logBytecode, size, stepShape]
      -- Match each table height before the shape calculation combines them.
      apply congrArg (Piop.shape _ _)
      rfl
    piop := ⟨11, 1, 1, fun _ => ⟨3, eps, 1, 5⟩, 7, eps, 1, 1, 9⟩
    alpha := 13
    -- Query zero twice, then use distinct positions in the same code.
    draws := ⟨⟨fun _ j => j.val - 1, fun j => j.val - 1⟩,
      fun _ => 7, fun _ j => EF.ofBase (natToF (j.val + 2)), fun _ => 5, 3⟩
    finalPoint := ![2, 3, 4] }

def inputs (eps : EF) : Public stepShape stepConfig :=
  inputsFor eps (List.replicate bytecodeLength 0) List.length_replicate

/-- The first three extension elements are X, X² and X³. -/
def seed : Seed stepShape stepConfig := fun i =>
  let v := if i.val < 15 then (if i.val ∈ [1, 7, 13] then 1 else 0) else P + i.val + 1
  ⟨v % (2 ^ Bits.width), Nat.mod_lt _ (by positivity)⟩

def entries {n : ℕ} {A B : Type} (v : Vec n A) (f : A → List B) : List B :=
  (List.ofFn v).flatMap f

def lineFields {n d : ℕ} (l : Line.Coins n d EF) : List EF :=
  List.ofFn l.1 ++ List.ofFn l.2

def batchFields {n d : ℕ} (b : Batch.View n d) : List EF := b.2 :: entries b.1 List.ofFn

/-- Force every function-valued output before stopping the timer. The order here
groups fields by source and has no serialization semantics. -/
def fields {s : Piop.Shape} {c : WhirConfig} (a : Tape s c) (pre : Piop.View s)
    (out : Opening.Disclosure c) : List F :=
  let switches := List.finRange c.nRounds
  let verifier := [a.1.1, a.1.2.1, a.1.2.2] ++ List.ofFn (lines a) ++
    switches.flatMap fun i => List.ofFn (oodPoints a i)
  let (top, layers, sealed, air, columns) := pre
  let gkr := (List.finRange s.layers).flatMap fun i =>
    batchFields (layers i).1 ++ lineFields (layers i).2
  let front := lineFields top ++ gkr ++ List.ofFn sealed ++ batchFields air ++ lineFields columns
  let later := switches.flatMap fun i =>
    (List.finRange (2 ^ (c.oracle (i.val + 1)).fold)).flatMap fun j =>
      List.ofFn (out.pre.next ⟨i, j⟩)
  let answers := switches.flatMap fun i => List.ofFn (out.pre.answers i)
  let batches := (List.finRange (c.nRounds + 1)).flatMap fun i => batchFields (out.pre.batches i)
  let extension := verifier ++ front ++ later ++ answers ++ batches ++
    entries out.masks List.ofFn ++ [out.blindClaim] ++ out.message ++
    (List.ofFn out.reveals).flatten ++ List.ofFn out.fresh ++ entries out.blinds List.ofFn ++
    entries out.finalRounds List.ofFn
  entries out.pre.first List.ofFn ++ extension.flatMap EF.toList

def checkRows (p : Public stepShape stepConfig)
    (out : Opening.Disclosure stepConfig) : Bool :=
  let last := Opening.lastFold p.draws out.pre.first out.pre.next
  let pos := p.draws.positions
  (List.finRange (Opening.Base.lastOracle stepConfig).randomness).all (fun j =>
    let expected := evalUnivariate out.message (Opening.query pos (Fin.last _) j)
    expected == out.fresh j + p.draws.gamma * last j) &&
    (List.finRange (Opening.sources stepConfig).length).all fun i =>
      (List.finRange stepConfig.maskQueries).all fun j =>
        let value := evalUnivariate (out.reveals i) (LeanVM.Whir.domPt stepConfig.maskLogDomain (pos.masks j))
        value == out.blinds i j + p.draws.gamma * out.masks i j

def check : IO Unit := do
  let p := inputs 2
  let started ← IO.monoMsNow
  let (a, pre, some out) := sample p seed | throw (IO.userError "opening missing")
  let count := (fields a pre out).length
  unless count == 41240 do throw (IO.userError s!"unexpected view length {count}")
  let elapsed := (← IO.monoMsNow) - started
  IO.println s!"Sampled {count} base elements including the verifier tape in {elapsed} ms"
  unless a.1 == (⟨0,1,0,0,0⟩, ⟨0,0,1,0,0⟩, ⟨0,0,0,1,0⟩) do
    throw (IO.userError "incorrect verifier tape")
  let some (stm, pc) := p.claim a pre | throw (IO.userError "invalid ledger")
  unless stm.length == 13 && pc.corrections.length == 253 && pc.covector.length == 1768 &&
      pc.fits stm stepConfig.numVariables do throw (IO.userError "opening dimensions")
  unless checkRows p out do throw (IO.userError "opening row mismatch")
  let start := LeanVM.Whir.startRel stm (some pc) stepConfig.numVariables p.alpha
  let rel := Opening.relation p.draws (oodPoints a) start out.pre
  let target := ((List.ofFn out.reveals).zip rel.masks).foldl
    (fun s x => s - Verifier.dotProduct x.1 x.2) (out.blindClaim + p.draws.gamma * rel.target)
  let claim := (Batch.replay target (Batch.rounds out.finalRounds p.finalPoint)).2
  let point := List.ofFn p.finalPoint
  let message := out.message.take (2 ^ Opening.Base.finalVars stepConfig)
  unless claim == evalMultilinearByCoeffs message point.reverse *
      LeanVM.Whir.tW rel.terms (rel.challenges ++ point) do
    throw (IO.userError "final sumcheck mismatch")
  unless (sample (inputs 0) seed).2.2.isNone do throw (IO.userError "failure lost")

end ZeroKnowledgeCheck

def main : IO Unit := do
  let start ← IO.monoMsNow
  ZeroKnowledgeCheck.check
  let stop ← IO.monoMsNow
  IO.println s!"Simulator and replay checks passed in {stop - start} ms"
