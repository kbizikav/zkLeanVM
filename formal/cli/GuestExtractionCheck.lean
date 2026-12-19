import ZkGuest.Node.Reduction
import TerminalInput

/-!
# One-level extraction checks

The Rust fixture supplies parent memory and both Lift proofs. The replay
checks use those values directly. Separate synthetic cases exercise call
recording and frame handling without a full prover log.
-/

open TerminalInput

open ZkStatement ZkStatement.Rpm ZkLeanVM.Chain ZkLeanVM.Terminal ZkLeanVM.Extract ZkGuest ZkGuest.Node

private def answer : (x : HQuery) → Id x.Answer
  | .coin _ => 0
  | .hash bytes => bytes.reverse

private def emptySubmission : Submission :=
  ⟨⟨List.replicate 8 0, [], ⟨0, []⟩, ⟨0, [], [], [], []⟩, ⟨#[], []⟩⟩, by simp [TInput.Small]⟩

private def countedPoseidon (x : List F) : StateM ℕ (List F) := fun n => (Poseidon.permute x, n + 1)

private def testRecording : IO Unit := do
  let x : PoseidonState := Vector.ofFn (fun i => natToF i.val)
  let y := permuteState x
  let p : Proposal 3 := .poseidon x fun a => .ask (.coin 1) fun _ =>
    .ask (.hash [1,2]) fun _ => .poseidon a fun _ => .poseidon x fun _ => .send emptySubmission
  let (a, h) := (withHashes p.observe Prod.mk).interp answer
  unless a.2.edges == [(x, y), (y, permuteState y), (x, y)] && h == [([1,2], [2,1])] do
    throw (IO.userError "Incorrect ordering, answer or multiplicity in the recorded calls")
  let expected := [(y, permuteState y), (x, y)]
  unless uniqueCalls a.2.edges == expected do
    throw (IO.userError "Duplicate calls displaced the earliest occurrence")
  let repeated := (queryPermutation x >>= queryPermutation) >>= fun _ => queryPermutation x
  unless Fixed.record repeated [] == some (y, a.2.edges) &&
      (Fixed.record (Free.ask (.permutation (.inverse x))) []).isNone &&
      (Fixed.record (Free.ask (.coin 1)) []).isNone do
    throw (IO.userError "Unexpected query in the fixed verifier replay")
  let call (x : PoseidonState) : StateM ℕ PoseidonState := fun n => (permuteState x, n + 1)
  let simulate (budget : ℕ) :=
    (p.simulate (fun _ => pure 0) call budget [] []).run 0
  unless (simulate 2).2 == 1 && (simulate 3).2 == 3 do
    throw (IO.userError "Incorrect hash charge while simulating the node prover")
  let single := submitLift a h
  unless single.1.isNone && single.2.edges == a.2.edges && !liftTest single do
    throw (IO.userError "The standalone Lift test changed the log or accepted a missing proof")
  unless (attach a h).2.isNone && (submitReductions a h).isNone &&
      (submitCollision a h).isNone && !fixedReaderTest (none, []) &&
      (simulate 3).1.isNone && !fixedLocalTest (none, []) do
    throw (IO.userError "Recovered data from an empty transcript")
  let msg := List.replicate 136 (0 : F)
  let changed := msg.set 135 (1 : F)
  let check (x y : List F) : Bool × ℕ := (collisionTest countedPoseidon (some (x, y))).run 0
  unless check msg msg == (false, 0) && check msg [] == (false, 0) &&
      check msg changed == (false, 34) && !recordCollision (msg, changed) do
    throw (IO.userError "Incorrect record hash, length check or call count")

private def testOpenings (proof : Verifier.Proof) (start : ℕ) : IO Unit := do
  -- Identity memory exposes the physical leaf and sibling offsets in each batch.
  let batches : List (ℕ × ℕ × ℕ × ℕ) :=
    [(7824, 39, 32, 23), (7884, 20, 80, 23), (7944, 14, 80, 22),
      (8004, 11, 80, 21), (7773, 9, 80, 20)]
  let mut rest := proof.openings
  for (offset, count, width, height) in batches do
    for i in [:count] do
      let o :: tail := rest | throw (IO.userError "Missing Lift opening")
      let addr := start + offset + i
      let path := addr + (if width == 32 then 73 else 169)
      unless o.leafData == (List.range width).map (fun k => natToF (addr + k)) &&
          o.path.length == height && o.path.all (·.length == 8) &&
          o.path.flatten == (List.range (8 * height)).map (fun k => natToF (path + k)) do
        throw (IO.userError s!"Incorrect Lift opening at leaf address {addr}")
      rest := tail
  unless rest.isEmpty do throw (IO.userError "Trailing Lift openings")

private def testFrames : IO Unit := do
  -- An identity memory makes each field its own address, including both indirections.
  let e : Execution := ⟨⟨2^16, natToF⟩, 0, 0⟩
  for j in List.finRange 2 do
    let start := if j == 0 then 332 else 639
    let header := Array.ofFn fun i : Fin 16 => natToF (start + i.val)
    let proof := Reader.liftProof e.memory (reader e j)
    testOpenings proof start
    let t := proof.transcript
    let suffix := if j == 0 then 5154 else 5461
    unless Recursion.liftPrefix e j == header && t.extract 0 16 == header &&
        t.size == 9888 && t[9263]? == some (natToF (start + 9263)) &&
        t[9264]? == some (natToF suffix) && t[9887]? == some (natToF (suffix + 623)) do
      throw (IO.userError s!"Lift {j.val} opened the wrong transcript")
  let l := leaves e 0
  unless sameRecord l l && !sameRecord l (leaves e 1) &&
      !sameRecord l {l with cap := []} && !sameRecord l {l with statement := []} &&
      !sameRecord l {l with claim := ([], 0)} do
    throw (IO.userError "Lift record mismatch went undetected")

private def testReductions (root : Execution) : IO Unit := do
  let (lift, pair) := reductions root
  let msg := List.replicate 136 (0 : F)
  let input : LocalInput := ⟨some (lift, pair), some (msg, msg.set 0 1), none⟩
  let result : Bool × ℕ := (localTest countedPoseidon (indexEdges []) input).run 0
  unless result == (false, preReaderCalls) do
    throw (IO.userError "Unexpected failure or call count in the joint test")
  for (key, p) in [(liftKey, lift), (pairKey, pair)] do
    unless p.verify key do
      throw (IO.userError s!"Incorrect reduction over {key.n} variables")
    let row :: rest := p.coeffs | throw (IO.userError "Missing first reduction round")
    let altered := {p with coeffs := row.modifyHead (· + 1) :: rest}
    if altered.verify key then
      throw (IO.userError s!"Accepted altered reduction over {key.n} variables")

private def readRoot (node guest : Lean.Json) : Except String (TInput × Execution) := do
  let b : TInput := ⟨← fieldsOf (← node.getObjVal? "capacity"),
    ← fieldsOf (← node.getObjVal? "public_input"), ← regionOf (← node.getObjVal? "region"),
    ← fixedOf (← node.getObjVal? "fixed"), ← proofOf (← node.getObjVal? "proof")⟩
  let some d := readHeader b.proof.transcript | throw "Missing node header"
  let fp ← natAt guest "fp"
  let mem ← (← guest.getObjVal? "memory").getArr? >>= (·.mapM fieldOf)
  unless d.bounded 17 && d.invRate.val == vectorProfile.logInvRate &&
      mem.size == 2 ^ d.memory.val && fp < mem.size &&
      b.region.start + b.region.values.length ≤ mem.size do
    throw "Invalid node dimensions, region or frame"
  return (b, ⟨⟨mem.size, fun i => mem[i]?.getD 0⟩, natToF fp, 2 ^ d.execution.val - 1⟩)

private def testClaims (b : TInput) (root : Execution) : IO Unit := do
  unless checkClaims b root do throw (IO.userError "Invalid Node or Lift claims")
  let changed := b.fixed.statements.modifyHead fun st => {st with isNext := !st.isNext}
  let missing := b.fixed.statements.modifyHead fun st => {st with values := []}
  let inputs := [{b with fixed := {b.fixed with statements := changed}},
    {b with fixed := {b.fixed with statements := missing}},
    {b with fixed := {b.fixed with statements := b.fixed.statements.reverse}},
    {b with fixed := {b.fixed with programPrefix := []}},
    {b with region := {b.region with start := b.region.start + 1}}]
  for altered in inputs do
    if (readClaims altered).isSome || checkClaims altered root then
      throw (IO.userError "Accepted an altered Node input")
  let c := nodeLift root
  if claimHolds Lift.program (c.1, c.2 + 1) then throw (IO.userError "Accepted a false Lift claim")

private def testMissingLogs (b : TInput) (root : Execution) : IO Unit := do
  if (extractOneLevel b [] []).isSome then
    throw (IO.userError "Recovered a triple without any recorded queries")
  if (extractParent b []).isSome then
    throw (IO.userError "Decoded the Node without its terminal commitment")
  for j in List.finRange 2 do
    if (extractChild (indexEdges []) root j).isSome then
      throw (IO.userError s!"Decoded Lift {j.val} without its commitment")
  unless fixedLocalTest (some root, []) do
    throw (IO.userError "The joint test missed two accepted proofs without their local log")

private def testGuest (dir : System.FilePath) : IO Unit := do
  unless (fieldOf (Lean.toJson (P - 1))).toOption == some (natToF (P - 1)) &&
      (fieldOf (Lean.toJson P)).toOption.isNone do
    throw (IO.userError "Incorrect field modulus boundary in the vector reader")
  let node ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "proof.json")))
  let guest ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "guest.json")))
  let (b, root) ← IO.ofExcept (readRoot node guest)
  unless checkRegion Node.program b root do throw (IO.userError "Node replay failed")
  let lifts ← IO.ofExcept (guest.getObjVal? "lifts" >>= Lean.Json.getArr?)
  unless lifts.size == 2 do throw (IO.userError "Expected exactly two Lift proofs")
  let pair := requests root
  for j in List.finRange 2 do
    let p := (pair j).proof
    let expected ← IO.ofExcept (proofOf lifts[j.val]!)
    unless p.transcript == expected.transcript && p.openings.length == expected.openings.length do
      throw (IO.userError s!"Wrong transcript or opening count for Lift {j.val}")
    for o in p.openings, ref in expected.openings, i in [:p.openings.length] do
      unless o.leafData == ref.leafData && o.path == ref.path do
        throw (IO.userError s!"Mismatch in Lift {j.val} opening {i}")
  testClaims b root
  testReductions root
  testMissingLogs b root

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "Expected the node vector directory")
  testRecording
  testFrames
  testGuest dir
  IO.println "Node replay, both Lift proofs, openings and reductions passed"
