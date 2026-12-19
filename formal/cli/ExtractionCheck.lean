import ZkLeanVM.Extract.Reduction
import ZkLeanVM.Extract.Terminal
import ZkLeanVM.Terminal.Keccak
import Lean.Data.Json

/-!
# Direct profile and extraction checks

The Rust fixture supplies the profile and WHIR rows. Synthetic transcripts
exercise the decoder, both commitment encodings and witness replay.
-/

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM.Whir ZkLeanVM.Extract
open Lean (Json toJson)

open ZkLeanVM.Fs

namespace ZkLeanVM.Extract.Merkle

private def testLeaf : Edge :=
  (Vector.ofFn (fun i => if i.val = 0 then 8 else if i.val < 8 then 0 else 3),
   Vector.replicate 16 2)

private def testParent : Edge :=
  (Vector.ofFn (fun i => if i.val < 8 then 4 else 2), Vector.replicate 16 9)

private def testLog : Edges := [testParent, testLeaf]

example : word (first testLog.reverse) (dig testParent) 0 1 1 = some (List.replicate 8 3) := by decide +kernel
example : word (first testLog.reverse) (dig testParent) 0 1 0 = none := by decide +kernel
example : word (first testLog.reverse) (rateY testLeaf) 0 0 0 = some (List.replicate 8 3) := by decide +kernel
example : word (first []) [] 0 0 0 = none := by decide +kernel
example : (read (first testLog.reverse) 2 (dig testParent) 10000000 1).2 = none := by decide +kernel

example : (read (first testLog.reverse) 2 (dig testParent) 1 1).1 = 2 := by decide +kernel

private def testSponge : Edges :=
  [(Vector.ofFn (fun i => if i.val = 0 then 16 else if i.val < 8 then 0 else 5),
    Vector.replicate 16 6),
   (Vector.ofFn (fun i => if i.val < 8 then 6 else 9), Vector.replicate 16 7)]

example : (read (first testSponge) 2 (List.replicate 8 7) 0 0).2 =
    some (List.replicate 8 9 ++ List.replicate 8 5) := by decide +kernel
example : (read (first testSponge) 2 (List.replicate 8 6) 0 0).2 = none := by decide +kernel

end ZkLeanVM.Extract.Merkle

namespace ZkLeanVM.Extract.Masked

private def sample : Scalar := fun _ => [[0, 1], [0, 1], [1, 0], [0, 0], [1]]

-- The first two columns agree at 1. They have different underlying constants.
example : tables sample 1 2 0 0 (fun _ => 1) 1 (fun _ => [1]) = [[0], [1]] := by decide +kernel
example : (tables sample 1 2 0 1 (fun _ => 1) 1 (fun _ => [1, 0])).length = 2 := by decide +kernel

end ZkLeanVM.Extract.Masked

open CompPoly.GuruswamiSudan in
private def comparisonDecoder : Decoder.Backend :=
  filteredCoreContextOfInterpRootContexts koalaBearApproximantBasisInterpContext
    koalaBearAlekhnovichNttFastRootContext

private def testDecode : IO Unit := do
  let want := ([1, 2, 3] : List F).map EF.ofBase
  let word := (List.range 8).map fun j => evalUnivariate want (domPt 3 j)
  let bad := word.modify 2 (· + 1)
  let twoCols := fun (xs ys : List EF) j => [xs.getD j 0, ys.getD j 0 + 1]
  let expected := ([1, 3, 2, 4] : List F).map EF.ofBase
  unless Transform.tryTable 3 3 1 1 (twoCols word word) == some expected &&
      (Transform.tryTable 3 3 1 1 (twoCols word bad)).isNone &&
      (Transform.tryTable 25 3 1 1 (twoCols word word)).isNone do
    throw (IO.userError "wrong low-degree interpolation or fallback")
  -- Both columns are individually recoverable. The table needs seven common rows.
  let recover := decodeTables (Decoder.scalar Decoder.reference 3 3 7 1) 3 3 1 1 7
  let other := word.modify 5 (· + 1)
  unless recover (twoCols bad bad) == [expected] && (recover (twoCols bad other)).isEmpty do
    throw (IO.userError "masked decoding used the wrong common rows or kept the mask")
  let decode := Decoder.scalar comparisonDecoder 3 3 7 1
  for input in [word, bad] do
    let got := decode input
    unless got == [want] && Decoder.scalar Decoder.reference 3 3 7 1 input == got do
      throw (IO.userError s!"expected one quadratic, got {got.length} candidates")
  let worse := bad.modify 0 (· + 1)
  unless (decode worse).isEmpty && (Decoder.scalar Decoder.reference 3 3 7 1 worse).isEmpty do
    throw (IO.userError "unexpected polynomial agreeing on seven rows")

example :
    let op : Instruction := .computation .add (.constant 2) (.constant 3) (.constant 5)
    let p : Program := ⟨#[op, op]⟩
    let e : Execution := ⟨⟨2 ^ 16, fun _ => 0⟩, 0, 1⟩
    let input : List F := List.replicate 8 0
    verify 1 p input e = true ∧ verify 0 p input e = false ∧
      verify 1 p (input.set 7 1) e = false ∧ verify 1 p input.tail e = false ∧
      verify 1 p input {e with memory.size := 2 ^ 15} = false := by decide +kernel

private def testReplay : IO Unit := do
  let ext := fun n => Instruction.extensionOp (.fpRelative 0 0) (.constant 0) n .dotProduct false
  let memory : Memory := ⟨2^20, fun _ => 0⟩
  let n := 2^16
  let p : Program := ⟨#[ext n, ext 0]⟩
  let (spent, result) := Replay.run p memory 1 ⟨0, 0⟩ 0
  unless spent == n + 1 && result.any (fun r => r.pc == 1) &&
      (Replay.run p memory 2 ⟨0, 0⟩ 0).2.isNone &&
      (Replay.run p {memory with size := 5*n-1} 1 ⟨0, 0⟩ 0).2.isNone &&
      programOK ⟨#[ext (2^24-1)]⟩ && !(programOK ⟨#[ext (2^24)]⟩) do
    throw (IO.userError "incorrect extension replay, accounting or bounds")

section
open ZkLeanVM.Terminal ZkLeanVM.Chain

private def answerHash : (q : HQuery) → Id q.Answer
  | .coin _ => 0
  | .hash input => keccak256 input

private def testPlain : IO Unit := do
  let cfg : WhirConfig := ⟨2, 3, 1, 2, 1, 1, 1, [], 0⟩
  let want := ([1, 2, 3, 5, 8, 13, 21, 34] : List F).map EF.ofBase
  let row := fun i => (encLeaf 1 2 want (domPt 3 i)).map EF.c0
  let (digest, log) := Id.run (((treeDigest row 3 0).interp hrecord).run [] |>.interp answerHash)
  let root := encode240 digest
  let idx := HashLog.index log
  let read := HashLog.word idx root
  unless (List.range 8).all (fun i => HashLog.read 4 idx root 3 i == (4, some (row i))) &&
      (HashLog.read 5 idx root 3 0).2.isNone &&
      (HashLog.leafAtWidth 4 (List.replicate (2 ^ 18) 0)).isNone do
    throw (IO.userError "Wrong lookup budget or accepted a malformed terminal leaf")
  unless log.length == 15 && (List.range 8).all (fun i => read 3 i == some (row i)) &&
      (read 3 8).isNone && (HashLog.word (HashLog.index log.tail) root 3 0).isNone do
    throw (IO.userError "incorrect terminal leaf, sibling order, or path length")
  let damaged : Word := fun h i =>
    if i == 2 then (read h i).map (·.modify 1 (· + 1)) else read h i
  unless Plain.checks cfg 7 1 && Plain.decode Decoder.reference cfg 7 1 read == [want] &&
      Plain.decode Decoder.reference cfg 7 1 damaged == [want] do
    throw (IO.userError "plain word or one-error list decoding disagrees with the message")
  let h : Array F := #[2, 16, 8, 8, 8, 0, 0, 0]
  let candidates := fun t => plainExecutions Decoder.reference cfg 7 1 8 t
    (HashLog.wordAtWidth 4 idx)
  let t := h ++ root.toArray
  let [e] := candidates t | throw (IO.userError "missing execution under first commitment")
  unless (List.range 8).map e.memory.cell == want.map EF.c0 &&
      (candidates (t.extract 0 15)).isEmpty && (candidates (t.set! 1 27)).isEmpty do
    throw (IO.userError "unexpected execution cells or accepted malformed dimensions")
  let encoded := childBytes digest
  unless HashLog.children (1 :: encoded ++ encoded) == some (root, root) &&
      (HashLog.children (1 :: encoded ++ encoded.set 31 1)).isNone &&
      (HashLog.leaf (0 :: beOfNat 4 P)).isNone && (HashLog.leaf [0, 0]).isNone do
    throw (IO.userError "noncanonical Keccak commitment encoding")

example :
    let p : Program := ⟨Array.replicate 2 (.computation .add (.constant 2) (.constant 3) (.constant 5))⟩
    let e : Execution := ⟨⟨2 ^ 16, fun i => if i = 4097 then 9 else 0⟩, 0, 1⟩
    let b : TInput := ⟨[], List.replicate 8 0, ⟨4096, [0, 9]⟩, ⟨0, [], [], [], []⟩, ⟨#[], []⟩⟩
    checkRegion p b e = true ∧ checkRegion p {b with region.values := [0, 8]} e = false := by
  decide +kernel

end

private def testLog : IO Unit := do
  let x : PoseidonState := Vector.replicate 16 1
  let y : PoseidonState := Vector.replicate 16 2
  let z : PoseidonState := Vector.replicate 16 3
  let log : Log := [⟨.permutation (.forward x), y⟩, ⟨.coin 1, 1⟩,
    ⟨.permutation (.inverse y), x⟩, ⟨.permutation (.inverse z), y⟩,
    ⟨.permutation (.forward y), z⟩]
  let get := (index log).get
  unless recorded log == [(y, z), (x, y)] && get .rateY (rateY (x, y)) == some (x, y) &&
      get .capY (capY (y, z)) == some (y, z) && get .dig (dig (y, z)) == some (y, z) do
    throw (IO.userError "wrong edge order, coin filtering, or duplicate handling")

private def logQuery (cells : List F) : Edge :=
  let output := Poseidon.permute cells
  (Vector.ofFn fun i => cells.getD i.val 0, Vector.ofFn fun i => output.getD i.val 0)

private def answer (edges : Edges) : (q : Query) → Option q.Answer
  | .coin _ => some 0
  | .permutation (.forward x) => (edges.find? fun e => e.1 == x).map Prod.snd
  | .permutation (.inverse y) => (edges.find? fun e => e.2 == y).map Prod.fst

private def maskedLeaf (shift salt : F) : List F × Edges := Id.run do
  let mut edges : Edges := []
  let mut cap := (72 : F) :: List.replicate 7 0
  let mut root := []
  -- The sponge reads the salt first, then eight blocks from right to left.
  for i in [:9] do
    let value := if i == 0 then salt else natToF (9 - i) + shift
    let e := logQuery (cap ++ List.replicate 8 value)
    cap := capY e
    root := rateY e
    edges := e :: edges
  return (root, edges)

/-- The first masking coefficient is 3. Since X^4096 alternates between 1
and -1, two distinct leaves suffice for all 8192 rows. -/
private def testExtract : IO Unit := do
  let program : Program := ⟨Array.replicate 256
    (.computation .add (.memoryAfterFp 0) (.constant 2) (.constant 3))⟩
  let header : Array F := #[1, 16, 8, 8, 8, 0, 0, 0]
  let some (_, r) := selectRow directRows (logCode program) (header ++ Array.replicate 8 0)
    | throw (IO.userError "no row for test program")
  let height := (r.cfg.oracle 0).logHeight
  unless height == 13 && (r.cfg.oracle 1).vars == 12 && 4096 < zD r.cfg 0 do
    throw (IO.userError "fixture requires 4096 message coefficients per masked column")
  let (left, even) := maskedLeaf 3 11
  let (right, odd) := maskedLeaf (-3) 12
  let mut edges := odd ++ even
  let mut root := left
  for i in [:height] do
    let e := logQuery (root ++ (if i == 0 then right else root))
    root := dig e
    edges := e :: edges
  let proof : Proof := ⟨header ++ root.toArray, []⟩
  let input := List.replicate 8 (1 : F)
  let prover : RandomPermutationAdversary := do
    let _ ← Free.ask (.coin 1)
    for edge in edges.reverse do
      let _ ← Free.ask (.permutation (.inverse edge.2))
      let _ ← queryPermutation edge.1
    return ((program, input), proof)
  let some (some witness) := (produceWitness Decoder.reference prover).interp (answer edges)
    | throw (IO.userError "did not extract the alternating masked codeword")
  let execution := witness.execution
  -- Eight columns of 4096 cells per value. The frame pointer is in the fifth block.
  unless witness.input == input && witness.proof.transcript == proof.transcript &&
      witness.program.bytecode == program.bytecode && execution.steps == 255 &&
      execution.fp == 5 && execution.memory.size == 2 ^ 16 &&
      (List.range execution.memory.size).all (fun i => execution.memory.cell i == (if i < 32768 then 1 else 2)) &&
      verify maxSteps program input execution &&
      (extract Decoder.reference directRows program input.tail [] proof).isNone do
    throw (IO.userError "extracted the wrong execution or accepted a short public input")

/-- A missing root may still describe an all-zero execution. Keep a small
step count so this also checks a large memory without allocating its table. -/
private def testMissingRoot : IO Unit := do
  let program : Program := ⟨Array.replicate 256
    (.computation .add (.memoryAfterFp 0) (.constant 2) (.constant 2))⟩
  let input := List.replicate 8 (0 : F)
  let proof : Proof := ⟨#[1, 26, 8, 8, 8, 0, 0, 0] ++ Array.replicate 8 0, []⟩
  let prover : RandomPermutationAdversary := pure ((program, input), proof)
  let some (some w) := (produceWitness Decoder.reference prover).interp (answer [])
    | throw (IO.userError "Lost the valid zero execution")
  let e := w.execution
  unless e.memory.size == 2 ^ 26 && e.fp == 0 && e.steps == 255 &&
      e.memory.cell (2 ^ 26 - 1) == 0 && verify maxSteps program input e &&
      (extract Decoder.reference directRows program (input.set 0 1) [] proof).isNone do
    throw (IO.userError "Incorrect replay for a missing commitment root")

private def roundJson (r : WhirRound) : Json := Json.mkObj [
  ("num_queries", toJson r.numQueries), ("ood_samples", toJson r.oodSamples),
  ("query_pow_bits", toJson r.queryPowBits), ("folding_pow_bits", toJson r.foldingPowBits)]

private def rowJson (r : ProfileRow) : Json :=
  let c := r.cfg
  Json.mkObj [
    ("log_inv_rate", toJson c.logInvRate),
    ("num_variables", toJson c.numVariables),
    ("commitment_ood_samples", toJson c.commitmentOodSamples),
    ("first_folding_factor", toJson c.firstFoldingFactor),
    ("subsequent_folding_factor", toJson c.subsequentFoldingFactor),
    ("max_num_variables_to_send_coeffs", toJson c.maxNumVariablesToSendCoeffs),
    ("rs_domain_initial_reduction_factor", toJson c.rsDomainInitialReductionFactor),
    ("mask_queries", toJson c.maskQueries), ("rounds", toJson (c.rounds.map roundJson))]

private def profileJson (p : Profile) : Json := Json.mkObj [
  ("security_bits", toJson p.securityBits), ("grinding_bits", toJson p.grindingBits),
  ("first_folding_factor", toJson p.firstFoldingFactor),
  ("subsequent_folding_factor", toJson p.subsequentFoldingFactor),
  ("max_num_variables_to_send_coeffs", toJson p.maxNumVariablesToSendCoeffs),
  ("rs_domain_initial_reduction_factor", toJson p.rsDomainInitialReductionFactor),
  ("log_inv_rate", toJson p.logInvRate), ("zk", toJson (p.zkWhir && p.zkPiop))]


private def testTable (dir : System.FilePath) : IO Unit := do
  let file ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "proof.json")))
  let profile ← IO.ofExcept (file.getObjVal? "profile")
  let configs ← IO.ofExcept (file.getObjVal? "whir_configs")
  unless profile == profileJson directProfile && configs == toJson (directRows.map rowJson) do
    throw (IO.userError "direct profile or WHIR table differs between Lean and Rust")
  let t ← IO.ofExcept (do
    let proof ← file.getObjVal? "proof"
    let cells ← (← proof.getObjVal? "transcript").getArr?
    cells.mapM fun j => return natToF (← j.getNat?))
  let bytes ← IO.FS.readBinFile (dir / "proof.bytecode_mle.bin")
  let lb := Nat.log2 (bytes.size / 4) - 4
  let some (_, r) := selectRow directRows lb t | throw (IO.userError "no direct row for Rust proof")
  unless r.cfg.numVariables == 19 && firstRoot t == (t.toList.drop 8).take 8 &&
      (List.range 16).all (fun n => (selectRow directRows lb (t.extract 0 n)).isNone) &&
      (selectRow directRows lb (t.modify 1 fun _ => 1000000000)).isNone do
    throw (IO.userError "invalid transcript framing or header validation")
  IO.println s!"direct profile, {directRows.length} WHIR rows, selected n={r.cfg.numVariables}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: ExtractionCheck DIRECT_VECTOR_DIR")
  testTable dir
  testLog
  testDecode
  testReplay
  testPlain
  testExtract
  testMissingRoot
  IO.println "Poseidon and Keccak logs, NTT, list decoding, region and execution checks passed"
