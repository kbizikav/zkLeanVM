module

public import TerminalInput
public import ZkLeanVM.Terminal.Keccak
public import ZkLeanVM.Chain.Input

@[expose] public section

/-!
# The terminal verifier against the Rust prover's proof

  lake exe terminal-check DIR...

Each directory holds `proof.json`, a proof in the terminal form with what its verifier is given
(`dump_grouped_vector_for_lean`, `leanvm/crates/lean_prover/src/test_zkvm.rs`). Checks that
`verifyTerminal`, run with Keccak-256, accepts it, and rejects it with one element changed: of
the transcript, of a Merkle opening, of the public input, the region, the capacity, the fixed
commitment's root and statement. A proof of a terminal node (`dump_node_vector_for_lean`,
`leanvm/crates/rec_aggregation/tests/lean_node_vector.rs`) comes with the two claims and the
capacity its input is built from: the statements, the region and the program's place are
compared with `Chain.nodeStatements` and `Chain.nodeRegion`.
-/

open Lean ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal ZkLeanVM.Chain

open TerminalInput

def whirConfigOf (j : Json) : Except String WhirConfig := do
  let rounds ← listAt j "rounds" fun r => do
    pure ({ numQueries := ← natAt r "num_queries", oodSamples := ← natAt r "ood_samples",
            queryPowBits := ← natAt r "query_pow_bits",
            foldingPowBits := ← natAt r "folding_pow_bits" } : WhirRound)
  pure { logInvRate := ← natAt j "log_inv_rate", numVariables := ← natAt j "num_variables",
         commitmentOodSamples := ← natAt j "commitment_ood_samples",
         firstFoldingFactor := ← natAt j "first_folding_factor",
         subsequentFoldingFactor := ← natAt j "subsequent_folding_factor",
         maxNumVariablesToSendCoeffs := ← natAt j "max_num_variables_to_send_coeffs",
         rsDomainInitialReductionFactor := ← natAt j "rs_domain_initial_reduction_factor",
         rounds }

def profileOf (j : Json) : Except String Profile := do
  pure { securityBits := ← natAt j "security_bits", grindingBits := ← natAt j "grinding_bits",
         firstFoldingFactor := ← natAt j "first_folding_factor",
         subsequentFoldingFactor := ← natAt j "subsequent_folding_factor",
         rsDomainInitialReductionFactor := ← natAt j "rs_domain_initial_reduction_factor",
         maxNumVariablesToSendCoeffs := ← natAt j "max_num_variables_to_send_coeffs",
         logInvRate := ← natAt j "log_inv_rate" }

/-- What the verifier is given, and a proof. -/
structure Instance where
  configs : List WhirConfig
  profile : Profile
  capacity : List F
  bytecodeLog : Nat
  publicInput : List F
  region : Region
  fixed : Fixed
  proof : Proof
  /-- For a terminal node: the claim of the two step programs, the lift's, and the capacity. -/
  node : Option (BClaim × BClaim × List F) := none

def claimOf (j : Json) : Except String BClaim := do
  pure (← listAt j "point" efOf, ← efOf (← j.getObjVal? "value"))

/-- The input is the node's, as `Chain.NodeInput` has it. -/
def Instance.nodeOk (i : Instance) (spark lift : BClaim) (cap : List F) : Bool :=
  let N := i.fixed.numVariables
  spark.1.length == i.bytecodeLog + 5 && lift.1.length == i.bytecodeLog + 4
    && statementObservation i.fixed.statements
      == statementObservation (nodeStatements N spark lift)
    && i.fixed.statements.map (·.totalNumVariables) == [N, N]
    && i.fixed.programPrefix == List.replicate (N - i.bytecodeLog - 6) 0 ++ [1, 1]
    && i.region.start == (nodeRegion lift spark cap i.publicInput).start
    && i.region.values == (nodeRegion lift spark cap i.publicInput).values

def instanceOf (json : Json) : Except String Instance := do
  pure { configs := ← listAt json "whir_configs" whirConfigOf,
         profile := ← profileOf (← json.getObjVal? "profile"),
         capacity := ← fieldsOf (← json.getObjVal? "capacity"),
         bytecodeLog := ← natAt json "bytecode_log_size",
         publicInput := ← fieldsOf (← json.getObjVal? "public_input"),
         region := ← regionOf (← json.getObjVal? "region"),
         fixed := ← fixedOf (← json.getObjVal? "fixed"),
         proof := ← proofOf (← json.getObjVal? "proof"),
         node := ← match json.getObjVal? "node" with
           | .ok n => do
             pure (some (← claimOf (← n.getObjVal? "spark"), ← claimOf (← n.getObjVal? "lift"),
               ← fieldsOf (← n.getObjVal? "cap")))
           | .error _ => pure none }

def Instance.accepted (i : Instance) : Bool :=
  let lookup (logInvRate numVariables : Nat) :=
    i.configs.find? fun c => c.logInvRate == logInvRate && c.numVariables == numVariables
  Id.run (verifyTerminal (m := Id) (fun bytes => pure (keccak256 bytes)) lookup i.profile
    i.capacity i.bytecodeLog i.publicInput i.region i.fixed i.proof)

def hex (bytes : List UInt8) : String :=
  String.join (bytes.map fun b => String.ofList (Nat.toDigits 16 (b.toNat + 256)).tail)

def check (dir : System.FilePath) : IO Bool := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "proof.json")))
  let i ← IO.ofExcept (instanceOf json)
  let ok := i.accepted
  IO.println s!"{dir}: {i.proof.transcript.size} transcript elements, \
    {i.proof.openings.length} openings: {if ok then "accepted" else "REJECTED"}"
  if !ok then return false
  let nodeOk := match i.node with
    | some (spark, lift, cap) => i.nodeOk spark lift cap
    | none => true
  if i.node.isSome then
    IO.println s!"  a node's input: {if nodeOk then "as Chain.NodeInput" else "NOT as Chain.NodeInput"}"
  if !nodeOk then return false
  -- One element changed.
  let n := i.proof.transcript.size
  let positions := (List.range 12).map fun k => (k * (n - 1)) / 11
  let surviving := positions.filter fun k =>
    { i with proof := { i.proof with transcript := i.proof.transcript.modify k (· + 1) } }.accepted
  let withOpenings (f : List MerkleOpening → List MerkleOpening) : Instance :=
    { i with proof := { i.proof with openings := f i.proof.openings } }
  let changes : List (String × Instance) :=
    [("leaf", withOpenings fun os => os.modifyHead fun o =>
        { o with leafData := o.leafData.modifyHead (· + 1) }),
     ("path", withOpenings fun os => os.modifyHead fun o =>
        { o with path := o.path.modifyHead fun d => d.modifyHead (· + 1) }),
     ("last leaf", withOpenings fun os => (os.reverse.modifyHead fun o =>
        { o with leafData := o.leafData.modifyHead (· + 1) }).reverse),
     ("public input", { i with publicInput := i.publicInput.modifyHead (· + 1) }),
     ("region", { i with region := { i.region with values := i.region.values.modifyHead (· + 1) } }),
     ("region's place", { i with region := { i.region with
        start := i.region.start + i.region.values.length } }),
     ("capacity", { i with capacity := i.capacity.modifyHead (· + 1) }),
     ("fixed root", { i with fixed := { i.fixed with root := i.fixed.root.modifyHead (· + 1) } }),
     ("program's place", { i with fixed := { i.fixed with
        programPrefix := i.fixed.programPrefix.modifyHead (1 - ·) } }),
     ("bytecode size", { i with bytecodeLog := i.bytecodeLog + 1 }),
     ("profile", { i with profile := { i.profile with securityBits := i.profile.securityBits + 81 } })]
  let accepted := (changes.filter (·.2.accepted)).map (·.1)
  IO.println s!"  changes: {positions.length - surviving.length} of {positions.length} transcript \
    elements rejected{if surviving.isEmpty then "" else s!" (accepted at {surviving})"}; \
    {changes.length - accepted.length} of {changes.length} others rejected\
    {if accepted.isEmpty then "" else s!" (ACCEPTED: {accepted})"}"
  pure (surviving.isEmpty && accepted.isEmpty)

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: terminal-check DIR..."
    return 2
  let empty := hex (keccak256 [])
  if empty != "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470" then
    IO.eprintln s!"keccak256 of the empty string is {empty}"
    return 1
  let results ← args.mapM fun dir => check (System.FilePath.mk dir)
  pure (if results.all id then 0 else 1)
