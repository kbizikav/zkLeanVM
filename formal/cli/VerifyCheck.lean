module

public import Lean.Data.Json
public import ZkStatement.Poseidon
public import ZkStatement.Verifier.Execution

@[expose] public section

/-!
# The verifier against the Rust prover's proofs

  lake exe verify-check WHIR_CONFIGS.json DIR...

Each directory holds a proof the Rust wrote (`dump_vector`, `dump_profile_vectors_for_lean`,
`leanvm/crates/lean_prover/src/test_zkvm.rs`): `proof.json` (public input, transcript, Merkle
openings; of a proof under a profile, the profile and the WHIR parameters it derives, used in
place of WHIR_CONFIGS.json) and the bytecode's multilinear table. Checks that `verifyExecution`,
run with Poseidon, accepts it, and rejects it with one element changed (transcript elements at
positions spread over the whole transcript, cells of a Merkle opening's leaf and of its path) and
under another mode.
-/

open Lean ZkStatement ZkStatement.Verifier

def fieldOf (j : Json) : Except String F := do
  pure (natToF (← j.getNat?))

def fieldsOf (j : Json) : Except String (List F) := do
  pure (← (← j.getArr?).mapM fieldOf).toList

def natAt (j : Json) (key : String) : Except String Nat := do
  (← j.getObjVal? key).getNat?

def whirConfigOf (j : Json) : Except String WhirConfig := do
  let rounds ← (← (← j.getObjVal? "rounds").getArr?).mapM fun r => do
    pure ({ numQueries := ← natAt r "num_queries", oodSamples := ← natAt r "ood_samples",
            queryPowBits := ← natAt r "query_pow_bits",
            foldingPowBits := ← natAt r "folding_pow_bits" } : WhirRound)
  pure { logInvRate := ← natAt j "log_inv_rate", numVariables := ← natAt j "num_variables",
         commitmentOodSamples := ← natAt j "commitment_ood_samples",
         firstFoldingFactor := ← natAt j "first_folding_factor",
         subsequentFoldingFactor := ← natAt j "subsequent_folding_factor",
         maxNumVariablesToSendCoeffs := ← natAt j "max_num_variables_to_send_coeffs",
         rsDomainInitialReductionFactor := ← natAt j "rs_domain_initial_reduction_factor",
         rounds := rounds.toList
         maskQueries := (natAt j "mask_queries").toOption.getD 0 }

def profileOf (j : Json) : Except String Profile := do
  let flag (key : String) : Except String Bool := do (← j.getObjVal? key).getBool?
  pure { securityBits := ← natAt j "security_bits", grindingBits := ← natAt j "grinding_bits",
         firstFoldingFactor := ← natAt j "first_folding_factor",
         subsequentFoldingFactor := ← natAt j "subsequent_folding_factor",
         rsDomainInitialReductionFactor := ← natAt j "rs_domain_initial_reduction_factor",
         maxNumVariablesToSendCoeffs := ← natAt j "max_num_variables_to_send_coeffs",
         logInvRate := ← natAt j "log_inv_rate", zkWhir := ← flag "zk_whir",
         zkPiop := ← flag "zk_piop" }

def openingOf (j : Json) : Except String MerkleOpening := do
  let path ← (← (← j.getObjVal? "path").getArr?).mapM fieldsOf
  pure { leafData := ← fieldsOf (← j.getObjVal? "leaf_data"), path := path.toList }

/-- The cells of a file of little-endian `u32`. -/
def cellsOf (bytes : ByteArray) : List F := Id.run do
  let mut cells := Array.mkEmpty (bytes.size / 4)
  for i in [0:bytes.size / 4] do
    let byte (k : Nat) := (bytes.get! (4 * i + k)).toNat
    cells := cells.push (natToF (byte 0 + 256 * byte 1 + 65536 * byte 2 + 16777216 * byte 3))
  pure cells.toList

def VerifyCheck.accepts (configs : Array WhirConfig) (profile : Option Profile)
    (bytecode publicInput : List F) (proof : Proof) : Bool :=
  let lookup (logInvRate numVariables : Nat) :=
    configs.find? fun c => c.logInvRate == logInvRate && c.numVariables == numVariables
  Id.run (verifyExecution (m := Id) (fun state => pure (Poseidon.permute state)) lookup profile
    bytecode publicInput proof)

def check (configs : Array WhirConfig) (dir : System.FilePath) : IO Bool := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "proof.json")))
  let (publicInput, proof, bytecodePath, profile, ownConfigs) ← IO.ofExcept (do
    let proofJson ← json.getObjVal? "proof"
    let transcript ← (← (← proofJson.getObjVal? "transcript").getArr?).mapM fieldOf
    let openings ← (← (← proofJson.getObjVal? "merkle_openings").getArr?).mapM openingOf
    pure (← fieldsOf (← json.getObjVal? "public_input"),
      ({ transcript, openings := openings.toList } : Proof),
      ← (← json.getObjVal? "bytecode_multilinear_path").getStr?,
      -- a proof under a profile comes with it and with the parameters it derives
      ← (json.getObjVal? "profile").toOption.mapM profileOf,
      ← (json.getObjVal? "whir_configs").toOption.mapM fun j => do (← j.getArr?).mapM whirConfigOf))
  let configs := ownConfigs.getD configs
  let accepts := VerifyCheck.accepts configs profile
  let mode := match profile with
    | none => "default"
    | some p => "profile" ++ (if p.zkWhir then ", hiding opening" else "")
        ++ (if p.zkPiop then ", masked" else "")
  let bytecode := cellsOf (← IO.FS.readBinFile (dir / bytecodePath))
  let ok := accepts bytecode publicInput proof
  IO.println s!"{dir} ({mode}): {proof.transcript.size} transcript elements, {proof.openings.length} \
    openings: {if ok then "accepted" else "REJECTED"}"
  if !ok then return false
  -- One element changed.
  let n := proof.transcript.size
  let positions := (List.range 12).map fun k => (k * (n - 1)) / 11
  let surviving := positions.filter fun i =>
    accepts bytecode publicInput { proof with transcript := proof.transcript.modify i (· + 1) }
  let leafChanged := match proof.openings with
    | first :: rest => accepts bytecode publicInput { proof with openings :=
        { first with leafData := first.leafData.modifyHead (· + 1) } :: rest }
    | [] => true
  let pathChanged := match proof.openings with
    | first :: rest => accepts bytecode publicInput { proof with openings :=
        { first with path := first.path.modifyHead fun d => d.modifyHead (· + 1) } :: rest }
    | [] => true
  -- the last cell of the last leaf: of a hiding opening, a cell of its salt
  let saltChanged := match proof.openings.reverse with
    | last :: rest => accepts bytecode publicInput { proof with openings :=
        ({ last with leafData := (last.leafData.reverse.modifyHead (· + 1)).reverse } :: rest).reverse }
    | [] => true
  -- another mode: no profile, and the profile with one parameter or one flag changed
  let otherModes : List (Option Profile) := match profile with
    | none => []
    | some p => [none, some { p with securityBits := p.securityBits - 1 },
        some { p with zkWhir := !p.zkWhir, zkPiop := false },
        some { p with zkWhir := true, zkPiop := !p.zkPiop }]
  let modeChanged := otherModes.any fun other =>
    VerifyCheck.accepts configs other bytecode publicInput proof
  let publicChanged := accepts bytecode (publicInput.modifyHead (· + 1)) proof
  let bytecodeChanged := accepts (bytecode.modifyHead (· + 1)) publicInput proof
  let rejectsAll := surviving.isEmpty && !leafChanged && !pathChanged && !saltChanged
    && !modeChanged && !publicChanged && !bytecodeChanged
  IO.println s!"  changes: {positions.length - surviving.length} of {positions.length} transcript \
    elements rejected{if surviving.isEmpty then "" else s!" (accepted at {surviving})"}; \
    leaf {if leafChanged then "ACCEPTED" else "rejected"}, \
    path {if pathChanged then "ACCEPTED" else "rejected"}, \
    last leaf cell {if saltChanged then "ACCEPTED" else "rejected"}, \
    {otherModes.length} other modes {if modeChanged then "ACCEPTED" else "rejected"}, \
    public input {if publicChanged then "ACCEPTED" else "rejected"}, \
    bytecode {if bytecodeChanged then "ACCEPTED" else "rejected"}"
  pure rejectsAll

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.eprintln "usage: verify-check WHIR_CONFIGS.json DIR..."; pure 2
  | configsPath :: dirs =>
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile configsPath))
    let configs ← IO.ofExcept (do (← json.getArr?).mapM whirConfigOf)
    let results ← dirs.mapM fun dir => check configs (System.FilePath.mk dir)
    pure (if results.all id then 0 else 1)
