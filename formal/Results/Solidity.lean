module

public import ZkSolidity.Node

@[expose] public section

/-!
# Acceptance by the Solidity verifier

`returned_implies_verifyTerminal` covers every byte array accepted by the
source model of `LeanVmGroupedTerminalVerifier.verify` with the selected Node
parameters. It constructs an input that the Lean terminal verifier
`verifyTerminal` accepts with the concrete Keccak-256, for the same
application root, public region and fixed statements.

The caller fixes the configuration, both capacities and the commitment to
the fixed programs (`Node.selects`), independently of the proof. The result
is one way and says nothing about the probability of accepting a false
claim: `Results.Terminal` does, for `tVerify` with a random oracle.
-/

namespace Results

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal ZkLeanVM.Chain ZkSolidity ZkSolidity.Node

/-- For the exported Node shape no assumption about a WHIR row remains. -/
theorem returned_implies_verifyTerminal {capacity lifted root : List F}
    {data : ByteArray} (chosen : Node.selects data capacity lifted root)
    (ok : Calldata.returned data) :
    let k := key capacity lifted root
    ∃ b out, Calldata.proof data = some (Calldata.encodeProof b) ∧
      Calldata.decode k data = some b ∧ trace keccak256 k b = some out ∧
      out.transcript = b.transcript ∧
      verifyTerminal (hashK keccak256) nodeTable profile capacity 17
        b.applicationRoot (b.region k) (b.fixed k) out = true := by
  have program := Node.selected_program chosen ok
  obtain ⟨hc, hl, hr⟩ := Calldata.program_lengths program
  exact Calldata.returned_implies_verifyTerminal (Node.pinned hc hl hr) program ok

end Results
