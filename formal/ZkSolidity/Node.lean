module

public import ZkSolidity.Boundary
public import ZkSolidity.NodeConfig
public import ZkLeanVM.Chain.Table

@[expose] public section

namespace ZkSolidity.Node

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal ZkLeanVM.Chain

theorem checked_row : nodeTable profile.logInvRate config.numVariables = some config := by
  rfl

theorem pinned {capacity lifted root : List F} (hc : capacity.length = 8)
    (hl : lifted.length = 8) (hr : root.length = 8) :
    (key capacity lifted root).Pinned nodeTable profile where
  capacity := hc
  lifted := hl
  root := hr
  fits := by change profile.fits config.numVariables = true; decide +kernel
  valid := by decide +kernel
  tableRow := checked_row
  rate := rfl
  first := rfl
  subsequent := rfl
  reduction := rfl
  coeffs := rfl
  rounds := by change config.rounds.length = config.nRounds + 1; decide +kernel

/-- For the exported Node shape no assumption about a WHIR row remains. -/
theorem returned_implies_verifyTerminal {capacity lifted root : List F}
    (hc : capacity.length = 8) (hl : lifted.length = 8) (hr : root.length = 8)
    {data : ByteArray} (program : Calldata.matchesKey data (key capacity lifted root) = some ())
    (ok : Calldata.returned (key capacity lifted root) data) :
    let k := key capacity lifted root
    ∃ b out, Calldata.proof data = some (Calldata.encodeProof b) ∧
      Calldata.decode k data = some b ∧ trace keccak256 k b = some out ∧
      out.transcript = b.transcript ∧
      verifyTerminal (hashK keccak256) nodeTable profile capacity 17
        b.applicationRoot (b.region k) (b.fixed k) out = true :=
  Calldata.returned_implies_verifyTerminal (pinned hc hl hr) program ok

end ZkSolidity.Node
