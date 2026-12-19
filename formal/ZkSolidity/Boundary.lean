module

public import ZkSolidity.Calldata
public import ZkSolidity.Verify

@[expose] public section

namespace ZkSolidity.Calldata

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

/-- The same adapter works for every preselected program. The key check runs
on the program argument and the decoder follows the proof argument separately. -/
def verify (k : Key) (data : ByteArray) : Option Proof :=
  (decode k data).bind (trace keccak256 k)

theorem verify_implies_verifyTerminal {k : Key} {data : ByteArray} {out : Proof}
    {table : ConfigTable} {profile : Profile} (pin : k.Pinned table profile)
    (ok : verify k data = some out) :
    matchesKey data k = some () ∧ ∃ b,
      proof data = some (encodeProof b) ∧ trace keccak256 k b = some out ∧
      out.transcript = b.transcript ∧
      verifyTerminal (hashK keccak256) table profile k.initialCapacity k.bytecodeLog
        b.applicationRoot (b.region k) (b.fixed k) out = true := by
  obtain ⟨b, read, hit⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, valid, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨input, hp, same⟩ := Option.bind_eq_some_iff.mp read
  rw [← RawProof.exact same] at hp
  exact ⟨valid, b, hp, hit, trace_accepted pin hit⟩

end ZkSolidity.Calldata
