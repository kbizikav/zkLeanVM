module

public import ZkSolidity.Calldata
public import ZkSolidity.Verify

@[expose] public section

namespace ZkSolidity.Calldata

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

/-- A successful call supplies only a boolean. Both the proof and its opening
paths are computed from this call, with no existential matching condition
on the reference verifier in either premise. -/
theorem returned_implies_verifyTerminal {k : Key} {data : ByteArray}
    {table : ConfigTable} {profile : Profile} (pin : k.Pinned table profile)
    (program : matchesKey data k = some ()) (ok : returned k data) :
    ∃ b out, proof data = some (encodeProof b) ∧ decode k data = some b ∧
      trace keccak256 k b = some out ∧ out.transcript = b.transcript ∧
      verifyTerminal (hashK keccak256) table profile k.initialCapacity k.bytecodeLog
        b.applicationRoot (b.region k) (b.fixed k) out = true := by
  unfold returned at ok
  cases h : (proof data).bind RawProof.decode with
  | none => simp [h] at ok
  | some b =>
    rw [h] at ok
    obtain ⟨out, replay, same, accepted⟩ := accepted_implies_verifyTerminal pin (b := b) ok
    obtain ⟨raw, hp, read⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨b, out, by rw [RawProof.exact read, hp], ?_, replay, same, accepted⟩
    rw [decode, program, hp]
    exact read

end ZkSolidity.Calldata
