module

public import ZkSolidity.Forward
public import ZkSolidity.Verify

@[expose] public section

namespace ZkSolidity.Calldata

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

/-- A successful call supplies only a boolean. Both the proof and its opening
paths are computed from this call, with no existential matching condition
on the reference verifier in either premise. -/
theorem returned_implies_verifyTerminal {k : Key} {data : ByteArray}
    {table : ConfigTable} {profile : Profile} (pin : k.Pinned table profile)
    (selected : program data = some k.program) (ok : returned data) :
    ∃ b out, proof data = some (encodeProof b) ∧ decode k data = some b ∧
      trace keccak256 k b = some out ∧ out.transcript = b.transcript ∧
      verifyTerminal (hashK keccak256) table profile k.initialCapacity k.bytecodeLog
        b.applicationRoot (b.region k) (b.fixed k) out = true := by
  rw [returned, selected, Option.any_some] at ok
  obtain ⟨msg, sent, ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨delegated, hp, ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨b, read, ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨raw, claim, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨sameProof, sameKey⟩ := forward_exact sent claim
  rw [sameKey, selected] at hp
  cases hp
  obtain ⟨out, replay, same, accepted⟩ := accepted_implies_verifyTerminal pin ok
  refine ⟨b, out, by rw [RawProof.exact read, sameProof], ?_, replay, same, accepted⟩
  rw [decode, sameProof, matchesKey, selected, guard, ite_eq_left rfl]
  exact read

end ZkSolidity.Calldata
