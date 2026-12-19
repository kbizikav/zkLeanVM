module

public import ZkSolidity.Forward
public import ZkSolidity.Verify

@[expose] public section

namespace ZkSolidity.Calldata

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

private theorem decoded_size {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, read, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact congrArg Nat.succ (ih read)

private theorem array_size {d : ByteArray} {p i n : Nat} {xs : List Nat} {ys : List F}
    (read : words d p i n = some xs) (ok : xs.mapM Codec.field = some ys) : ys.length = n := by
  unfold words at read
  obtain ⟨_, _, loaded⟩ := Option.bind_eq_some_iff.mp read
  rw [decoded_size ok, decoded_size loaded, List.length_range]

theorem program_lengths {data : ByteArray} {p : Abi.Program} (h : program data = some p) :
    p.root.capacity.length = 8 ∧ p.liftedCapacity.length = 8 ∧
      p.fixedPrograms.expectedSecondaryRoot.length = 8 := by
  simp only [program, programAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, ⟨_, _, _, hr, _, _, _, hf, _, words, _, fields, rfl⟩, rfl⟩ := h
  refine ⟨?_, array_size words fields, ?_⟩
  · simp only [rootAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hr
    grind only [array_size, Abi.Program.normalized]
  · simp only [fixedProgramsAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hf
    grind only [array_size, Abi.Program.normalized]

theorem submitted {data : ByteArray} {p : Abi.Program} (selected : program data = some p)
    (ok : returned data) :
    ∃ raw b, proof data = some raw ∧ raw.decode = some b ∧ accepts p p b := by
  rw [returned, selected, Option.any_some] at ok
  obtain ⟨msg, sent, ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨delegated, hp, ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨b, read, ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨raw, claim, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨sameProof, sameKey⟩ := forward_exact sent claim
  rw [sameKey, selected] at hp
  cases hp
  exact ⟨raw, b, sameProof, read, ok⟩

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
  obtain ⟨raw, b, sameProof, read, ok⟩ := submitted selected ok
  obtain ⟨out, replay, same, accepted⟩ := accepted_implies_verifyTerminal pin ok
  refine ⟨b, out, by rw [RawProof.exact read, sameProof], ?_, replay, same, accepted⟩
  rw [decode, sameProof, matchesKey, selected, guard, ite_eq_left rfl]
  exact read

end ZkSolidity.Calldata
