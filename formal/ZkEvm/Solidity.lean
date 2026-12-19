module

public import ZkEvm.Sampling
public import ZkEvm.Parts
public import ZkSolidity.Transcript
public import ZkSolidity.Codec

@[expose] public section

/-! # Connecting the optimized sampler, digests and packed words to the Solidity model -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal ZkSolidity.Transcript

theorem unpack_valid {w : Word} (valid : validW w) :
    ∃ e, ZkSolidity.Codec.unpack w.toNat = some e ∧ w = packed e := by
  obtain ⟨e, rfl⟩ := validW_packed valid
  rw [packed_toNat]
  exact ⟨e, ZkSolidity.Codec.unpack_pack e, rfl⟩

theorem digest_matches_source {R : Array UInt8 → Prop} {env : Env} {m : Machine}
    {p : Word} {xs : List F} (array : Arr m p (xs.map fun x => BitVec.ofNat 256 x.val)) :
    SCall R env fun_digest [p] m fun result t =>
      ZkSolidity.Digest.valid xs ∧ result = [ZkSolidity.Digest.word xs] ∧ t = m := by
  apply fun_digest_spec array
  intro len limbs
  have valid : ZkSolidity.Digest.valid xs := by
    simpa [ZkSolidity.Digest.valid, len, List.all_eq_true] using limbs
  refine ⟨valid, congrArg (fun w => [w]) ?_, rfl⟩
  have same : ZkSolidity.Digest.value xs.reverse = pack4 xs := by
    rw [ZkSolidity.Digest.value, List.foldr_reverse]
    rfl
  have bound := pack4_lt xs limbs
  rw [len] at bound
  apply BitVec.eq_of_toNat_eq
  rw [ZkSolidity.Digest.word_exact valid, same, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

variable {α β : Type}

private def OnTranscript (p : ZkSolidity.Action α) (q : KM Id α) : Prop :=
  ∀ ⦃s x t⦄, runK q s = some (x, t) → ∀ bytes, p.run ⟨s, bytes⟩ = some (x, ⟨t, bytes⟩)

private theorem OnTranscript.bind {p : ZkSolidity.Action α} {q : KM Id α}
    {f : α → ZkSolidity.Action β} {g : α → KM Id β} (h : OnTranscript p q)
    (next : ∀ x, OnTranscript (f x) (g x)) : OnTranscript (p >>= f) (q >>= g) := by
  intro s x t run bytes
  rw [runK_bind] at run
  obtain ⟨⟨a, u⟩, hit, rest⟩ := Option.bind_eq_some_iff.mp run
  exact ZkSolidity.run_bind.mpr ⟨a, _, h hit bytes, next a rest bytes⟩

private theorem OnTranscript.pure (x : α) : OnTranscript (pure x) (pure x) := by
  intro s a t run bytes
  change some (x, s) = some (a, t) at run
  cases run
  rfl

private theorem byte_step : OnTranscript (nextByte keccak256) (drawByte khash) := by
  intro s a t run bytes
  simp only [drawByte, runK_bind] at run
  have getS : runK get s = some (s, s) := rfl
  rw [getS, Option.bind_some] at run
  by_cases h : s.remaining = 0
  · rw [ite_eq_left h] at run
    change some ((keccak256 s.input).getD 31 0,
      {s with input := keccak256 s.input, output := keccak256 s.input, remaining := 31}) = some (a, t) at run
    cases run
    simp only [StateT.run, nextByte, h, ↓reduceIte]
  · rw [ite_eq_right h] at run
    change some (s.output.getD (s.remaining-1) 0,
      {s with remaining := s.remaining-1}) = some (a, t) at run
    cases run
    simp only [StateT.run, nextByte, h, ↓reduceIte]

private theorem word_step : OnTranscript (sampleWord keccak256) (drawU32 khash) :=
  byte_step.bind fun _ => byte_step.bind fun _ =>
    byte_step.bind fun _ => byte_step.bind fun _ => .pure _

private theorem coefficient_step (n : Nat) :
    OnTranscript (coefficient keccak256 n) (drawBaseFuel khash n) := by
  induction n with
  | zero =>
    intro s x t run
    rw [drawBaseFuel, runK_failure] at run
    cases run
  | succ n ih =>
    rw [coefficient, drawBaseFuel]
    apply word_step.bind
    intro w
    dsimp only
    split
    · exact .pure _
    · exact ih

private theorem sample_step :
    OnTranscript (sample keccak256) (do
      let a ← drawBase khash
      let b ← drawBase khash
      let c ← drawBase khash
      let d ← drawBase khash
      let e ← drawBase khash
      pure ⟨a,b,c,d,e⟩) :=
  (coefficient_step _).bind fun _ => (coefficient_step _).bind fun _ =>
    (coefficient_step _).bind fun _ => (coefficient_step _).bind fun _ =>
      (coefficient_step _).bind fun _ => .pure _

theorem sample_of_five {s t : KState} {x : EF}
    (h : runK (drawBases (2^20) 5) s = some (x.toList, t)) (bytes : List UInt8) :
    (sample keccak256).run ⟨s, bytes⟩ = some (x, ⟨t, bytes⟩) := by
  apply sample_step _ bytes
  change runK (drawBases (2^20) (0+1+1+1+1+1)) s = _ at h
  simp only [drawBases, bind_assoc, pure_bind] at h
  simp only [drawBase, runK_bind] at h ⊢
  obtain ⟨⟨a, s₁⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b, s₂⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c, s₃⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d, s₄⟩, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨e, s₅⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
  change some ([a,b,c,d,e], s₅) = some (x.toList, t) at h
  cases x
  simp only [EF.toList, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h
  rcases h with ⟨⟨rfl, rfl, rfl, rfl, rfl, _⟩, rfl⟩
  simp only [ha, hb, hc, hd, he, Option.bind_some]
  rfl

/-- All three optimizer profiles return the model's exact packed element and
transcript state. Their reads cannot depend on the Merkle byte stream. -/
theorem sampler_matches_source {R : Array UInt8 → Prop} {env : Env} {m : Machine}
    {ch : Word} {s : KState} {g : Fun} (hr : KRel m ch s)
    (which : g = fun_sampleExt5Packed ∨ g = fun_sampleExt5Packed_b ∨ g = fun_sampleExt5Packed_c)
    (bytes : List UInt8) :
    SCall R env g [ch] m fun words m' =>
      ∃ e t, words = [packed e] ∧
        (sample keccak256).run ⟨s, bytes⟩ = some (e, ⟨t, bytes⟩) ∧
        KRel m' ch t ∧ Step m m' ch := by
  rcases which with rfl | rfl | rfl
  · exact fun_sampleExt5Packed_spec hr fun _ _ _ _ _ _ _ h rel step =>
      ⟨_, _, rfl, sample_of_five h bytes, rel, step⟩
  · exact fun_sampleExt5Packed_b_spec hr fun _ _ _ _ _ _ _ h rel step =>
      ⟨_, _, rfl, sample_of_five h bytes, rel, step⟩
  · exact fun_sampleExt5Packed_c_spec hr fun _ _ _ _ _ _ _ h rel step =>
      ⟨_, _, rfl, sample_of_five h bytes, rel, step⟩

end ZkEvm
