module

public import ZkSolidity.Calldata
public import ZkLeanVM.Terminal.Bytes

@[expose] public section

/-!
# Forwarding the caller's calldata to LeanVmExecutionClaims

The helper copies the entire call after a new 68-byte head. Only the two
top-level offsets are rewritten. Reads below the tuples commute with this
translation, including reads from overlapping or non-canonical ABI tails.
-/

namespace ZkSolidity.Calldata

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

variable (head data : ByteArray) (p i n : Nat)

theorem bytes_shift : bytes (head ++ data) (head.size + p) n = bytes data p n := by
  simp only [bytes, ByteArray.size_append, Nat.add_assoc, Nat.add_le_add_iff_left,
    ByteArray.extract_append_size_add]

theorem word_shift : word (head ++ data) (head.size + p) i = word data p i := by
  rw [word, Nat.add_assoc, bytes_shift]
  rfl

theorem words_shift : words (head ++ data) (head.size + p) i n = words data p i n := by
  simp only [words, ByteArray.size_append, Nat.add_assoc, Nat.add_le_add_iff_left, word_shift]

theorem offset_shift :
    offset (head ++ data) (head.size + p) i = (offset data p i).map (head.size + ·) := by
  simp only [offset, word_shift, ByteArray.size_append, Nat.add_assoc, Nat.add_le_add_iff_left]
  cases word data p i with
  | none => rfl
  | some j =>
    by_cases h : j ≤ 2 ^ 64 - 1 ∧ p + j ≤ data.size <;> simp [h, guard]

theorem array_shift :
    arrayAt (head ++ data) (head.size + p) i = arrayAt data p i := by
  simp only [arrayAt, offset_shift]
  cases offset data p i with
  | none => rfl
  | some j => simp [word_shift, words_shift]

theorem bytesAt_shift :
    bytesAt (head ++ data) (head.size + p) i = bytesAt data p i := by
  simp only [bytesAt, offset_shift]
  cases offset data p i with
  | none => rfl
  | some j => simp [word_shift, Nat.add_assoc, bytes_shift]

theorem proofAt_shift :
    proofAt (head ++ data) (head.size + p) = proofAt data p := by
  simp only [proofAt, array_shift, word_shift, words_shift, bytesAt_shift]

private theorem shifted_bind {α : Type} (f : Nat → Nat) (a : Option Nat) (g : Nat → Option α) :
    (a.map f >>= g) = (a >>= fun x => g (f x)) := by cases a <;> rfl

theorem round_shift :
    roundAt (head ++ data) (head.size + p) = roundAt data p := by
  simp only [roundAt, word_shift]

theorem rounds_shift :
    roundsAt (head ++ data) (head.size + p) = roundsAt data p := by
  simp only [roundsAt, word_shift, ByteArray.size_append, Nat.add_assoc, Nat.add_le_add_iff_left,
    round_shift]

theorem schedule_shift :
    scheduleAt (head ++ data) (head.size + p) = scheduleAt data p := by
  simp only [scheduleAt, offset_shift, shifted_bind, word_shift, rounds_shift, Nat.add_assoc, round_shift]

theorem root_shift :
    rootAt (head ++ data) (head.size + p) = rootAt data p := by
  simp only [rootAt, offset_shift, shifted_bind, word_shift, words_shift, schedule_shift]

theorem fixed_shift :
    fixedProgramsAt (head ++ data) (head.size + p) = fixedProgramsAt data p := by
  simp only [fixedProgramsAt, words_shift, word_shift, array_shift]

theorem program_shift :
    programAt (head ++ data) (head.size + p) = programAt data p := by
  simp only [programAt, offset_shift, words_shift, root_shift, fixed_shift, shifted_bind]

theorem head_size (q : Nat) : (claimHead p q).size = 68 := by
  change (claimSelector ++ beOfNat 32 (64 + p) ++ beOfNat 32 (64 + q)).toArray.size = 68
  rw [List.size_toArray, List.length_append, List.length_append, length_beOfNat, length_beOfNat]
  rfl

private theorem prefix_bytes {a b : ByteArray} {start count : Nat}
    (fit : start + count ≤ a.size) :
    bytes (a ++ b) start count = some ((a.data.toList.drop start).take count) := by
  have good : start + count ≤ (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [bytes, guard, good, ↓reduceIte]
  have eq : (a ++ b).extract start (start + count) = a.extract start (start + count) := by
    rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le fit]
    rw [Nat.sub_eq_zero_of_le (show start ≤ a.size by omega), ByteArray.extract_same,
      ByteArray.append_empty]
  rw [eq, ByteArray.data_extract, Array.toList_extract]
  simp

theorem head_word₀ {q : Nat} (bound : 64 + p < 256 ^ 32) :
    word (claimHead p q ++ data) 4 0 = some (64 + p) := by
  have fit : 4 + 32 * 0 + 32 ≤ (claimHead p q).size := by rw [head_size]; decide
  rw [word, prefix_bytes fit]
  simp only [claimHead, List.toList_toArray, List.append_assoc]
  rw [List.drop_left' (show claimSelector.length = 4 + 32 * 0 from rfl),
    List.take_left' (length_beOfNat _ _)]
  change some (natOfBE (beOfNat 32 (64+p))) = _
  rw [natOfBE_beOfNat, Nat.mod_eq_of_lt bound]

theorem head_word₁ {q : Nat} (bound : 64 + q < 256 ^ 32) :
    word (claimHead p q ++ data) 4 1 = some (64 + q) := by
  have fit : 4 + 32 * 1 + 32 ≤ (claimHead p q).size := by rw [head_size]
  rw [word, prefix_bytes fit]
  simp only [claimHead, List.toList_toArray]
  have h : (claimSelector ++ beOfNat 32 (64+p)).length = 4 + 32 * 1 := by
    rw [List.length_append, length_beOfNat]; rfl
  rw [List.drop_left' h, List.take_of_length_le (length_beOfNat _ _).le]
  change some (natOfBE (beOfNat 32 (64+q))) = _
  rw [natOfBE_beOfNat, Nat.mod_eq_of_lt bound]

private theorem offset_parts {d : ByteArray} {b i ptr : Nat}
    (h : offset d b i = some ptr) :
    ∃ relative, word d b i = some relative ∧ relative ≤ 2^64 - 1 ∧ ptr = b + relative := by
  obtain ⟨r, w, rest⟩ := Option.bind_eq_some_iff.mp h
  by_cases fit : r ≤ 2^64 - 1 ∧ b + r ≤ d.size
  · simp only [guard, fit] at rest
    cases rest
    exact ⟨r, w, fit.1, rfl⟩
  simp only [guard, fit] at rest
  cases rest

private theorem pointer_bound {d : ByteArray} {ptr slot : Nat}
    (off : offset d 4 slot = some ptr) : 64 + ptr < 256 ^ 32 := by
  obtain ⟨_, _, limit, rfl⟩ := offset_parts off
  omega

private theorem relocated {m : ByteArray} {slot ptr relative : Nat}
    (read : word m 4 slot = some (64 + relative))
    (off : offset m 4 slot = some ptr) : ptr = 68 + relative := by
  obtain ⟨_, w, _, rfl⟩ := offset_parts off
  rw [read] at w
  cases w
  omega

/-- Both decoders see the very same tuples. This uses successful decoding in the
callee, so it needs no global bound on the length of a Lean byte array. -/
theorem forward_exact {d msg : ByteArray} {raw : RawProof}
    (sent : forward d = some msg) (read : claimProof msg = some raw) :
    proof d = some raw ∧ program msg = program d := by
  unfold forward at sent
  unfold claimProof at read
  obtain ⟨sel, hs, sent⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨_, valid, sent⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨p, hp, sent⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨q, hq, sent⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨p', hp', read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨q', hq', read⟩ := Option.bind_eq_some_iff.mp read
  cases sent
  have ep := relocated (head_word₀ d p (q := q) (pointer_bound hp)) hp'
  have eq := relocated (head_word₁ d p (q := q) (pointer_bound hq)) hq'
  rw [← head_size p q] at ep eq
  subst p' q'
  rw [proofAt_shift] at read
  constructor
  · rw [proof, hs, hq]
    exact Option.bind_eq_some_iff.mpr ⟨_, rfl, Option.bind_eq_some_iff.mpr
      ⟨_, valid, Option.bind_eq_some_iff.mpr ⟨q, rfl, read⟩⟩⟩
  simp only [program, hp', hp, Option.bind_eq_bind, Option.bind_some, program_shift]

end ZkSolidity.Calldata
