module

public import ZkSolidity.Replay
public import ZkSolidity.Digest

@[expose] public section

/-!
# Transcript and challenger operations

Offsets count four-byte words. The submission decoder checks the little-endian
representation, so padding is the only additional check when taking a slice.
-/

namespace ZkSolidity.Transcript

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

def observe (scalars : List F) : Action Unit :=
  if scalars.isEmpty then pure ()
  else modify fun s => { s with tr := { s.tr with
    input := s.tr.input ++ scalars.flatMap leBytes, remaining := 0 } }

def duplex : Action Unit := observe (List.replicate 8 0)

def padded (n : Nat) : Nat := ((n + 7) >>> 3) <<< 3

def readWords (count : Nat) : Action (List F) := fun s =>
  let stop := s.tr.offset + padded count
  let words := (s.tr.transcript.extract s.tr.offset stop).toList
  if stop ≤ s.tr.transcript.size ∧ (words.drop count).all (· == 0) then
    some (words.take count, { s with tr := { s.tr with offset := stop } })
  else none

def read (count : Nat) : Action (List F) := do
  let words ← readWords count
  observe words
  pure words

def readExtension (count : Nat) : Action (List EF) := do
  pure (embedEF (← read (count * 5)))

def readDigest : Action (List F) := do
  let limbs ← read 8
  expect (Digest.valid limbs)
  pure limbs

def nextByte (hash : Hash) : Action UInt8 := fun s =>
  let tr := s.tr
  if tr.remaining = 0 then
    let digest := hash tr.input
    some (digest.getD 31 0, {s with tr := {tr with
      input := digest, output := digest, remaining := 31}})
  else
    let i := tr.remaining - 1
    some (tr.output.getD i 0, {s with tr := {tr with remaining := i}})

def sampleWord (hash : Hash) : Action Nat := do
  let b₀ ← nextByte hash
  let b₁ ← nextByte hash
  let b₂ ← nextByte hash
  let b₃ ← nextByte hash
  pure (b₀.toNat + 256 * b₁.toNat + 65536 * b₂.toNat + 16777216 * b₃.toNat)

def coefficient (hash : Hash) : Nat → Action F
  | 0 => failure
  | n + 1 => do
    let candidate := (← sampleWord hash) % 2 ^ 31
    if candidate < P then pure (natToF candidate) else coefficient hash n

-- BEGIN solc (tools/gen_solidity.py)
def drawLimit : Nat := 0x100000
-- END solc

/-- The bound is per coefficient, including its successful draw. -/
def sample (hash : Hash) : Action EF := do
  let draw := coefficient hash drawLimit
  pure ⟨← draw, ← draw, ← draw, ← draw, ← draw⟩

def sampleMany (hash : Hash) (count : Nat) : Action (List EF) :=
  (List.range count).mapM fun _ => sample hash

def sampleBits (hash : Hash) (bits : Nat) : Action Nat := do
  if bits = 0 then return 0
  expect (bits < 256 && 2 ^ bits ≤ P)
  pure ((← sampleWord hash) % 2 ^ bits)

def grinding (hash : Hash) (bits : Nat) : Action Unit := do
  if bits ≠ 0 then
    let _ ← read 1
    expect ((← sampleBits hash bits) == 0)

theorem observe_sim (xs : List F) : Sim (observe xs) (absorb xs) := by
  unfold observe absorb
  split
  · exact Sim.pure ()
  intro s a t run
  rw [StateT.run_modify] at run
  cases run
  exact ⟨[], by simp, fun _ => rfl⟩

theorem duplex_sim : Sim duplex absorbZeros := observe_sim _

theorem padded_eq (n : Nat) : padded n = (n + rate - 1) / rate * rate := by
  rw [padded, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, rate]
  rfl

private theorem run_get (s : KState) : runK get s = some (s, s) := rfl

private theorem run_set (u s : KState) : runK (set u) s = some (PUnit.unit, u) := rfl

theorem readWords_sim (n : Nat) : Sim (readWords n) (readRaw n) := by
  intro s a t run
  simp only [StateT.run, readWords] at run
  split at run
  · rename_i h
    cases run
    refine ⟨[], by simp, fun tail => ?_⟩
    simp only [readRaw, runK_bind, run_get, Option.bind_some, List.nil_append, runK_check,
      ← padded_eq, h.2, h.1, decide_true, ↓reduceIte, run_set, runK_pure]
  · cases run

theorem readWords_length {s t : State} {xs : List F} {n : Nat}
    (run : (readWords n).run s = some (xs, t)) : xs.length = n := by
  simp only [StateT.run, readWords] at run
  split at run
  · rename_i h
    cases run
    rw [List.length_take, Array.length_toList, Array.size_extract, Nat.min_eq_left h.1,
      Nat.add_sub_cancel_left, padded_eq, rate]
    omega
  · cases run

theorem read_sim (n : Nat) : Sim (read n) (readBase n) :=
  (readWords_sim n).bind fun xs => (observe_sim xs).bind fun _ => Sim.pure xs

theorem read_length {s t : State} {xs : List F} {n : Nat}
    (run : (read n).run s = some (xs, t)) : xs.length = n := by
  obtain ⟨ys, u, read, rest⟩ := run_bind.mp run
  obtain ⟨_, v, _, eq⟩ := run_bind.mp rest
  cases eq
  exact readWords_length read

theorem readExtension_sim (n : Nat) : Sim (readExtension n) (readEFs n) := by
  rw [readExtension, Nat.mul_comm n]
  exact (read_sim _).bind fun _ => Sim.pure _

theorem readDigest_sim : Sim readDigest readRoot := by
  unfold readDigest readRoot
  apply (read_sim 8).bind
  intro limbs
  apply Sim.requireLeft
  intro h
  apply Sim.requireRight
  · unfold Digest.valid at h
    rw [decode240, ite_eq_left h]
    rfl
  exact Sim.pure _

theorem nextByte_sim (hash : Hash) : Sim (nextByte hash) (drawByte (hashK hash)) := by
  intro s a t run
  simp only [StateT.run, nextByte] at run
  split at run <;> rename_i h <;> cases run <;>
    refine ⟨[], by simp, fun tail => ?_⟩ <;>
    simp only [drawByte, runK_bind, run_get, Option.bind_some, h, ↓reduceIte] <;> rfl

theorem sampleWord_sim (hash : Hash) : Sim (sampleWord hash) (drawU32 (hashK hash)) :=
  (nextByte_sim hash).bind fun _ => (nextByte_sim hash).bind fun _ =>
  (nextByte_sim hash).bind fun _ => (nextByte_sim hash).bind fun _ => Sim.pure _

theorem coefficient_sim (hash : Hash) (fuel : Nat) :
    Sim (coefficient hash fuel) (drawBaseFuel (hashK hash) fuel) := by
  induction fuel with
  | zero => exact Sim.failure _
  | succ n ih =>
    rw [coefficient, drawBaseFuel]
    apply (sampleWord_sim hash).bind
    intro word
    dsimp only
    split
    · exact Sim.pure _
    · exact ih

private theorem drawEF_eq (hash : Hash) :
    drawEF (hashK hash) = (do
      let draw := drawBase (hashK hash)
      pure ⟨← draw, ← draw, ← draw, ← draw, ← draw⟩) := by
  simp only [drawEF, drawEFs, show List.range (5 * 1) = [0,1,2,3,4] from rfl,
    List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, embedEF]

theorem sample_sim (hash : Hash) : Sim (sample hash) (drawEF (hashK hash)) := by
  rw [drawEF_eq]
  have h : Sim (coefficient hash (2 ^ 20)) (drawBase (hashK hash)) :=
    coefficient_sim hash _
  exact h.bind fun _ => h.bind fun _ => h.bind fun _ => h.bind fun _ =>
    h.bind fun _ => Sim.pure _

private theorem drawEFs_succ (hash : Hash) (n : Nat) :
    drawEFs (hashK hash) (n + 1) = (do
      let first ← drawEF (hashK hash)
      let rest ← drawEFs (hashK hash) n
      pure (first :: rest)) := by
  rw [drawEF_eq, drawEFs, show 5 * (n + 1) = 5 + 5 * n by omega, List.range_add,
    List.mapM_append, List.mapM_map]
  simp only [show List.range 5 = [0,1,2,3,4] from rfl,
    List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, List.cons_append, List.nil_append,
    embedEF, drawEFs, Function.comp_def]

theorem sampleMany_sim (hash : Hash) (n : Nat) :
    Sim (sampleMany hash n) (drawEFs (hashK hash) n) := by
  induction n with
  | zero =>
    simp only [sampleMany, drawEFs, Nat.mul_zero, List.range_zero, List.mapM_nil,
      pure_bind, embedEF]
    exact Sim.pure _
  | succ n ih =>
    rw [drawEFs_succ, sampleMany, Nat.add_comm n 1, List.range_add, List.mapM_append,
      List.mapM_map]
    simp only [show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil,
      bind_assoc, pure_bind, List.cons_append, List.nil_append, Function.comp_def]
    exact (sample_sim hash).bind fun _ => ih.bind fun _ => Sim.pure _

theorem sampleBits_sim (hash : Hash) {bits : Nat} (h : 0 < bits) :
    Sim (sampleBits hash bits) (do pure ((← drawU32 (hashK hash)) % 2 ^ bits)) := by
  rw [sampleBits, ite_eq_right (Nat.ne_of_gt h)]
  exact Sim.requireLeft _ fun _ => (sampleWord_sim hash).bind fun _ => Sim.pure _

theorem grinding_sim (hash : Hash) (bits : Nat) :
    Sim (grinding hash bits) (checkPow (hashK hash) bits) := by
  by_cases h : bits = 0
  · simp [grinding, checkPow, h, Sim.pure]
  simp only [grinding, h, ne_eq, not_false_eq_true, ↓reduceIte, checkPow,
    read, sampleBits, bind_assoc, pure_bind]
  apply (readWords_sim _).bind
  intro words
  apply (observe_sim _).bind
  intro _
  exact Sim.requireLeft _ fun _ => (sampleWord_sim hash).bind fun _ => Sim.check _

end ZkSolidity.Transcript
