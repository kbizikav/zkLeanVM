module

public import ZkSolidity.Transcript
public import ZkLeanVM.Terminal.Run

@[expose] public section

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

/-- Length checks depend only on the value returned by a terminal step. -/
theorem Replays.terminal_run {α : Type} {p : Action α} {q : KM Id α}
    (replay : Replays p q) {s t : State} {x : α} (run : p.run s = some (x, t)) :
    ∃ u v, ZkLeanVM.Ret q u x v := by
  obtain ⟨_, _, ok⟩ := replay run
  exact ⟨_, _, ok []⟩

namespace Transcript

theorem observe_replays (xs : List F) : Replays (observe xs) (absorb xs) := by
  unfold observe absorb
  split
  · exact Replays.pure ()
  intro s a t run
  rw [StateT.run_modify] at run
  cases run
  exact ⟨[], by simp, fun _ => rfl⟩

theorem duplex_replays : Replays duplex absorbZeros := observe_replays _

theorem padded_eq (n : Nat) : padded n = (n + rate - 1) / rate * rate := by
  rw [padded, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, rate]
  rfl

theorem readWords_replays (n : Nat) : Replays (readWords n) (readRaw n) := by
  intro s a t run
  simp only [StateT.run, readWords] at run
  split at run
  · rename_i h
    cases run
    refine ⟨[], by simp, fun tail => ?_⟩
    simp only [readRaw, runK_bind, runK_get, Option.bind_some, List.nil_append, runK_need,
      ← padded_eq, h.2, h.1, decide_true, ↓reduceIte, runK_set, runK_pure]
  · cases run

theorem read_replays (n : Nat) : Replays (read n) (readBase n) :=
  (readWords_replays n).bind fun xs => (observe_replays xs).bind fun _ => Replays.pure xs

theorem readExtension_replays (n : Nat) : Replays (readExtension n) (readEFs n) := by
  rw [readExtension, Nat.mul_comm n]
  exact (read_replays _).bind fun _ => Replays.pure _

theorem read_length {s t : State} {xs : List F} {n : Nat}
    (run : (read n).run s = some (xs, t)) : xs.length = n := by
  obtain ⟨_, _, ok⟩ := (read_replays n).terminal_run run
  exact ret_readBase ok

theorem readExtension_length {s t : State} {xs : List EF} {n : Nat}
    (run : (readExtension n).run s = some (xs, t)) : xs.length = n := by
  obtain ⟨_, _, ok⟩ := (readExtension_replays n).terminal_run run
  exact ret_readEFs ok

theorem readDigest_replays : Replays readDigest readRoot := by
  unfold readDigest readRoot
  apply (read_replays 8).bind
  intro limbs
  apply Replays.sourceGuard
  intro h
  apply Replays.terminalGuard
  · unfold Digest.valid at h
    rw [decode240, ite_eq_left h]
    rfl
  exact Replays.pure _

theorem nextByte_replays (hash : Hash) : Replays (nextByte hash) (drawByte (hashK hash)) := by
  intro s a t run
  simp only [StateT.run, nextByte] at run
  split at run <;> rename_i h <;> cases run <;>
    refine ⟨[], by simp, fun tail => ?_⟩ <;>
    simp only [drawByte, runK_bind, runK_get, Option.bind_some, h, ↓reduceIte] <;> rfl

theorem sampleWord_replays (hash : Hash) : Replays (sampleWord hash) (drawU32 (hashK hash)) :=
  (nextByte_replays hash).bind fun _ => (nextByte_replays hash).bind fun _ =>
  (nextByte_replays hash).bind fun _ => (nextByte_replays hash).bind fun _ => Replays.pure _

theorem coefficient_replays (hash : Hash) (fuel : Nat) :
    Replays (coefficient hash fuel) (drawBaseFuel (hashK hash) fuel) := by
  induction fuel with
  | zero => exact Replays.failure _
  | succ n ih =>
    rw [coefficient, drawBaseFuel]
    apply (sampleWord_replays hash).bind
    intro word
    dsimp only
    split
    · exact Replays.pure _
    · exact ih

private theorem drawEF_eq (hash : Hash) :
    drawEF (hashK hash) = (do
      let draw := drawBase (hashK hash)
      pure ⟨← draw, ← draw, ← draw, ← draw, ← draw⟩) := by
  simp only [drawEF, drawEFs, show List.range (5 * 1) = [0,1,2,3,4] from rfl,
    List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, embedEF]

theorem sample_replays (hash : Hash) : Replays (sample hash) (drawEF (hashK hash)) := by
  rw [drawEF_eq]
  have h : Replays (coefficient hash (2 ^ 20)) (drawBase (hashK hash)) :=
    coefficient_replays hash _
  exact h.bind fun _ => h.bind fun _ => h.bind fun _ => h.bind fun _ =>
    h.bind fun _ => Replays.pure _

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

theorem sampleMany_replays (hash : Hash) (n : Nat) :
    Replays (sampleMany hash n) (drawEFs (hashK hash) n) := by
  induction n with
  | zero =>
    simp only [sampleMany, drawEFs, Nat.mul_zero, List.range_zero, List.mapM_nil,
      pure_bind, embedEF]
    exact Replays.pure _
  | succ n ih =>
    rw [drawEFs_succ, sampleMany, Nat.add_comm n 1, List.range_add, List.mapM_append,
      List.mapM_map]
    simp only [show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil,
      bind_assoc, pure_bind, List.cons_append, List.nil_append, Function.comp_def]
    exact (sample_replays hash).bind fun _ => ih.bind fun _ => Replays.pure _

theorem sampleMany_length {hash : Hash} {n : Nat} {xs : List EF}
    {s t : State} (run : (sampleMany hash n).run s = some (xs, t)) : xs.length = n := by
  obtain ⟨_, _, ok⟩ := (sampleMany_replays hash n).terminal_run run
  exact ret_drawEFs _ ok

theorem sampleBits_replays (hash : Hash) {bits : Nat} (h : 0 < bits) :
    Replays (sampleBits hash bits) (do pure ((← drawU32 (hashK hash)) % 2 ^ bits)) := by
  rw [sampleBits, ite_eq_right (Nat.ne_of_gt h)]
  exact Replays.sourceGuard _ fun _ => (sampleWord_replays hash).bind fun _ => Replays.pure _

theorem grinding_replays (hash : Hash) (bits : Nat) :
    Replays (grinding hash bits) (checkPow (hashK hash) bits) := by
  by_cases h : bits = 0
  · simp [grinding, checkPow, h, Replays.pure]
  simp only [grinding, h, ne_eq, not_false_eq_true, ↓reduceIte, checkPow,
    read, sampleBits, bind_assoc, pure_bind]
  apply (readWords_replays _).bind
  intro words
  apply (observe_replays _).bind
  intro _
  exact Replays.sourceGuard _ fun _ => (sampleWord_replays hash).bind fun _ => Replays.check _

end Transcript

end ZkSolidity
