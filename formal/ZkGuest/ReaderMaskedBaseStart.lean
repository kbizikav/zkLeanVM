module

public import ZkGuest.ReaderMaskedToBase
public import ZkGuest.ReaderMaskedToRounds

@[expose] public section

/-! At the base case both scalar and authentication prefixes are fixed. The replay identity allows arbitrary remaining proof data. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

def whirFrame (m : Memory) (fp : F) := cell m (fp + 17877)
def baseOffset := openingOffset + 576
theorem baseOffset_eq : baseOffset = 11176 := by
  unfold baseOffset
  exact (congrArg (· + 576) openingOffset_eq).trans (by decide +kernel)

def entry (m : Memory) (fp : F) (l : Ledger) := startRelation m fp l (openingAlpha m fp)

def baseCursor (m : Memory) (fp : F) := slot m (whirFrame m fp) 316

def resumeBase (m : Memory) (fp : F) (l : Ledger) (p : Saved m (whirFrame m fp))
    (proof : Proof) (rest : List MerkleOpening) :=
  (baseCase stepConfig (p.finalState (entry m fp l)) >>= fun _ => fullyConsumed).run
    ⟨cells m (baseCursor m fp) 16, false, proof.transcript, baseOffset, rest⟩

structure AtBase (m : Memory) (fp : F) (program : Program) (x cap : List F) (l : Ledger)
    (p : Saved m (whirFrame m fp)) : Prop where
  rounds : AtRounds m fp program x cap l
  point : (p.finalState (entry m fp l)).2.1.challenges = efs m (cell m (fp + 17873)) 22
  cursor : cell m (baseCursor m fp + 16) = cell m (fp + 6) + natToF baseOffset
  replay : ∃ paths, ∀ (proof : Proof) suffix rest, proof.transcript.toList =
      cells m (cell m (fp + 6)) baseOffset ++ suffix → proof.openings = paths ++ rest →
    (verifyExecutionM (m := Id) Poseidon.permute (row stepConfig) (some stepProfile)
      program.bytecode x proof).run (State.start [] proof) = resumeBase m fp l p proof rest

variable {m : Memory} {fp : F} {x cap : List F} {l : Ledger} {program : Program}

private theorem split_data {n k : ℕ} {a : F} {xs suffix : List F}
    (data : xs = cells m a (n + k) ++ suffix) :
    xs = cells m a n ++ (cells m (a + natToF n) k ++ suffix) := by
  rw [data, cells_add, List.append_assoc]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem AtRounds.base (h : AtRounds m fp program x cap l)
    (call : PadWeights.Call.Post Poseidon.permute m fp)
    (zeros : cells m 8 8 = List.replicate 8 0) :
    ∃ p, AtBase m fp program x cap l p := by
  obtain ⟨fs, root, arg, verified, _, point, _⟩ := call
  have batches := verified.batches
  let r := entry m fp l
  have claim : r.target = ef m (slot m (whirFrame m fp) 4) := by
    change r.target = ef m (cell m (cell m (fp + 17877) + 4))
    rw [arg]
    exact h.target
  obtain ⟨p, paths, pos, run⟩ := to_base (r := r) zeros batches rfl claim
  change cell m (baseCursor m fp + 16) =
    cell m (cell m (cell m (fp + 17877) + 2) + 16) + natToF 576 at pos
  rw [fs, h.cursor, add_assoc, ← natToF_add] at pos
  have pt : cell m (fp + 17873) = whirFrame m fp + 10 := point.symm.trans batches.1.1
  refine ⟨p, h, by rw [pt]; exact p.point batches rfl, pos, paths, ?_⟩
  intro proof suffix rest data openings
  replace data := split_data (n := openingOffset) (k := 576) data
  rw [h.replay proof _ data]
  let s : State := { State.start cap proof with
    sponge := cells m (cell m (fp + 16050)) 16, rateFresh := false, offset := openingOffset }
  have st : slot m (cell m (fp + 17877)) 2 = cell m (fp + 16050) := fs
  have rd := run s suffix rest (by rw [st])
    rfl (by
      change proof.transcript.toList.drop openingOffset =
        cells m (cell m (slot m (cell m (fp + 17877)) 2 + 16)) 576 ++ suffix
      rw [data, drop_cells_append, st, h.cursor])
    openings
  rw [show slot m (cell m (fp + 17877)) 3 = _ from root] at rd
  change ((openRounds stepConfig (cells m (cell m (fp + 100)) 8) r >>= fun _ =>
    fullyConsumed).run s) = _
  rw [base_split, bind_assoc, StateT.run_bind, rd, pure_bind]
  rfl

def BaseGap (m : Memory) (fp : F) (program : Program) (x cap : List F) : Prop :=
  ∃ l p, AtBase m fp program x cap l p ∧ ∃ paths, ∀ (proof : Proof) suffix rest,
    proof.transcript.toList = cells m (cell m (fp + 6)) baseOffset ++ suffix →
    proof.openings = paths ++ rest → (resumeBase m fp l p proof rest).run = none

theorem AtBase.gap {p : Saved m (whirFrame m fp)}
    (h : AtBase m fp program x cap l p)
    (missing : ¬ ∃ proof, verifier (m := Id) Poseidon.permute (row stepConfig)
      (some stepProfile) program x proof = true) : BaseGap m fp program x cap := by
  obtain ⟨paths, replay⟩ := h.replay
  refine ⟨l, p, h, paths, fun proof suffix rest data openings => ?_⟩
  rw [← replay _ _ _ data openings]
  by_contra ne
  exact missing ⟨proof, Option.isSome_iff_ne_none.mpr ne⟩

end ZkGuest.Reader.Masked
