module

public import ZkGuest.ReaderMaskedInitialWeight
public import ZkGuest.ReaderMaskedWhir

@[expose] public section

/-! The opening challenge changes the sponge without reading the transcript. It fixes the initial relation before any WHIR roots are read. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir

variable {m : Memory} {fp : F} {l : Ledger} {x cap : List F} {program : Program}

def startWhir (m : Memory) (fp : F) (l : Ledger) :=
  openRounds stepConfig (cells m (cell m (fp + 100)) 8)
    (startRelation m fp l (openingAlpha m fp))

def remaining (m : Memory) (fp : F) (l : Ledger) : VerifierM Id Unit := do
  let _ ← startWhir m fp l
  fullyConsumed

theorem opening_draw (zero : cells m 8 8 = List.replicate 8 0)
    (h : MaskedStart.Start.Post Poseidon.permute m fp) :
    Span m (cell m (fp + 16016)) (cell m (fp + 16050)) false false 0 finalDraw
      (openingAlpha m fp) := by
  obtain ⟨ptr, pos, tp, loc, _⟩ := h
  have step := pos_duplex _ _ pos
  have cursor : cell m (cell m (fp + 16050) + 16) = cell m (cell m (fp + 16016) + 16) := by
    rw [ptr, add_assoc, show (16051 : F) + 16 = 16067 from rfl, loc, tp]
  rw [← ptr] at step
  exact (advanceSpan zero step cursor).start squeeze

theorem opening_run (b : Blocks m fp) (h : MaskedAir.Batch.Post Poseidon.permute m fp)
    (state : LedgerAt m fp 43 1768 l) :
    opening (commitmentAt m fp true) (padAt m true fp) (output m fp l, l) =
      (do
        let a ← finalDraw
        let _ ← openRounds stepConfig (cells m (cell m (fp + 100)) 8) (startRelation m fp l a)
        fullyConsumed) := by
  change (verifyZkWhir (m := Id) Poseidon.permute stepConfig (cells m (cell m (fp + 100)) 8)
    (constants m fp) (some (padClaim m fp l)) >>= fun _ => fullyConsumed) = _
  have check (v : Bool) (ok : v = true) : (require v : VerifierM Id Unit) = pure () := by rw [ok]; rfl
  rw [whir_eq, show stepConfig.numVariables = 25 from rfl, (checks b).1, pad_shape state h]
  have dims : decide (stepConfig.firstFoldingFactor + stepConfig.maxNumVariablesToSendCoeffs ≤ 25) =
      true := rfl
  have cfg : (decide (stepConfig.subsequentFoldingFactor > 0) &&
      stepConfig.rounds.length == stepConfig.nRounds + 1) = true := rfl
  simp only [dims, cfg, check true rfl, finalDraw, pure_bind, bind_assoc]
  rfl

def resumeRounds (m : Memory) (fp : F) (cap : List F) (l : Ledger) (proof : Proof) :=
  (remaining m fp l).run { State.start cap proof with
    sponge := cells m (cell m (fp + 16050)) 16, rateFresh := false, offset := openingOffset }

structure AtRounds (m : Memory) (fp : F) (program : Program) (x cap : List F) (l : Ledger) : Prop where
  opening : AtOpening m fp program x cap l
  target : (startRelation m fp l (openingAlpha m fp)).target = fieldAt m fp 17856
  equation : fieldAt m fp 17876 = fieldAt m fp 17875 *
    (fieldAt m fp 17874 + tW (startRelation m fp l (openingAlpha m fp)).terms (foldPoint m fp))
  cursor : cell m (cell m (fp + 16050) + 16) = cell m (fp + 6) + natToF openingOffset
  replay : ∀ (proof : Proof) suffix, proof.transcript.toList =
    cells m (cell m (fp + 6)) openingOffset ++ suffix →
    (verifyExecutionM (m := Id) Poseidon.permute (row stepConfig) (some stepProfile)
      program.bytecode x proof).run (State.start [] proof) =
        resumeRounds m fp cap l proof

theorem AtOpening.rounds (a : AtOpening m fp program x cap l)
    (h : MaskedEnd.Checked Poseidon.permute m fp) (dir : Directories m fp)
    (zeros : cells m 8 8 = List.replicate 8 0) (ones : Ones m) :
    AtRounds m fp program x cap l := by
  have col := h.inputs.air.columns
  have b := col.2.1
  have draw := opening_draw zeros h.inputs.start
  refine ⟨a, (start_outputs b h.inputs a.state).1,
    total_weight b dir h a.state ones col.1.2.link.1.2.1, ?_, fun proof suffix ht => ?_⟩
  · rw [draw.1, natToF_zero, add_zero, a.cursor]
  rw [a.replay proof suffix ht]
  let s : State := { State.start cap proof with
    sponge := cells m (cell m (fp + 16016)) 16, rateFresh := false, offset := openingOffset }
  have run := draw.2 s (s.transcript.toList.drop s.offset) rfl rfl (by simp [cells])
  rw [resumeOpening, opening_run b h.inputs.air.batch a.state, StateT.run_bind, run, pure_bind]
  rfl

def RoundsGap (m : Memory) (fp : F) (program : Program) (x cap : List F) : Prop :=
  ∃ l, AtRounds m fp program x cap l ∧ ∀ (proof : Proof) suffix,
    proof.transcript.toList = cells m (cell m (fp + 6)) openingOffset ++ suffix →
    (resumeRounds m fp cap l proof).run = none

theorem AtRounds.gap (h : AtRounds m fp program x cap l)
    (missing : ¬ ∃ proof, verifier (m := Id) Poseidon.permute (row stepConfig)
      (some stepProfile) program x proof = true) : RoundsGap m fp program x cap := by
  refine ⟨l, h, fun proof suffix ht => ?_⟩
  rw [← h.replay proof suffix ht]
  by_contra ne
  exact missing ⟨proof, Option.isSome_iff_ne_none.mpr ne⟩

end ZkGuest.Reader.Masked
