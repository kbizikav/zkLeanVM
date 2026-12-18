module

public import ZkGuest.ReaderMaskedAir

@[expose] public section

/-! Every continuation starts at the masked WHIR opening. The prefix fixes all 43 relations and the padding weights at the active cursor. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def openingOffset := airOffset + airSize

theorem openingOffset_eq : openingOffset = 10600 := by rw [openingOffset, airOffset_eq]; rfl

def resumeOpening (m : Memory) (fp : F) (cap : List F) (l : Ledger) (proof : Proof) :=
  (opening (commitmentAt m fp true) (padAt m true fp) (output m fp l, l)).run
    { State.start cap proof with
      sponge := cells m (cell m (fp + 16016)) 16, rateFresh := false, offset := openingOffset }

structure AtOpening (m : Memory) (fp : F) (program : Program) (x cap : List F) (l : Ledger) : Prop where
  state : LedgerAt m fp 43 1768 l
  padWeight : padDot (pad m (cell m (fp + 123))) (finishOut l (eta m fp)).1 =
    0 - fieldAt m fp 16044
  read : m.readSlice (cell m (fp + 6)) openingOffset = some (cells m (cell m (fp + 6)) openingOffset)
  cursor : cell m (cell m (fp + 16016) + 16) = cell m (fp + 6) + natToF openingOffset
  replay : ∀ (proof : Proof) suffix, proof.transcript.toList =
    cells m (cell m (fp + 6)) openingOffset ++ suffix →
    (verifyExecutionM (m := Id) Poseidon.permute (row stepConfig) (some stepProfile)
      program.bytecode x proof).run (State.start [] proof) =
        resumeOpening m fp cap l proof

variable {m : Memory} {fp : F} {g : Fraction × Ledger} {n d : Affine} {l : Ledger}
    {program : Program} {x cap : List F}

theorem AtAir.opening (a : AtAir m fp program x cap g n d)
    (h : MaskedAir.Checked Poseidon.permute m fp)
    (zeros : cells m 8 8 = List.replicate 8 0) (input : cells m (cell m (fp + 2)) 8 = x) :
    ∃ l, AtOpening m fp program x cap l := by
  have prior : LedgerAt m fp 41 1356 (afterComparisons g n d) :=
    ⟨rfl, a.checked, local_comparisons a.sums a.buses.ready⟩
  obtain ⟨l, state, bounds, read⟩ := air_span zeros h a.pointers prior input
  refine ⟨l, state, (finish_values h.batch state).2.2, ?_, ?_, fun proof suffix ht => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, size, _⟩ := h.columns.1.2.link.1
    have left := ((readSlice_eq_some m _ _ _).mp a.read).1
    rw [a.cursor, add_assoc, ← natToF_add] at bounds
    have pre := between_reads size (by rw [airOffset_eq]; decide)
      left bounds (by rw [airOffset_eq]; decide) (by decide)
    rw [openingOffset, airSize, ← Nat.add_assoc]
    exact (readSlice_eq_some m _ _ _).mpr ⟨inN_append pre bounds, rfl⟩
  · exact read.1.trans (by rw [a.cursor, add_assoc, ← natToF_add]; rfl)
  · rw [openingOffset, cells_add m _ airOffset airSize, List.append_assoc, ← a.cursor] at ht
    refine (a.replay proof _ ht).trans ?_
    let s : State := { State.start cap proof with
      sponge := cells m (cell m (fp + 15523)) 16, rateFresh := true, offset := airOffset }
    have run := read.2 s suffix rfl rfl (by
      change proof.transcript.toList.drop airOffset = _
      rw [ht, drop_cells_append])
    rw [resumeAir, afterColumns, StateT.run_bind, run, pure_bind]
    rfl

def OpeningGap (m : Memory) (fp : F) (program : Program) (x cap : List F) : Prop :=
  ∃ l, AtOpening m fp program x cap l ∧ ∀ (proof : Proof) suffix,
    proof.transcript.toList = cells m (cell m (fp + 6)) openingOffset ++ suffix →
    (resumeOpening m fp cap l proof).run = none

theorem AtOpening.gap (h : AtOpening m fp program x cap l)
    (missing : ¬ ∃ proof, verifier (m := Id) Poseidon.permute (row stepConfig)
      (some stepProfile) program x proof = true) : OpeningGap m fp program x cap := by
  refine ⟨l, h, fun proof suffix ht => ?_⟩
  rw [← h.replay proof suffix ht]
  by_contra ne
  exact missing ⟨proof, Option.isSome_iff_ne_none.mpr ne⟩

end ZkGuest.Reader.Masked
