module

public import ZkGuest.ReaderAirFinal

@[expose] public section

/-! The unmasked proof reaches the public memory sample and the opening of the stacked polynomial. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {program : Program} {x cap : List F}

def openData (m : Memory) (fp : F) : OpenData :=
  (airPoint m fp, airValues m fp, rowCells m fp 4813 3)

def airCells := airRoundCells + airValueCells
def openOffset := checkOffset + airCells

theorem open_size : openOffset = 9264 := rfl

set_option maxRecDepth 4000 in
theorem public_sample (zeros : cells m 8 8 = List.replicate 8 0)
    (p15 : Rec15.Post Poseidon.permute m fp) (p16 : Rec16.Post Poseidon.permute m fp) :
    Span m (cell m (fp + 4785)) (cell m (fp + 4812)) true false 0
      (sampleEFs Poseidon.permute 3) (rowCells m fp 4813 3) := by
  obtain ⟨src, draw⟩ := afterFacts p15 209
  rw [src, p16.1, p16.2.1] at draw
  exact squeezeMany (n := 3) (k := 1) zeros (by decide) draw

theorem air_read {opened : F → Prop} (post : Rec.Spec Poseidon.permute m opened fp)
    (zeros : cells m 8 8 = List.replicate 8 0) (zero : ef m 8 = 0) (one : ef m 32 = 1) :
    InN m (cell m (cell m (fp + 4552) + 16) + natToF airRoundCells) airValueCells ∧
    Span m (cell m (fp + 4552)) (cell m (fp + 4812)) true false airCells
      (readAir (gammaAt m false fp) (betaAt m false fp) (columnsAt m fp)) (openData m fp) := by
  obtain ⟨p1, p2, p3, _, _, p6, p7, _, _, _, _, _, _, p14, p15, p16, _⟩ := post
  have w := weights one p1 p2
  have sc := air_rounds w zero p1 p2 p3 p7 p14
  obtain ⟨bounds, cols⟩ := air_values p14 p15
  have eq := air_final w zero p1 p2 p3 p6 p14 p15
  refine ⟨by rw [← sc.1]; exact bounds, ?_⟩
  unfold readAir
  refine sc.bind (k := airValueCells) ?_
  refine cols.bind (k := 0) ?_
  simp only [eq, beq_self_eq_true, show (require true : VerifierM Id Unit) = pure () from rfl,
    pure_bind]
  exact (public_sample zeros p15 p16).start (Span.result _)

def atOpening (m : Memory) (fp : F) (x cap : List F) (proof : Proof) :=
  (whirTail x (commitmentAt m fp false) (columnsAt m fp) (openData m fp)).run
    { State.start cap proof with
      sponge := cells m (cell m (fp + 4812)) 16, rateFresh := false, offset := openOffset }

structure AtOpening (m : Memory) (fp : F) (program : Program) (x cap : List F) : Prop where
  columns : Columns m fp program x cap (checkAir x)
  slice : m.readSlice (cell m (fp + 6)) openOffset = some (cells m (cell m (fp + 6)) openOffset)
  read : Span m (cell m (fp + 4552)) (cell m (fp + 4812)) true false airCells
    (readAir (gammaAt m false fp) (betaAt m false fp) (columnsAt m fp)) (openData m fp)
  cursor : cell m (cell m (fp + 4812) + 16) = cell m (fp + 6) + natToF openOffset
  replay : ∀ (proof : Proof) suffix,
    proof.transcript.toList = cells m (cell m (fp + 6)) openOffset ++ suffix →
    (verifyExecutionM (m := Id) Poseidon.permute (row liftConfig) (some liftProfile)
      program.bytecode x proof).run (State.start [] proof) = atOpening m fp x cap proof

def OpeningGap (m : Memory) (fp : F) (program : Program) (x cap : List F) : Prop :=
  ColumnGap m fp program x cap ∧ AtOpening m fp program x cap ∧
    ∀ (proof : Proof) suffix,
      proof.transcript.toList = cells m (cell m (fp + 6)) openOffset ++ suffix →
      (atOpening m fp x cap proof).run = none

theorem Columns.opening {opened : F → Prop}
    (h : Columns m fp program x cap (checkAir x))
    (post : Rec.Spec Poseidon.permute m opened fp) (size : m.size ≤ 2 ^ 26)
    (zeros : cells m 8 8 = List.replicate 8 0) (zero : ef m 8 = 0) (one : ef m 32 = 1) :
    AtOpening m fp program x cap := by
  obtain ⟨bounds, read⟩ := air_read post zeros zero one
  refine ⟨h, ?_, read, ?_, fun proof suffix ht => ?_⟩
  · have left := ((readSlice_eq_some m _ _ _).mp h.slice).1
    rw [h.cursor, add_assoc, ← natToF_add] at bounds
    have pre := between_reads size (by decide) left bounds (by decide) (by decide)
    rw [openOffset, airCells, ← Nat.add_assoc]
    exact (readSlice_eq_some m _ _ _).mpr ⟨inN_append pre bounds, rfl⟩
  · rw [read.1, h.cursor, add_assoc, ← natToF_add]
    rfl
  · rw [openOffset, cells_add m _ checkOffset airCells, List.append_assoc, ← h.cursor] at ht
    refine (h.replay proof _ ht).trans ?_
    let s : State := { State.start cap proof with
      sponge := cells m (cell m (fp + 4552)) 16, rateFresh := true, offset := checkOffset }
    have run := read.2 s suffix rfl rfl (by
      change proof.transcript.toList.drop checkOffset = _
      rw [ht, drop_cells_append])
    unfold atAir checkAir
    rw [StateT.run_bind, run, pure_bind]
    rfl

theorem AtOpening.gap (h : AtOpening m fp program x cap)
    (missing : ¬ ∃ proof, verifier (m := Id) Poseidon.permute (row liftConfig)
      (some liftProfile) program x proof = true) :
    OpeningGap m fp program x cap := by
  refine ⟨h.columns.gap missing, h, fun proof suffix ht => ?_⟩
  rw [← h.replay proof suffix ht]
  by_contra ne
  exact missing ⟨proof, Option.isSome_iff_ne_none.mpr ne⟩

end ZkGuest.Reader
