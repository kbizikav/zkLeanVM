module

public import ZkGuest.ReaderEquation

@[expose] public section

/-! The unmasked verifier reaches the comparison of the two GKR claims on every completion
of the actual in-bounds prefix. Those two equalities are separate obligations. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def checkOffset : ℕ := busOffset + columnCells

def atCheck (m : Memory) (fp : F) (cap : List F) (k : AirTail) (v : ColumnData) (proof : Proof) :=
  (afterColumns k (commitmentAt m fp false) (gammaAt m false fp) (betaAt m false fp)
    (busClaims m fp) v).run { State.start cap proof with
      sponge := cells m (cell m (fp + 4552)) 16, rateFresh := true, offset := checkOffset }

structure Columns (m : Memory) (fp : F) (program : Program) (x cap : List F)
    (k : AirTail) : Prop where
  buses : Buses m fp program x cap (throughColumns program.bytecode k)
  slice : m.readSlice (cell m (fp + 6)) checkOffset = some (cells m (cell m (fp + 6)) checkOffset)
  read : Span m (cell m (fp + 70)) (cell m (fp + 4552)) false true columnCells
    (columnRead m fp program) (reported m fp program)
  cursor : cell m (cell m (fp + 4552) + 16) = cell m (fp + 6) + natToF checkOffset
  replay : ∀ (proof : Proof) suffix,
    proof.transcript.toList = cells m (cell m (fp + 6)) checkOffset ++ suffix →
    (verifyExecutionM (m := Id) Poseidon.permute (row liftConfig) (some liftProfile)
      program.bytecode x proof).run (State.start [] proof) = atCheck m fp cap k (reported m fp program) proof

def ColumnGap (m : Memory) (fp : F) (program : Program) (x cap : List F) : Prop :=
  BusGap m fp program x cap ∧ ∃ k, Columns m fp program x cap k ∧
    ∀ (proof : Proof) suffix,
      proof.transcript.toList = cells m (cell m (fp + 6)) checkOffset ++ suffix →
      (atCheck m fp cap k (reported m fp program) proof).run = none

variable {m : Memory} {fp : F} {program : Program} {x cap : List F} {k : AirTail}

theorem Buses.columns {opened : F → Prop}
    (h : Buses m fp program x cap (throughColumns program.bytecode k))
    (post : Rec.Spec Poseidon.permute m opened fp) (width : program.bytecode.length = 2 ^ 21) :
    Columns m fp program x cap k := by
  obtain ⟨right, read⟩ := column_span post width
  have pos := h.2.2.2.1
  refine ⟨h, ?_, read, ?_, fun proof suffix ht => ?_⟩
  · have left := ((readSlice_eq_some m _ _ _).mp h.2.1).1
    rw [pos] at right
    exact (readSlice_eq_some m _ _ _).mpr ⟨inN_append left right, rfl⟩
  · rw [read.1, pos, add_assoc, ← natToF_add]
    rfl
  · rw [checkOffset, cells_add m _ busOffset columnCells, List.append_assoc, ← pos] at ht
    refine (h.2.2.2.2 proof _ ht).trans ?_
    let s : State := { State.start cap proof with
      sponge := cells m (cell m (fp + 70)) 16, rateFresh := false, offset := busOffset }
    have run := read.2 s suffix rfl rfl (by
      change proof.transcript.toList.drop busOffset = _
      rw [ht, drop_cells_append])
    unfold columnRead at run
    unfold atBuses throughColumns
    rw [StateT.run_bind, run, pure_bind]
    rfl

theorem Columns.gap (h : Columns m fp program x cap k)
    (missing : ¬ ∃ proof, verifier (m := Id) Poseidon.permute (row liftConfig)
      (some liftProfile) program x proof = true) :
    ColumnGap m fp program x cap := by
  refine ⟨h.buses.gap missing, k, h, fun proof suffix ht => ?_⟩
  rw [← h.replay proof suffix ht]
  by_contra ne
  exact missing ⟨proof, Option.isSome_iff_ne_none.mpr ne⟩

end ZkGuest.Reader
