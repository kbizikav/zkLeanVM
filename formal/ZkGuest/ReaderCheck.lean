module

public import ZkGuest.ReaderCompare

@[expose] public section

/-! The unmasked verifier passes both GKR comparisons on every completion of the same prefix. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def checkOffset : ℕ := busOffset + columnCells

def atAir (m : Memory) (fp : F) (cap : List F) (k : AirTail) (proof : Proof) :=
  (k (commitmentAt m fp false) (gammaAt m false fp) (betaAt m false fp)
    (columnsAt m fp)).run { State.start cap proof with
      sponge := cells m (cell m (fp + 4552)) 16, rateFresh := true, offset := checkOffset }

structure Columns (m : Memory) (fp : F) (program : Program) (x cap : List F)
    (k : AirTail) : Prop where
  buses : Buses m fp program x cap (throughColumns program.bytecode k)
  slice : m.readSlice (cell m (fp + 6)) checkOffset = some (cells m (cell m (fp + 6)) checkOffset)
  read : Span m (cell m (fp + 70)) (cell m (fp + 4552)) false true columnCells
    (columnRead m fp program) (reported m fp program)
  passed : (reported m fp program).2 = (busClaims m fp).2.2
  cursor : cell m (cell m (fp + 4552) + 16) = cell m (fp + 6) + natToF checkOffset
  replay : ∀ (proof : Proof) suffix,
    proof.transcript.toList = cells m (cell m (fp + 6)) checkOffset ++ suffix →
    (verifyExecutionM (m := Id) Poseidon.permute (row liftConfig) (some liftProfile)
      program.bytecode x proof).run (State.start [] proof) = atAir m fp cap k proof

def ColumnGap (m : Memory) (fp : F) (program : Program) (x cap : List F) : Prop :=
  BusGap m fp program x cap ∧ Columns m fp program x cap (checkAir x) ∧
    ∀ (proof : Proof) suffix,
      proof.transcript.toList = cells m (cell m (fp + 6)) checkOffset ++ suffix →
      (atAir m fp cap (checkAir x) proof).run = none

variable {m : Memory} {fp : F} {program : Program} {x cap : List F} {k : AirTail}

theorem accept_columns (eq : (reported m fp program).2 = (busClaims m fp).2.2)
    (w : WhirCommitment) (gamma : EF) (beta : List EF) :
    afterColumns k w gamma beta (busClaims m fp) (reported m fp program) =
      k w gamma beta (columnsAt m fp) := by
  unfold afterColumns
  rw [eq, beq_self_eq_true, beq_self_eq_true]
  change (pure () >>= fun _ => pure (columnsAt m fp) >>= k w gamma beta) = _
  rw [pure_bind, pure_bind]

theorem Buses.columns {opened : F → Prop}
    (h : Buses m fp program x cap (throughColumns program.bytecode k))
    (post : Rec.Spec Poseidon.permute m opened fp) (width : program.bytecode.length = 2 ^ 21)
    (zero : ef m 8 = 0) (one : ef m 32 = 1) :
    Columns m fp program x cap k := by
  obtain ⟨right, read⟩ := column_span post width
  have pos := h.2.2.2.1
  have eq := compared post zero one h.1
  refine ⟨h, ?_, read, eq, ?_, fun proof suffix ht => ?_⟩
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
    dsimp only
    rw [accept_columns eq]
    rfl

theorem Columns.gap (h : Columns m fp program x cap (checkAir x))
    (missing : ¬ ∃ proof, verifier (m := Id) Poseidon.permute (row liftConfig)
      (some liftProfile) program x proof = true) :
    ColumnGap m fp program x cap := by
  refine ⟨h.buses.gap missing, h, fun proof suffix ht => ?_⟩
  rw [← h.replay proof suffix ht]
  by_contra ne
  exact missing ⟨proof, Option.isSome_iff_ne_none.mpr ne⟩

end ZkGuest.Reader
