module

public import ZkGuest.ReaderSpan
public import ZkGuest.Resume

@[expose] public section

/-! The line opening at the start of the masked quotient. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def lineData (m : Memory) (f : F) : LineData :=
  (efs m (cell m (f + 14)) 32, ef m (cell m (f + 15)), efs m (cell m (f + 18)) 64)

def lineCells : ℕ := 5 * 32 + 5 * 64

variable {m : Memory} {fs f fp : F} {program : Program} {x cap : List F}

theorem Masked.LineAt.run (h : Masked.LineAt Poseidon.permute m fs f) :
    Span m fs (cell m (f + 17)) false true lineCells topLine (lineData m f) ∧
    InN m (cell m (fs + 16)) lineCells := by
  obtain ⟨t, ⟨sent, first⟩, ⟨values, second⟩⟩ := h
  constructor
  · rw [topLine, lineData, t]
    refine (receive (n := 32) (k := 19) rfl sent (by intros; omega)).bind (k := 320) ?_
    refine squeeze.start ?_
    refine (receive (n := 64) (k := 39) rfl values (by intros; omega)).bind (k := 0) ?_
    exact Span.result _
  · rw [values.1, sent.2.2, sent.1] at second
    rw [sent.1] at first
    exact inN_append first second

def afterLine (m : Memory) (fp : F) (cap : List F) (k : LineTail) (proof : Proof) :=
  (k (commitmentAt m fp true) (padAt m true fp) (gammaAt m true fp)
    (betaAt m true fp) (lineData m (lineFrame m fp))).run
      { State.start cap proof with
        sponge := cells m (cell m (lineFrame m fp + 17)) 16
        rateFresh := true
        offset := 16 + lineCells }

def AtLine (m : Memory) (fp : F) (program : Program) (x cap : List F) (k : LineTail) : Prop :=
  Aligned m true fp program x cap (cells m (cell m (fp + 6)) 16) (throughLine k) ∧
  m.readSlice (cell m (fp + 6)) (16 + lineCells) =
    some (cells m (cell m (fp + 6)) (16 + lineCells)) ∧
  cell m (cell m (lineFrame m fp + 17) + 16) = cell m (fp + 6) + natToF (16 + lineCells) ∧
  ∀ (proof : Proof) suffix, proof.transcript.toList =
    cells m (cell m (fp + 6)) (16 + lineCells) ++ suffix →
    (verifyExecutionM (m := Id) Poseidon.permute (row stepConfig) (some stepProfile)
      program.bytecode x proof).run (State.start [] proof) = afterLine m fp cap k proof

theorem Header.line (h : Header Poseidon.permute m true fp)
    (width : program.bytecode.length = 2 ^ 21)
    (eq : capacityFor stepProfile program = some (cells m (cell m (fp + 3)) 8))
    (zero : cells m 8 8 = List.replicate 8 0) (start : LogUpStart Poseidon.permute m true fp) :
    ∃ k, AtLine m fp program (cells m (cell m (fp + 2)) 8) (cells m (cell m (fp + 3)) 8) k := by
  have hk : Continuation true program.bytecode (cells m (cell m (fp + 2)) 8)
      (fun w => beforeLogUp true (Masked.throughGkr program.bytecode (cells m (cell m (fp + 2)) 8) w)) :=
    continuation_staged true width (length_cells _ _ _)
  obtain ⟨k, eqk⟩ := throughGkr_line program.bytecode (cells m (cell m (fp + 2)) 8)
  rw [eqk] at hk
  have align := h.align width eq zero start.1 hk
  have data : Masked.LineAt Poseidon.permute m (betaState m true fp) (lineFrame m fp) := start.top_line
  obtain ⟨replay, valid⟩ := data.run
  have pos : cell m (betaState m true fp + 16) = cell m (fp + 6) + natToF 16 := align.1
  refine ⟨k, align, ?_, ?_, fun proof suffix ht => ?_⟩
  · rw [pos] at valid
    have first := ((readSlice_eq_some m _ _ _).mp h.read_slice).1
    exact (readSlice_eq_some m _ _ _).mpr ⟨inN_append first valid, rfl⟩
  · rw [replay.1, pos, add_assoc, ← natToF_add]
  · rw [cells_add m _ 16 lineCells, List.append_assoc, ← pos] at ht
    refine (align.2.2 proof _ ht).trans ?_
    let s : State := { State.start (cells m (cell m (fp + 3)) 8) proof with
      sponge := cells m (betaState m true fp) 16, rateFresh := false, offset := 16 }
    have run := replay.2 s suffix rfl rfl (by
      change proof.transcript.toList.drop 16 = _
      rw [ht, drop_cells_append])
    change ((topLine >>= _) : VerifierM Id Unit).run s = _
    rw [StateT.run_bind, run, pure_bind]
    rfl

def LineGap (m : Memory) (fp : F) (program : Program) (x cap : List F) : Prop :=
  ∃ k, AtLine m fp program x cap k ∧
    ∀ (proof : Proof) suffix, proof.transcript.toList =
      cells m (cell m (fp + 6)) (16 + lineCells) ++ suffix →
      (afterLine m fp cap k proof).run = none

theorem AtLine.gap {k : LineTail} (h : AtLine m fp program x cap k)
    (missing : ¬ ∃ proof, verifier (m := Id) Poseidon.permute (row stepConfig)
      (some stepProfile) program x proof = true) : LineGap m fp program x cap := by
  refine ⟨k, h, fun proof suffix ht => ?_⟩
  rw [← h.2.2.2 proof suffix ht]
  by_contra ne
  exact missing ⟨proof, Option.isSome_iff_ne_none.mpr ne⟩

end ZkGuest.Reader
