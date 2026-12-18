module

public import ZkGuest.ReaderMaskedTop
public import ZkGuest.ReaderBuses

@[expose] public section

/-! The masked GKR cut includes the 16-cell header, all 19 layers and the next unread transcript position. The suffix is the concrete bus verifier. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open ZkStatement.Rpm

def offset : ℕ := 16 + readCost

theorem offset_eq : offset = 7792 := by rw [offset, read_size]

def rowAt (m : Memory) (fp : F) : MaskedLayer.Row :=
  ⟨cell m (fp + 9540), cell m (fp + 9542), ef m (cell m (fp + 9543)), ef m (cell m (fp + 9544)),
   ef m (cell m (fp + 9545)), ef m (cell m (fp + 9546))⟩

def Ready (m : Memory) (fp : F) (g : Fraction × Ledger) : Prop :=
  MatchRow m (cell m (fp + 123)) 24 (rowAt m fp) g.1.2 ∧ g.2.next = 1274 ∧
    recorded m (cell m (fp + 123)) (cell m (fp + 9084)) (cell m (fp + 9300)) 39
      (g.2.relations ++ [g.1.1]) ∧ Within g.2.next g.1.2 (g.2.relations ++ [g.1.1])

def resume (m : Memory) (fp : F) (program : Program) (x cap : List F) (g : Fraction × Ledger)
    (proof : Proof) :=
  (afterGkr program.bytecode x (commitmentAt m fp true) (padAt m true fp) (gammaAt m true fp)
    (betaAt m true fp) g).run { State.start cap proof with
      sponge := cells m (cell m (fp + 9540)) 16, rateFresh := false, offset := offset }

structure AtBuses (m : Memory) (fp : F) (program : Program) (x cap : List F)
    (g : Fraction × Ledger) : Prop where
  ready : Ready m fp g
  read : m.readSlice (cell m (fp + 6)) offset = some (cells m (cell m (fp + 6)) offset)
  cursor : cell m (cell m (fp + 9540) + 16) = cell m (fp + 6) + natToF offset
  replay : ∀ (proof : Proof) suffix, proof.transcript.toList =
    cells m (cell m (fp + 6)) offset ++ suffix →
    (verifyExecutionM (m := Id) Poseidon.permute (row stepConfig) (some stepProfile)
      program.bytecode x proof).run (State.start [] proof) = resume m fp program x cap g proof

variable {m : Memory} {fp : F} {program : Program} {x cap : List F}

theorem buses (h : Header Poseidon.permute m true fp) (width : program.bytecode.length = 2 ^ 21)
    (eq : capacityFor stepProfile program = some (cells m (cell m (fp + 3)) 8))
    (zeros : cells m 8 8 = List.replicate 8 0) (start : LogUpStart Poseidon.permute m true fp) :
    ∃ g, AtBuses m fp program (cells m (cell m (fp + 2)) 8) (cells m (cell m (fp + 3)) 8) g := by
  have hk : Continuation true program.bytecode (cells m (cell m (fp + 2)) 8)
      (fun w => beforeLogUp true (throughGkr program.bytecode (cells m (cell m (fp + 2)) 8) w)) :=
    continuation_staged true width (length_cells _ _ _)
  have align := h.align width eq zeros start.1 hk
  have link := start.link.1
  obtain ⟨zero, one, src, pads, rc, rw', post, fs, pt, nc, nw, dc, dw, size, beyond⟩ := link
  obtain ⟨out, l, valid, run⟩ := quotient_span zeros zero one post
  rw [src, fs] at run
  rw [Accepted, MaskedTop.result, pads, rc, rw', fs, pt, nc, nw, dc, dw] at valid
  have pos : cell m (betaState m true fp + 16) = cell m (fp + 6) + natToF 16 := align.1
  have dst : cell m (cell m (fp + 9540) + 16) = cell m (fp + 6) + natToF offset := by
    rw [run.1, pos, add_assoc, ← natToF_add]
    rfl
  rw [dst] at beyond
  refine ⟨(out, l), valid, ?_, dst, fun proof suffix ht => ?_⟩
  · exact (readSlice_eq_some m _ _ _).mpr
      ⟨between_reads size (by rw [offset_eq]; decide) h.1.2 beyond (by decide) (by decide), rfl⟩
  · rw [offset, cells_add m _ 16 readCost, List.append_assoc, ← pos] at ht
    refine (align.2.2 proof _ ht).trans ?_
    let s : State := { State.start (cells m (cell m (fp + 3)) 8) proof with
      sponge := cells m (betaState m true fp) 16, rateFresh := false, offset := 16 }
    have replay := run.2 s suffix rfl rfl (by
      change proof.transcript.toList.drop 16 = _
      rw [ht, drop_cells_append])
    change (((verifyGkrQuotientZk (m := Id) Poseidon.permute 24).run {} >>= _) :
      VerifierM Id Unit).run s = _
    rw [StateT.run_bind, replay, pure_bind]
    rfl

def Gap (m : Memory) (fp : F) (program : Program) (x cap : List F) : Prop :=
  ∃ g, AtBuses m fp program x cap g ∧ ∀ (proof : Proof) suffix,
    proof.transcript.toList = cells m (cell m (fp + 6)) offset ++ suffix →
    (resume m fp program x cap g proof).run = none

theorem AtBuses.gap {g : Fraction × Ledger} (h : AtBuses m fp program x cap g)
    (missing : ¬ ∃ proof, verifier (m := Id) Poseidon.permute (row stepConfig)
      (some stepProfile) program x proof = true) : Gap m fp program x cap := by
  refine ⟨g, h, fun proof suffix ht => ?_⟩
  rw [← h.replay proof suffix ht]
  by_contra ne
  exact missing ⟨proof, Option.isSome_iff_ne_none.mpr ne⟩

end ZkGuest.Reader.Masked
