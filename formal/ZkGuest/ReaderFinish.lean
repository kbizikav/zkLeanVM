module

public import ZkGuest.ReaderWhirRun

@[expose] public section

/-! Build one complete verifier proof from the recorded prefix, the final 624 cells and the extracted paths. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {x cap : List F} {program : Program}

theorem total_read : openOffset + whirCells = 9888 := by rw [open_size, whir_cells]

theorem AtOpening.accepts (h : AtOpening m fp program x cap)
    (whir : WithPaths m (cell m (fp + 4812)) (cell m (openingFrame m fp + 9)) false false
      whirCells (verifyWhir Poseidon.permute liftConfig (commitmentAt m fp false) (stack m fp x)) ()) :
    ∃ proof : Proof, proof.transcript.size = 9888 ∧
      verifier (m := Id) Poseidon.permute (row liftConfig) (some liftProfile) program x proof = true := by
  obtain ⟨_, paths, replay⟩ := whir
  let suffix := cells m (cell m (cell m (fp + 4812) + 16)) whirCells
  let proof : Proof := ⟨(cells m (cell m (fp + 6)) openOffset ++ suffix).toArray, paths⟩
  have transcript : proof.transcript.toList = cells m (cell m (fp + 6)) openOffset ++ suffix := by
    simp only [proof]
  have size : proof.transcript.size = openOffset + whirCells := by
    rw [Array.size_eq_length_toList, transcript, List.length_append, length_cells]
    exact congrArg (openOffset + ·) (length_cells _ _ _)
  let s : State := { State.start cap proof with
    sponge := cells m (cell m (fp + 4812)) 16,
    rateFresh := false, offset := openOffset }
  have run := replay s [] [] rfl rfl (by
    change proof.transcript.toList.drop openOffset = _
    rw [transcript, drop_cells_append, List.append_nil]) (by exact (List.append_nil _).symm)
  refine ⟨proof, size.trans total_read, ?_⟩
  change ((verifyExecutionM (m := Id) Poseidon.permute (row liftConfig) (some liftProfile)
    program.bytecode x proof).run (State.start [] proof)).run.isSome = true
  rw [h.replay proof suffix transcript]
  change (((verifyWhir (m := Id) Poseidon.permute liftConfig (commitmentAt m fp false)
    (stack m fp x) >>= fun _ => fullyConsumed).run s).run.isSome) = true
  rw [StateT.run_bind, run, pure_bind]
  have hs : s.transcript.size = s.offset + whirCells := size
  simp only [fullyConsumed, StateT.run_bind, StateT.run_get, pure_bind, shifted, hs,
    beq_self_eq_true, List.isEmpty_nil, Bool.and_self, require, ↓reduceIte, StateT.run_pure]
  rfl

def liftHeights : List (ℕ × ℕ × ℕ × F) :=
  [(20, 4, 10, 1364057261), (21, 4, 10, 1213133211),
   (22, 4, 10, 542991299), (23, 4, 10, 1760025929)]

theorem lift_heights : HeightsOk liftHeights := by
  intro H a c w mem
  simp only [liftHeights, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide +kernel

theorem AtOpening.complete {op : PlainOpens liftHeights}
    (h : AtOpening m fp program x cap)
    (post : Rec.Spec Poseidon.permute m (OpenedAt m op) fp)
    (input : cells m (cell m (fp + 2)) 8 = x) (zeros : cells m 8 8 = List.replicate 8 0)
    (zero : ef m 8 = 0) (one : ef m 32 = 1) :
    ∃ proof : Proof, proof.transcript.size = 9888 ∧
      verifier (m := Id) Poseidon.permute (row liftConfig) (some liftProfile) program x proof = true :=
  h.accepts (whir_read post input zeros zero one lift_heights)

end ZkGuest.Reader
