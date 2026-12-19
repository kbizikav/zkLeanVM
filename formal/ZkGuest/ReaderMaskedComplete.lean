module

public import ZkGuest.ReaderMaskedBaseStart
public import ZkGuest.ReaderMaskedSpotRead

@[expose] public section

/-! Concatenate both scalar segments and both lists of authentication paths. The standalone Step verifier consumes the constructed proof completely. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches ZkLeanVM.Chain

variable {m : Memory} {fp : F} {x cap : List F} {l : Ledger} {program : Program}
  {p : Saved m (whirFrame m fp)}

theorem base_end {p : Saved m fp} {r : Relation} (h : RevealFresh.Checked Poseidon.permute m fp)
    (zeros : cells m 8 8 = List.replicate 8 0) (zero : ef m 8 = 0) (one : ef m 32 = 1)
    (init : r.challenges = []) (empty : r.masks = []) (eq : ReturnEq m fp r) :
    WithPaths m (slot m fp 316) (slot m fp 5) false false 6712
      (baseCase stepConfig (p.finalState r)) (fullPoint m fp) := by
  obtain ⟨fresh, spots, sum, weights⟩ := h.tail
  obtain ⟨_, _, _, _, _, _, _, dir, _⟩ := h.reveals
  have last := p.last_read zeros h.batches dir h.sums sum weights init empty eq
  exact base_read h.reveals empty (fresh_read zeros fresh
    (spots_read one zero zeros h.batches.1.2.2.1 dir spots empty last))

theorem AtBase.ending (h : AtBase m fp program x cap l p)
    (post : MaskedEnd.Checked Poseidon.permute m fp) (zeros : cells m 8 8 = List.replicate 8 0) :
    WithPaths m (baseCursor m fp) (slot m (whirFrame m fp) 5) false false 6712
      (baseCase stepConfig (p.finalState (entry m fp l))) (fullPoint m (whirFrame m fp)) := by
  obtain ⟨zero, one, _⟩ := post.inputs.air.columns.1.2.link.1
  obtain ⟨_, _, _, checked, _, point, w, v, y, _⟩ := post.call
  refine base_end checked zeros zero one rfl rfl ?_
  change ef m (cell m (whirFrame m fp + 9)) = ef m (cell m (whirFrame m fp + 8)) *
    (ef m (cell m (whirFrame m fp + 7)) +
      tW (entry m fp l).terms (efs m (cell m (whirFrame m fp + 6)) 25))
  rw [whirFrame, y, v, w, point]
  exact h.rounds.equation

theorem total_read : baseOffset + 6712 = 17888 := by rw [baseOffset_eq]

set_option maxRecDepth 6000 in
theorem AtBase.accepts (h : AtBase m fp program x cap l p)
    (post : MaskedEnd.Checked Poseidon.permute m fp) (zeros : cells m 8 8 = List.replicate 8 0) :
    ∃ proof : Proof, proof.transcript.size = 17888 ∧
      verifier (m := Id) Poseidon.permute (row stepConfig) (some stepProfile) program x proof = true := by
  obtain ⟨paths, replay⟩ := h.replay
  obtain ⟨rest, _, check⟩ := h.ending post zeros
  let suffix := cells m (cell m (baseCursor m fp + 16)) 6712
  let proof : Proof := ⟨(cells m (cell m (fp + 6)) baseOffset ++ suffix).toArray, paths ++ rest⟩
  have transcript : proof.transcript.toList = cells m (cell m (fp + 6)) baseOffset ++ suffix := by
    simp only [proof]
  have size : proof.transcript.size = baseOffset + 6712 := by
    rw [Array.size_eq_length_toList, transcript, List.length_append, length_cells]
    exact congrArg (baseOffset + ·) (length_cells _ _ _)
  let s : State := ⟨cells m (baseCursor m fp) 16, false, proof.transcript, baseOffset, rest⟩
  have run := check s [] [] rfl rfl (by
    change proof.transcript.toList.drop baseOffset = _
    rw [transcript, drop_cells_append, List.append_nil]) (by exact (List.append_nil _).symm)
  refine ⟨proof, size.trans total_read, ?_⟩
  change ((verifyExecutionM (m := Id) Poseidon.permute (row stepConfig) (some stepProfile)
    program.bytecode x proof).run (State.start [] proof)).run.isSome = true
  rw [replay proof suffix rest transcript rfl]
  change (((baseCase stepConfig (p.finalState (entry m fp l)) >>= fun _ => fullyConsumed).run s).run.isSome) = true
  rw [StateT.run_bind, run, pure_bind]
  have hs : s.transcript.size = s.offset + 6712 := size
  simp only [fullyConsumed, StateT.run_bind, StateT.run_get, pure_bind, shifted, hs,
    beq_self_eq_true, List.isEmpty_nil, Bool.and_self, require, ↓reduceIte, StateT.run_pure]
  rfl

theorem complete {e : Execution} {caller : Program} {pc : F} {c : BClaim}
    (h : Started Poseidon.permute caller pc true e fp cap x c)
    (width : program.bytecode.length = 2 ^ 21)
    (eq : capacityFor stepProfile program = some cap) (truth : trueOf program c)
    (zeros : cells e.memory 8 8 = List.replicate 8 0)
    (post : MaskedEnd.Checked Poseidon.permute e.memory fp) (ones : Ones e.memory) :
    ∃ proof : Proof, proof.transcript.size = 17888 ∧
      verifier (m := Id) Poseidon.permute (row stepConfig) (some stepProfile) program x proof = true := by
  obtain ⟨⟨_, _, hx, hc, claim⟩, head⟩ := h
  have read := buses head width (eq.trans (congrArg some hc.symm)) zeros post.inputs.air.columns.1.2
  rw [hx, hc] at read
  rw [← claim] at truth
  obtain ⟨_, afterGkr⟩ := read
  obtain ⟨_, _, air⟩ := afterGkr.columns post.inputs.air.columns width truth
  obtain ⟨_, opening⟩ := air.opening post.inputs.air zeros hx
  have rounds := opening.rounds post air.pointers zeros ones
  obtain ⟨_, base⟩ := rounds.base post.call zeros
  exact base.accepts post zeros

end ZkGuest.Reader.Masked
