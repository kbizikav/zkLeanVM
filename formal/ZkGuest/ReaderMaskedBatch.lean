module

public import ZkGuest.ReaderMaskedAirLine
public import ZkGuest.ReaderMaskedFinish
public import ZkGuest.ReaderWhirStart

@[expose] public section

/-! After the public memory sample the duplex provides the batching challenge. Both dot products must use that same sample. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {x : List F} {l : Ledger}

def publicPoint (m : Memory) (fp : F) := efs m (cell m (fp + 16007)) 3

def eta (m : Memory) (fp : F) := ef m (cell m (fp + 16016) + 8)

def statements (m : Memory) (fp : F) :=
  globalStatements 25 20 17 stepTables (columnsAt m fp) (scPoint m fp) (airForms m fp).1
    (publicPoint m fp) (fieldAt m fp 16010)

def output (m : Memory) (fp : F) (l : Ledger) : Output :=
  let (covector, _) := finishOut l (eta m fp)
  (statements m fp, covector.toList, 0 - fieldAt m fp 16038)

theorem public_value (h : MaskedAir.Batch.Post Poseidon.permute m fp)
    (input : cells m (cell m (fp + 2)) 8 = x) :
    fieldAt m fp 16010 = evalMultilinearByEvals (x.map EF.ofBase) (publicPoint m fp) := by
  obtain ⟨arg, table, out, value, eval, _⟩ := afterFacts h 4
  rw [arg, out] at table
  have eq : efs m (cell m (fp + 16009)) 8 = evalEq (publicPoint m fp) :=
    table.trans (eqTable_eval _)
  change ef m (cell m (fp + 16010)) = _
  rw [value, dotSum_of m (by decide) eval, base_dot, eq, input,
    dotProduct_evalEq _ _ (by rw [List.length_map, ← input, length_cells]; simp [publicPoint, efs])]

theorem finish_values (h : MaskedAir.Batch.Post Poseidon.permute m fp)
    (state : LedgerAt m fp 43 1768 l) :
    (finishOut l (eta m fp)).1.size = 1768 ∧
    (finishOut l (eta m fp)).2 = 0 - fieldAt m fp 16038 ∧
    padDot (pad m (cell m (fp + 123))) (finishOut l (eta m fp)).1 = 0 - fieldAt m fp 16044 := by
  obtain ⟨ptr, arg, powers, out, pc, c, pw, w⟩ := afterFacts h 13
  rw [arg, ptr, out] at powers
  have result := state.finish powers
  rw [← dotSum_of m (by decide) c, ← dotSum_of m (by decide) w, ← pc, ← pw] at result
  exact result

def finalDraw : VerifierM Id EF := do
  Verifier.duplex Poseidon.permute
  sampleEF Poseidon.permute

theorem batch_run (zeros : cells m 8 8 = List.replicate 8 0)
    (h : MaskedAir.Batch.Post Poseidon.permute m fp) :
    Span m (cell m (fp + 15911)) (cell m (fp + 16006)) true false 0 (sampleEFs Poseidon.permute 3)
      (publicPoint m fp) ∧
    Span m (cell m (fp + 16006)) (cell m (fp + 16016)) false false 0 finalDraw (eta m fp) := by
  obtain ⟨ptr, pos, tp, loc, _⟩ := afterFacts h 9
  obtain ⟨src, sample, dst, value, _⟩ := h
  rw [src, dst, value] at sample
  refine ⟨squeezeMany zeros rfl sample, ?_⟩
  have step := pos_duplex _ _ pos
  have cursor : cell m (cell m (fp + 16016) + 16) = cell m (cell m (fp + 16006) + 16) := by
    rw [ptr, add_assoc, show (16017 : F) + 16 = 16033 from rfl, loc, tp]
  rw [← ptr] at step
  exact (advanceSpan zeros step cursor).start squeeze

end ZkGuest.Reader.Masked
