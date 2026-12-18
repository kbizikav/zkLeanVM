module

public import ZkGuest.ReaderMaskedEntries
public import ZkGuest.ReaderMaskedWrites

@[expose] public section

/-! The host's equations and the guest's accumulators use the same table offsets and the same 82 masked input values. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup
open MaskedInput (execSlots extSlots permSlots)

variable {m : Memory} {fp : F} {p : Program}

theorem step_layout : layout 20 17 stepTables =
    (9469952, [("execution", 1572864), ("extension", 4194304), ("poseidon", 8388608)]) := by
  have order : sortTablesByHeight stepTables = stepTables := by
    apply List.mergeSort_of_pairwise
    simp [stepTables, tables, List.pairwise_cons]
  rw [layout, order]
  rfl

def total (m : Memory) (fp : F) (p : Program) (t : EF) :=
  memoryPart m fp t + codePart m fp p t +
    tablePart m fp t (execution m fp) executionTable execSlots +
    tablePart m fp t (extension m fp) extensionTable extSlots +
    tablePart m fp t (permutation m fp) poseidonTable permSlots +
    (0, mleOfZerosThenOnes 9469952 (point m fp))

set_option maxRecDepth 4500 in
set_option maxHeartbeats 800000 in
theorem computed_eq (t : EF) :
    (computedNum m fp (scale m fp t), computedDen m fp p.bytecode (scale m fp t)) =
      total m fp p t := by
  simp only [computedNum, computedDen, step_layout, total, tablePart, BusPoint.subtotal_eq]
  simp only [claimsNum, claimsDen, columnsAt, stepTables, tables, List.zip_cons_cons,
    List.zip_nil_left, List.map_cons, List.map_nil, tablesNum, tablesDen, memoryPart, memoryValue,
    codePart, firstTerm, coefficient, execution, extension, permutation, busesAt,
    Prod.mk_add_mk, sample_eval, add_zero, zero_add, mul_one, add_assoc]
  rfl

def Directories (m : Memory) (fp : F) :=
  directory m fp (execution m fp) ∧ directory m fp (extension m fp) ∧
    directory m fp (permutation m fp)

theorem Blocks.weights (b : Blocks m fp) (one : ef m 32 = 1) : Weights m fp :=
  ⟨one, b.memory.gamma, b.memory.beta, b.code.betaEnd⟩

set_option maxRecDepth 4000 in
theorem Blocks.sums (b : Blocks m fp) (w : Weights m fp) (writes : Writes m fp)
    (truth : Chain.trueOf p (readerClaim m fp)) :
    Directories m fp ∧ ∀ t, tally m fp t 15559 12588 15616 15609 = total m fp p t := by
  have count := b.memory.count
  have fromCode := b.code.prefixPoint
  obtain ⟨next, ex, e⟩ := TableData.result b.exec exec_entries w fromCode (b.code.step count)
  obtain ⟨next', ext, x⟩ := TableData.result b.ext ext_entries w fromCode next
  obtain ⟨_, perm, y⟩ := TableData.result b.perm perm_entries w fromCode next'
  refine ⟨⟨ex, ext, perm⟩, fun t => ?_⟩
  have r := y t
  change tally m fp t 15559 12588 15593 15609 = tally m fp t 12507 11130 12540 12556 + _ at r
  have q : tally m fp t 12507 11130 12540 12556 =
      tally m fp t 11049 10544 11082 11098 + _ := x t
  have l : tally m fp t 11049 10544 11082 11098 =
      tally m fp t 9773 9783 9838 9612 + _ := e t
  rw [total, ← b.memory.total w, ← b.code.total w p truth count, ← l, ← q, ← r]
  refine Prod.ext (add_zero _).symm ?_
  change ef m (fp + 15616) - t * ef m (fp + 15609) =
    (ef m (fp + 15593) - t * ef m (fp + 15609)) + _
  rw [writes.fill]
  ring

end ZkGuest.Reader.Masked
