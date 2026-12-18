module

public import ZkGuest.ReaderMaskedBatch

@[expose] public section

/-! The same transcript prefix determines the line, the public evaluation and both fields of the pad claim used in the opening. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {x : List F} {l : Ledger}

def batched (ss : List (Statement Affine)) (l : Ledger) (t : EF) : Output × Ledger :=
  ((ss, (finishOut l t).1.toList, (finishOut l t).2), l)

def addLine (claims : LogupClaims Affine) (beta ps : List EF) (sc : (List EF × Affine) × Ledger)
    (raw : List EF × EF × List EF) (pt : List EF) (x : List F) (t : EF) :=
  let j := sc.2.next
  let check := airFinalValue stepTables claims.gkrPoint sc.1.1 (evalEq beta) ps
  let forms := lineForms j (j + 174) 10 check raw.1 raw.2.1 raw.2.2
  let ss := globalStatements 25 20 17 stepTables claims sc.1.1 forms.1 pt
    (evalMultilinearByEvals (x.map EF.ofBase) pt)
  batched ss (finalLedger sc.2 sc.1.2 forms.2) t

theorem air_run (x : List F) (gamma : EF) (beta : List EF) (claims : LogupClaims Affine) (l : Ledger) :
    (air x gamma beta claims).run l = (do
      let a ← sampleEF Poseidon.permute
      let ps := powers a 145
      let sc ← (zkSumcheck Poseidon.permute 19 11 (airInitialSum claims gamma ps)).run l
      let raw ← lineRead 174 10
      let pt ← sampleEFs Poseidon.permute 3
      let t ← finalDraw
      pure (addLine claims beta ps sc raw pt x t)) := by
  simp only [air, line_run, finish, assertZero, modify, StateT.run_bind, StateT.run_modifyGet,
    StateT.run_monadLift, StateT.run_pure, StateT.run_get, monadLift_self, bind_assoc,
    pure_bind, finalDraw, addLine, batched, finalLedger, checkedLedger, finishOut, difference]

def airSize := sumCells 11 19 + lineSize

theorem air_span (zeros : cells m 8 8 = List.replicate 8 0)
    (h : MaskedAir.Checked Poseidon.permute m fp) (dir : Directories m fp)
    (prior : LedgerAt m fp 41 1356 l) (input : cells m (cell m (fp + 2)) 8 = x) :
    ∃ endLedger, LedgerAt m fp 43 1768 endLedger ∧
      InN m (cell m (cell m (fp + 15523) + 16) + natToF (sumCells 11 19)) lineSize ∧
      Span m (cell m (fp + 15523)) (cell m (fp + 16016)) true false airSize
        ((air x (gammaAt m true fp) (betaAt m true fp) (columnsAt m fp)).run l)
        (output m fp endLedger, endLedger) := by
  obtain ⟨last, mid, loc, value, middle, run⟩ := air_sum zeros h.columns h.initial dir prior
  obtain ⟨bounds, line⟩ := read_line h.line
  have state := ledger_line h.columns.2.1 dir h.initial h.line loc value middle
  obtain ⟨sample, draw⟩ := batch_run zeros h.batch
  rw [run.1] at bounds
  refine ⟨_, state, bounds, ?_⟩
  rw [air_run]
  refine squeeze.start (run.bind (k := lineSize) (line.bind (k := 0) ?_))
  refine sample.start (draw.start ?_)
  dsimp only [addLine]
  rw [middle.next, ← public_value h.batch input]
  change Span _ _ _ _ _ _ (pure (batched (statements m fp)
    (finalLedger mid last (airForms m fp).2) (eta m fp))) _
  rw [batched, (finish_values h.batch state).2.1]
  exact Span.result _

end ZkGuest.Reader.Masked
