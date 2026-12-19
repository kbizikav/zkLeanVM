module

public import ZkGuest.ReaderCoeff

@[expose] public section

/-! The last fold consumes four grinding rounds, eight coefficients, a query nonce and three plain rounds. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {src fs root target mid after new last : F}
  {ch claim final endValue cs pts vals : F} {weights : List EF} {s : Whir.St}

def CheckedWeight (history : History) (challenges : List EF) (value claim : EF) : Prop :=
  ∃ tail w n, weightSum liftConfig history challenges = pure (tail, w, n) ∧ claim = w * value

def lastCells : ℕ := foldCells 4 13 + (40 + (workCells 24 + foldCells 3 0))

theorem last_span {paths : List MerkleOpening} (h : Prepared m s 4 src fs root target weights)
    (sc : Span m fs mid false false (foldCells 4 13)
      (verifySumcheck Poseidon.permute (ef m target) 4 2 13) (efs m ch 4, ef m claim))
    (coeff : Span m mid after false true 40 (nextEFs Poseidon.permute 8) (efs m cs 8))
    (queries : WithOpenings m after new true false (workCells 24) paths
      (whirQueries Poseidon.permute (cells m root 8) 20 (paramsAt 4) false 4 3 (efs m ch 4))
      (answers m pts vals 3 9))
    (matchesFinal : finalChecks (efs m cs 8) (answers m pts vals 3 9) = pure PUnit.unit)
    (plain : Span m new last false false (foldCells 3 0)
      (verifySumcheck Poseidon.permute (ef m claim) 3 2 0) (efs m final 3, ef m endValue))
    (ok : CheckedWeight (s.2.2.2.2.2.1 ++ [(weights, s.2.2.2.1)])
      (s.2.2.2.2.2.2 ++ efs m ch 4 ++ efs m final 3)
      (evalMultilinearByCoeffs (efs m cs 8) (efs m final 3).reverse) (ef m endValue)) :
    WithOpenings m src last false false lastCells paths (whirLast liftConfig s) () := by
  obtain ⟨gamma, draw, combined⟩ := h.draw
  rw [whirLast, ← bind_assoc, ← Nat.zero_add lastCells]
  refine draw.noOpenings.bind ?_
  rw [show liftConfig.nRounds = 4 from rfl, combined]
  have vars : s.1 = 7 := h.vars
  have domain : s.2.1 = 24 := h.domain
  simp only [finishWhir, vars, domain, h.root_eq, show liftConfig.nRounds = 4 from rfl,
    show liftConfig.factorAt 4 = 4 from rfl, show liftConfig.rounds[4]! = paramsAt 4 from rfl,
    show (paramsAt 4).foldingPowBits = 13 from rfl, show 7 - 4 = 3 from rfl,
    show 24 - 4 = 20 from rfl, show 2 ^ (3 : ℕ) = (8 : ℕ) from rfl,
    show (4 ≤ 7 ∧ 4 ≤ (24 : ℕ)) = True from eq_true (by decide),
    decide_true, show ((4 : ℕ) == 0) = false from rfl,
    show (require true : VerifierM Id Unit) = pure () from rfl, pure_bind]
  refine sc.noOpenings.bind (k := 40 + (workCells 24 + foldCells 3 0)) ?_
  refine coeff.noOpenings.bind (k := workCells 24 + foldCells 3 0) ?_
  refine queries.finish (k := foldCells 3 0) ?_
  rw [matchesFinal, pure_bind]
  refine plain.noOpenings.bind (k := 0) ?_
  obtain ⟨tail, w, n, sum, eq⟩ := ok
  rw [sum, pure_bind, eq, beq_self_eq_true]
  exact (Span.result ()).noOpenings

end ZkGuest.Reader
