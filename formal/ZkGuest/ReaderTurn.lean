module

public import ZkGuest.ReaderWhirParams

@[expose] public section

/-! One iteration of the plain WHIR verifier ends just before the duplex for the next batch. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {i : ℕ} {s : Whir.St} {src fs root target mid after new : F}
  {ch claim r pt ev qs folds : F} {weights : List EF}

def afterTurn (m : Memory) (i : ℕ) (s : Whir.St) (weights : List EF)
    (ch claim r pt ev qs folds : F) : Whir.St :=
  (varsAt (i + 1), domainAt (i + 1), ef m claim,
    nextBatch m (varsAt (i + 1)) (paramsAt i).numQueries r pt ev qs folds,
    parsedAt m (varsAt (i + 1)) r pt ev, s.2.2.2.2.2.1 ++ [(weights, s.2.2.2.1)],
    s.2.2.2.2.2.2 ++ efs m ch (factorAt i))

theorem turn_span {paths : List MerkleOpening} (lt : i < 4) (zero : cells m 8 8 = List.replicate 8 0)
    (h : Prepared m s i src fs root target weights)
    (sc : Summed m (GRound Poseidon.permute m 2 (paramsAt i).foldingPowBits)
      (natToF (factorAt i)) fs target mid claim ch)
    (commit : Committed Poseidon.permute m 1 mid after r pt ev)
    (queries : WithOpenings m after new true false (workCells (paramsAt i).queryPowBits) paths
      (whirQueries Poseidon.permute (cells m root 8) (heightAt i) (paramsAt i) (i == 0)
        (factorAt i) (varsAt (i + 1)) (efs m ch (factorAt i)))
      (answers m qs folds (varsAt (i + 1)) (paramsAt i).numQueries)) :
    WithOpenings m src new false false (turnCells i) paths (whirTurn liftConfig i s)
      (.yield (afterTurn m i s weights ch claim r pt ev qs folds)) := by
  obtain ⟨bound, _, _, left, one, domain⟩ := turn_dimensions lt
  have small : factorAt i < P := by interval_cases i <;> decide
  have check := folding_span zero (fun h => h) small sc
  apply h.turn
  have cut : (if i = 0 then liftConfig.rsDomainInitialReductionFactor else 1) = 1 := by
    split <;> rfl
  have ood := (turn_matches lt).2.2.2.2.2
  simp only [continueWhir, h.vars, h.domain, h.root_eq,
    show liftConfig.factorAt i = factorAt i from rfl, show liftConfig.rounds[i]! = paramsAt i from rfl,
    cut, ood, left, decide_eq_true bound, decide_eq_true one, domain,
    show (require true : VerifierM Id Unit) = pure () from rfl, pure_bind]
  refine check.noOpenings.bind ?_
  refine (commitment_span zero commit (varsAt (i + 1))).noOpenings.bind ?_
  exact queries.finish (k := 0) (Span.result _).noOpenings

theorem prepared_next {pw dest out : F} {sponge : F}
    (zero : cells m 8 8 = List.replicate 8 0)
    (perm : cells m sponge 16 = Guest.duplex Poseidon.permute (cells m 8 8) (cells m new 16))
    (ptr : cell m (sponge + 16) = cell m (new + 16))
    (addr : dest = pw + 5)
    (pow : Powers m ((paramsAt i).numQueries + 1 + 1) (sponge + 8) pw)
    (sum : ef m out = ef m claim + (dotSum m false ev dest 1 +
      dotSum m false folds (dest + 5 * natToF 1) (paramsAt i).numQueries)) :
    Prepared m (afterTurn m i s weights ch claim r pt ev qs folds) (i + 1) new sponge r out
      (efs m dest ((paramsAt i).numQueries + 1)) := by
  refine ⟨rfl, rfl, rfl, ef m (sponge + 8), ?_, ?_⟩
  · rw [batchDraw]
    exact (advanceSpan zero perm ptr).start squeeze
  · rw [sum, addr]
    exact next_combination _ pow

end ZkGuest.Reader
