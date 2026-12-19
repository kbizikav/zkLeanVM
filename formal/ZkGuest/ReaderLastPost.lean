module

public import ZkGuest.ReaderLast

@[expose] public section

/-! Link the final four subroutines to the values returned to the caller of whir_open. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {a : Arrays} {first : Batch} {s : Whir.St}
  {src fp gg ge gs gf gp : F} {heights : List (ℕ × ℕ × ℕ × F)}

def finalChallenges (m : Memory) (a : Arrays) :=
  challenges m a 5 ++ efs m (cell m (a.rands + 4 + 1)) 3

theorem final_ch (m : Memory) (a : Arrays) :
    finalChallenges m a = challenges m a 4 ++ efs m (cell m (a.rands + 4)) 4 ++
      efs m (cell m (a.rands + 4 + 1)) 3 := by
  rw [finalChallenges, challenges, show 5 = 4 + 1 from rfl, List.range_succ,
    List.flatMap_append, List.flatMap_singleton]
  rfl

def lastOpenings (m : Memory) (gs : F) : List MerkleOpening :=
  queryOpenings m gs (heightAt 4) (factorAt 4) false (paramsAt 4).numQueries

theorem last_read (h : AtRound m a first 4 src s)
    (zero : cells m 8 8 = List.replicate 8 0) (table : HeightsOk heights)
    (fold : Open.LastFold Poseidon.permute m 4 liftShape a.carry a.rands gg)
    (coeffs : Open.Coefficients Poseidon.permute m liftShape gg ge)
    (queries : Open.Queries Poseidon.permute m heights 4 liftShape a.rands a.stirs a.carry ge gs)
    (eval : Open.Evaluations m 3 4 liftShape ge gs gf)
    (plain : Open.LastSum Poseidon.permute m liftShape fp a.rands gg gs gp)
    (value : CoeffEval m 3 (cell m (ge + 5)) (cell m (a.rands + 4 + 1)) (cell m (fp + 12)))
    (ok : ∀ history, List.Forall₂ (recorded m a) (List.range 4) history →
      CheckedWeight (first :: history) (finalChallenges m a)
        (ef m (cell m (fp + 12))) (ef m (cell m (fp + 13)))) :
    WithOpenings m src (cell m (fp + 9)) false false lastCells (lastOpenings m gs)
      (whirLast liftConfig s) () := by
  obtain ⟨dom, ch, weights, history, prep, eq, saved⟩ := h
  obtain ⟨start, count, tgt, gr, rand⟩ := fold
  obtain ⟨arg, recv, pad⟩ := coeffs
  obtain ⟨fs, nq, be, k, width, size, root, point, pow, stir, _⟩ := queries
  obtain ⟨base, cs, vals, pts, _, num, checked⟩ := eval
  obtain ⟨input, n, init, p, extra, out, claim⟩ := plain
  have args : QueryArgs m gs (paramsAt 4) 20 4 false :=
    ⟨by decide, by decide, by decide, by decide, nq, be, k, width, size.trans dom, pow⟩
  have aux := queries_span zero table args stir 3
  have checks := final_queries checked base num
  unfold GroundSumcheck.Spec at gr
  unfold PlainSumcheck.Spec at p
  rw [count, start, tgt] at gr
  rw [arg] at recv
  rw [fs, root, point, rand] at aux
  rw [cs, vals, pts] at checks
  rw [input, n, init] at p
  have correct := ok history saved
  change cell m (a.rands + 4) = _ at rand
  change cell m (a.rands + 4 + 1) = _ at extra
  rw [final_ch, rand, extra, claim, coeff_value value, extra] at correct
  rw [out]
  refine last_span prep (folding_span zero (fun h => h) (n := 4) (by decide) gr)
    (receive (k := 4) (n := 8) rfl recv pad) aux checks
    (plain_span zero (n := 3) (by decide) p) ?_
  rw [eq, ch]
  exact correct

end ZkGuest.Reader
