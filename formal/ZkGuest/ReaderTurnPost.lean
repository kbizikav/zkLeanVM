module

public import ZkGuest.ReaderTurn

@[expose] public section

/-! The WHIR subroutine leaves a prepared batch for its successor and pointers for the final weight check. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {i : ℕ} {s : Whir.St} {src fp : F}
  {weights : List EF} {heights : List (ℕ × ℕ × ℕ × F)}

def turnOpenings (m : Memory) (i : ℕ) (fp : F) : List MerkleOpening :=
  queryOpenings m (cell m (fp + 27)) (heightAt i) (factorAt i) (i == 0) (paramsAt i).numQueries

def TurnReads (m : Memory) (i : ℕ) (fp src next : F) (s t : Whir.St)
    (weights : List EF) (state root target coeff ch pt qs : F) : Prop :=
  WithOpenings m src next false false (turnCells i) (turnOpenings m i fp) (whirTurn liftConfig i s) (.yield t) ∧
  Prepared m t (i + 1) next state root target (efs m coeff ((paramsAt i).numQueries + 1)) ∧
  t.2.2.2.2.2.1 = s.2.2.2.2.2.1 ++ [(weights, s.2.2.2.1)] ∧
  t.2.2.2.2.2.2 = s.2.2.2.2.2.2 ++ efs m ch (factorAt i) ∧
  ∃ ev folds, t.2.2.2.1 =
    nextBatch m (varsAt (i + 1)) (paramsAt i).numQueries root pt ev qs folds

theorem turn_reads (lt : i < 4) (zero : cells m 8 8 = List.replicate 8 0)
    (table : HeightsOk heights)
    (h : Prepared m s i src (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 9)) weights)
    (base : cell m (fp + 6) = if i = 0 then 1 else 0)
    (domain : cell m (fp + 8) = natToF (domainAt i))
    (args : WhirRound.Asks m (paramsAt i).foldingPowBits 1 (paramsAt i).queryPowBits
      (factorAt i) (paramsAt i).numQueries fp)
    (post : WhirRound.Spec Poseidon.permute m heights (paramsAt i).foldingPowBits 1
      (paramsAt i).numQueries fp) :
    ∃ next t, TurnReads m i fp src next s t weights (cell m (fp + 13)) (cell m (fp + 16))
      (cell m (fp + 19)) (cell m (fp + 18)) (cell m (fp + 14))
      (cell m (fp + 15)) (cell m (fp + 17)) := by
  obtain ⟨s1, s2, s3, ev, folds, claim, pw, sc, commit,
    ⟨stir, start, count, leaf, fact, width, log, root, ch, bits, finish, points, values⟩,
    perm, ptr, addr, pow, sum⟩ := post
  obtain ⟨_, ht, size, _⟩ := turn_dimensions lt
  have pass : QueryArgs m (cell m (fp + 27)) (paramsAt i) (heightAt i) (factorAt i) (i == 0) := by
    refine ⟨ht, args.hkf, args.hbq, ⟨args.nq1, lt_trans args.nq400 (by decide)⟩,
      count.trans args.queries, ?_, fact.trans args.fold, width.trans args.width, ?_,
      bits.trans args.bitsq⟩
    · simp only [leaf, base, beq_iff_eq]
    · rw [log, domain, size, natToF_add]
  have aux := queries_span zero table pass stir (varsAt (i + 1))
  rw [start, finish, root, ch, points, values] at aux
  rw [args.fold] at sc
  exact ⟨s3, _, turn_span lt zero h sc commit aux, prepared_next zero perm ptr addr pow sum,
    rfl, rfl, ev, folds, rfl⟩

end ZkGuest.Reader
