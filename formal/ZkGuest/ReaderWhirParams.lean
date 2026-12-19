module

public import ZkGuest.ReaderNextBatch

@[expose] public section

/-! Connect the five parameter rows used by the plain opening to the guest's loop counters. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def liftShape : Shape :=
  ⟨24, 4, [5, 4, 4, 4, 4], [39, 20, 14, 11, 9], [24, 24, 24, 24, 24],
    [1, 1, 1, 1, 1], [0, 0, 4, 6, 13]⟩

def paramsAt (i : ℕ) : WhirRound := liftConfig.rounds[i]!
def factorAt (i : ℕ) : ℕ := liftConfig.factorAt i
def varsAt (i : ℕ) : ℕ := liftShape.left i
def domainAt (i : ℕ) : ℕ := 28 - i
def heightAt (i : ℕ) : ℕ := domainAt i - factorAt i

theorem turn_matches {i : ℕ} (lt : i < 4) :
    liftShape.folds.getD i 0 = factorAt i ∧ liftShape.queries.getD i 0 = (paramsAt i).numQueries ∧
    liftShape.queryBits.getD i 0 = (paramsAt i).queryPowBits ∧
    liftShape.foldBits.getD i 0 = (paramsAt i).foldingPowBits ∧
    liftShape.oods.getD (i + 1) 0 = 1 ∧ (paramsAt i).oodSamples = 1 := by
  interval_cases i <;> decide +kernel

theorem turn_dimensions {i : ℕ} (lt : i < 4) :
    (factorAt i ≤ varsAt i ∧ factorAt i ≤ domainAt i) ∧
    heightAt i ≤ 24 ∧ domainAt i = heightAt i + factorAt i ∧
    varsAt i - factorAt i = varsAt (i + 1) ∧ 1 ≤ domainAt i ∧
    domainAt i - 1 = domainAt (i + 1) := by
  interval_cases i <;> decide +kernel

def turnCells (i : ℕ) :=
  foldCells (factorAt i) (paramsAt i).foldingPowBits + (16 + workCells (paramsAt i).queryPowBits)

structure Prepared (m : Memory) (s : Whir.St) (i : ℕ) (src fs root target : F)
    (weights : List EF) : Prop where
  vars : s.1 = varsAt i
  domain : s.2.1 = domainAt i
  root_eq : s.2.2.2.2.1.root = cells m root 8
  draw : ∃ gamma, Span m src fs false false 0 batchDraw gamma ∧
    combineWhirConstraints s.2.2.1 s.2.2.2.1 gamma (i > 0) = (ef m target, weights)

theorem Prepared.turn {paths : List MerkleOpening} {m : Memory} {s : Whir.St} {i : ℕ} {src fs root target new : F}
    {weights : List EF} {k : ℕ} {s' : Whir.St}
    (h : Prepared m s i src fs root target weights)
    (read : WithOpenings m fs new false false k paths (continueWhir liftConfig i s (ef m target, weights))
      (.yield s')) :
    WithOpenings m src new false false k paths (whirTurn liftConfig i s) (.yield s') := by
  obtain ⟨gamma, draw, val⟩ := h.draw
  rw [whirTurn, ← bind_assoc]
  rw [← Nat.zero_add k]
  refine draw.noOpenings.bind ?_
  rw [val]
  exact read

end ZkGuest.Reader
