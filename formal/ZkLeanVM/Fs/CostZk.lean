module

public import ZkLeanVM.Fs.CostPlain
public import ZkLeanVM.Fs.CodeZk

@[expose] public section

/-!
# What a masked proof's verifier spends

The bounds of `CostPlain.lean` for the verifier of a masked proof (`CodeZk.lean`): the ledger costs
nothing, a sealed value is one element read, and the rest is the plain verifier's operations.
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier

theorem spends_allocP (n : ℕ) : Spends (allocP n) 0 (fun _ => True) := spends_modifyGet _

theorem spends_assertZeroP (form : Affine) : Spends (assertZeroP form) 0 (fun _ => True) :=
  spends_modifyGet _

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_allocP _)

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_assertZeroP _)

theorem spends_readSealedP : Spends readSealedP 1 (fun _ => True) := by
  unfold readSealedP
  costed
  omega

/-- Calls of a masked sumcheck. -/
def zkSumcheckCalls (nRounds degree : ℕ) : ℕ := 2 + nRounds * ((5 * (degree + 1) + 7) / 8 + 2)

theorem spends_zkSumcheckP (nRounds degree : ℕ) (claim : Affine) :
    Spends (zkSumcheckP nRounds degree claim) (zkSumcheckCalls nRounds degree) (fun _ => True) := by
  unfold zkSumcheckP
  dsimp only
  costed
  unfold zkSumcheckCalls
  omega

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_zkSumcheckP _ _ _)

/-- Calls of a line: its coefficients and its point. -/
def lineCalls (len degree : ℕ) : ℕ := (5 * degree + 7) / 8 + (5 * len + 7) / 8

theorem spends_lineP (len degree : ℕ) (f : List EF → EF) :
    Spends (lineP len degree f) (lineCalls len degree) (fun _ => True) := by
  unfold lineP
  dsimp only
  costed
  unfold lineCalls
  omega

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_lineP _ _ _)

theorem spends_finishP : Spends finishP 1 (fun _ => True) := by
  unfold finishP
  dsimp only
  costed
  omega

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_finishP)

/-- Calls of the masked fraction sum's argument over `nVars` variables, at most. -/
def gkrZkCalls (nVars : ℕ) : ℕ := 63 + nVars * (8 + 5 * nVars)

theorem spends_verifyGkrQuotientZkP (nVars : ℕ) :
    Spends (verifyGkrQuotientZkP nVars) (gkrZkCalls nVars) (fun _ => True) := by
  unfold verifyGkrQuotientZkP
  dsimp only
  costed
  · refine spends_forInRange _ (8 + 5 * nVars) (fun _ => True) _ _ trivial fun a ha s _ => ?_
    have ha' : a < nVars := by
      simp only [List.mem_range', range_size] at ha
      omega
    costed
    unfold zkSumcheckCalls lineCalls
    omega
  · rw [range_size]
    have := Nat.mul_le_mul_right (8 + 5 * nVars) (Nat.sub_le nVars 5)
    unfold gkrZkCalls lineCalls
    omega

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_verifyGkrQuotientZkP _)

theorem spends_readSealeds (k : ℕ) :
    Spends ((List.range k).mapM fun _ => readSealedP) (1 * k) (fun _ => True) :=
  ((spends_mapM _ 1 (fun _ => True) _ fun _ _ => spends_readSealedP).le (by simp)).post
    fun _ _ => trivial

theorem spends_verifyLogupZkP (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ)
    (bytecode : List F) (tables : List (Table × ℕ)) :
    Spends (verifyLogupZkP gamma beta betaEq logMemory bytecode tables)
      (gkrZkCalls (logupNVars logMemory (Nat.log2 bytecode.length - 4) tables)
        + logupReads tables) (fun _ => True) := by
  unfold verifyLogupZkP
  dsimp only
  costed
  · exact spends_logupClaims _ 1 spends_readSealeds _ _ _ _ _ _ _
  · omega

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact spends_verifyLogupZkP _ _ _ _ _ _)

/-- The degree of the tables' constraints, with the selector. -/
def airDeg : ℕ := (tables.map (·.airDegree + 1)).foldl max 0

/-- The columns the tables open. -/
def airCols : ℕ := (tables.map fun t => t.nColumns + t.nShift).foldl (· + ·) 0

/-- Calls of the masked argument after the buses' challenges, at most. -/
def zkArgumentCalls (nVars tallest : ℕ) (withHeights : List (Table × ℕ)) : ℕ :=
  gkrZkCalls nVars + logupReads withHeights + zkSumcheckCalls tallest airDeg
    + lineCalls airCols (airDeg - 1) + 2

theorem spends_zkArgumentP (publicInput : List F) (gamma : EF) (beta : List EF) (logMemory : ℕ)
    (bytecode : List F) (withHeights : List (Table × ℕ)) (tallest stackedNVars : ℕ) :
    Spends (zkArgumentP publicInput gamma beta logMemory bytecode withHeights tallest stackedNVars)
      (zkArgumentCalls (logupNVars logMemory (Nat.log2 bytecode.length - 4) withHeights) tallest
        withHeights) (fun _ => True) := by
  unfold zkArgumentP
  dsimp only
  costed
  unfold zkArgumentCalls airDeg airCols
  omega

end ZkLeanVM.Fs
