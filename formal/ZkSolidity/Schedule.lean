module

public import ZkSolidity.Input

@[expose] public section

/-!
# The WHIR schedule encoded in the pinned program

Solidity stores the first folding work separately. Each non-final round then
stores the work for the *next* sumcheck. The final query is a separate record.
-/

namespace ZkSolidity.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

def variables (cfg : WhirConfig) (i : Nat) : Nat :=
  cfg.numVariables - cfg.firstFoldingFactor - i * cfg.subsequentFoldingFactor

def logDomain (cfg : WhirConfig) (i : Nat) : Nat :=
  cfg.numVariables + cfg.logInvRate -
    (if i = 0 then 0 else cfg.rsDomainInitialReductionFactor + (i - 1))

def height (cfg : WhirConfig) (i : Nat) : Nat := logDomain cfg i - cfg.factorAt i

def reduction (cfg : WhirConfig) (i : Nat) : Nat :=
  if i = 0 then cfg.rsDomainInitialReductionFactor else 1

structure Round where
  variables : Nat
  fold : Nat
  height : Nat
  generator : F
  queries : Nat
  ood : Nat
  queryPow : Nat
  foldingPow : Nat

def roundAt (cfg : WhirConfig) (i : Nat) : Round where
  variables := variables cfg i
  fold := cfg.factorAt i
  height := height cfg i
  generator := twoAdicGenerator (height cfg i)
  queries := cfg.rounds[i]!.numQueries
  ood := cfg.rounds[i]!.oodSamples
  queryPow := cfg.rounds[i]!.queryPowBits
  foldingPow := if i < cfg.nRounds then cfg.rounds[i+1]!.foldingPowBits else 0

theorem variables_zero (cfg : WhirConfig) :
    variables cfg 0 = cfg.numVariables - cfg.factorAt 0 := by
  simp [variables, WhirConfig.factorAt]

theorem variables_succ (cfg : WhirConfig) (i : Nat) :
    variables cfg (i + 1) = variables cfg i - cfg.factorAt (i + 1) := by
  simp [variables, Nat.succ_mul, WhirConfig.factorAt, Nat.sub_sub, Nat.add_assoc]

theorem domain_zero (cfg : WhirConfig) :
    logDomain cfg 0 = cfg.numVariables + cfg.logInvRate := by simp [logDomain]

theorem domain_succ (cfg : WhirConfig) (i : Nat) :
    logDomain cfg (i + 1) = logDomain cfg i - reduction cfg i := by
  cases i <;> simp [logDomain, reduction] <;> omega

structure Schedule (cfg : WhirConfig) : Prop where
  size : cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs < cfg.numVariables
  next : 0 < cfg.subsequentFoldingFactor
  rounds : cfg.rounds.length = cfg.nRounds + 1
  rate : 0 < cfg.logInvRate
  remainder : cfg.subsequentFoldingFactor - 1 ≤ cfg.maxNumVariablesToSendCoeffs
  reductionBound : cfg.rsDomainInitialReductionFactor ≤ cfg.firstFoldingFactor
  fits : cfg.numVariables + cfg.logInvRate ≤ 24 + min cfg.firstFoldingFactor
    (cfg.rsDomainInitialReductionFactor + cfg.subsequentFoldingFactor)

theorem schedule_of_pinned {k : Key} {table : ConfigTable} {profile : Profile}
    (h : k.Pinned table profile) : Schedule k.cfg := by
  have valid := h.valid
  have fits := h.fits
  simp only [Profile.valid, Profile.fits, Bool.and_eq_true, decide_eq_true_eq] at valid fits
  constructor
  · rw [h.first, h.coeffs]; exact fits.1.1
  · rw [h.subsequent]; omega
  · exact h.rounds
  · rw [h.rate]; omega
  · rw [h.subsequent, h.coeffs]; omega
  · rw [h.first, h.reduction]; omega
  · rw [h.rate, h.first, h.reduction, h.subsequent]; omega

namespace Schedule

variable {cfg : WhirConfig} (h : Schedule cfg)
include h

theorem positive : 1 ≤ cfg.nRounds := by
  have := h.size
  have := h.next
  exact Nat.div_pos (by omega) h.next

theorem fold_bound {i : Nat} (hi : i ≤ cfg.nRounds) :
    cfg.firstFoldingFactor + i * cfg.subsequentFoldingFactor ≤ cfg.numVariables := by
  have hi' := Nat.mul_le_mul_right cfg.subsequentFoldingFactor hi
  have hn : cfg.nRounds * cfg.subsequentFoldingFactor ≤ cfg.numVariables -
      cfg.firstFoldingFactor - cfg.maxNumVariablesToSendCoeffs +
      cfg.subsequentFoldingFactor - 1 := Nat.div_mul_le_self ..
  have := h.size
  have := h.remainder
  omega

theorem next_le {i : Nat} (hi : i < cfg.nRounds) :
    cfg.factorAt (i+1) ≤ variables cfg i := by
  have e := h.fold_bound hi
  simp only [Nat.succ_mul] at e
  simp only [WhirConfig.factorAt, Nat.succ_ne_zero, ↓reduceIte, variables]
  omega

theorem factor_lt {i : Nat} (hi : i ≤ cfg.nRounds) : cfg.factorAt i < logDomain cfg i := by
  have b := h.fold_bound hi
  have := h.reductionBound
  have := h.rate
  cases i with
  | zero => simp [WhirConfig.factorAt, logDomain] <;> omega
  | succ i =>
    have := Nat.le_mul_of_pos_right i h.next
    rw [Nat.succ_mul] at b
    simp [WhirConfig.factorAt, logDomain] <;> omega

theorem height_bounds {i : Nat} (hi : i ≤ cfg.nRounds) :
    0 < height cfg i ∧ height cfg i ≤ 24 := by
  refine ⟨Nat.sub_pos_of_lt (h.factor_lt hi), ?_⟩
  have := h.fits
  cases i <;> simp [height, logDomain, WhirConfig.factorAt] <;> omega

theorem reduction_le {i : Nat} (hi : i < cfg.nRounds) : reduction cfg i ≤ logDomain cfg i := by
  have e := h.factor_lt (Nat.le_of_lt hi)
  have := h.reductionBound
  cases i <;> simp [WhirConfig.factorAt, Whir.reduction] at * <;> omega

end Schedule

end ZkSolidity.Whir
