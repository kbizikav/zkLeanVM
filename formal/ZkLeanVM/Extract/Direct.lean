module

public import ZkLeanVM.Extract.Opening

@[expose] public section

/-!
# Masked direct profile

These are the verifier parameters, followed by arithmetic certificates for the opening
and for extracting a single execution. No recursive verifier or guest is assumed.
-/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Whir ZkLeanVM.Terminal

def directProfile : Profile where
  securityBits := 100
  grindingBits := 22
  firstFoldingFactor := 6
  subsequentFoldingFactor := 4
  rsDomainInitialReductionFactor := 2
  maxNumVariablesToSendCoeffs := 5
  logInvRate := 1
  zkWhir := true
  zkPiop := true

/-- Integer witnesses for the tests in RoundCert.fits. The data below only needs to
specify the target agreement. The kernel rechecks every inequality independently. -/
def columnCertificate (height dim a : ℕ) : RoundCert :=
  let n := 2 ^ height
  let d := dim - 1
  let v := 2 ^ 48
  let u := (a * v - (Nat.sqrt (d * n * v^2 - 1) + 1)) / n
  let m := max 3 (Nat.sqrt ((d * v^2 - 1) / (4 * u^2 * n)) + 1)
  -- For positive x and y, floor ((x - 1) / y) is ceil (x / y) - 1 even if y divides x.
  let t := (2 * m + 1)^2 * n - 1
  let mu := Nat.sqrt (t / (4 * d))
  let h := t / (12 * d)
  let num := 2 * ((2 * mu - 1) * h * (a - d)
    + (n - d) * (h + mu + 4 * d * mu * h)
    + (n - d - 1) * mu * (a - d))
  ⟨u, v, a, m, mu, h, (num + (a - d) - 1) / (a - d)⟩

/-- A round and the minimum agreement used in its analysis.
All 14 direct configurations use one initial out-of-domain sample and 38 mask queries. -/
def directRow (vars : ℕ) (pairs : List (WhirRound × ℕ)) (maskAgreement : ℕ) : ProfileRow :=
  let p := directProfile
  let cfg : WhirConfig := ⟨p.logInvRate, vars, 1, p.firstFoldingFactor, p.subsequentFoldingFactor,
    p.maxNumVariablesToSendCoeffs, p.rsDomainInitialReductionFactor, pairs.map Prod.fst, 38⟩
  let cs := pairs.mapIdx fun i pair =>
    columnCertificate (cfg.oracle i).logHeight (zD cfg i) pair.2
  ⟨cfg, cs, columnCertificate cfg.maskLogDomain (maskDim cfg) maskAgreement⟩

def directRows : List ProfileRow := [
  directRow 16 [(⟨225, 1, 22, 0⟩, 1611), (⟨37, 1, 22, 0⟩, 475), (⟨35, 0, 22, 0⟩, 215)] 7754,
  directRow 17 [(⟨182, 1, 22, 0⟩, 3044), (⟨35, 1, 22, 0⟩, 874), (⟨28, 0, 22, 0⟩, 290)] 3877,
  directRow 18 [(⟨170, 1, 22, 0⟩, 5960), (⟨34, 1, 22, 0⟩, 1670), (⟨25, 0, 22, 0⟩, 459)] 3877,
  directRow 19 [(⟨164, 1, 22, 0⟩, 11782), (⟨33, 1, 22, 0⟩, 3183), (⟨23, 0, 22, 0⟩, 758)] 3877,
  directRow 20 [(⟨162, 1, 22, 0⟩, 23469), (⟨33, 1, 22, 0⟩, 6365), (⟨22, 1, 22, 0⟩, 1403),
    (⟨20, 0, 21, 0⟩, 512)] 3807,
  directRow 21 [(⟨161, 1, 22, 0⟩, 46839), (⟨33, 1, 22, 0⟩, 12730), (⟨21, 1, 22, 0⟩, 2496),
    (⟨18, 0, 21, 0⟩, 753)] 3807,
  directRow 22 [(⟨160, 1, 22, 1⟩, 93482), (⟨33, 1, 22, 0⟩, 25459), (⟨21, 1, 22, 0⟩, 4991),
    (⟨17, 0, 21, 0⟩, 1256)] 3807,
  directRow 23 [(⟨160, 1, 22, 2⟩, 186963), (⟨32, 1, 22, 0⟩, 48375), (⟨21, 1, 22, 0⟩, 9981),
    (⟨16, 0, 21, 0⟩, 2048)] 3807,
  directRow 24 [(⟨160, 1, 22, 3⟩, 373926), (⟨32, 1, 22, 0⟩, 96749), (⟨21, 1, 22, 0⟩, 19961),
    (⟨16, 1, 21, 0⟩, 4275), (⟨14, 0, 21, 0⟩, 1248)] 3807,
  directRow 25 [(⟨160, 1, 22, 4⟩, 747852), (⟨32, 1, 22, 0⟩, 193498), (⟨21, 1, 22, 0⟩, 39922),
    (⟨16, 1, 21, 0⟩, 8549), (⟨13, 0, 21, 0⟩, 1841)] 3807,
  directRow 26 [(⟨160, 1, 22, 5⟩, 1495703), (⟨32, 1, 22, 0⟩, 386996), (⟨21, 1, 22, 0⟩, 79844),
    (⟨15, 1, 22, 0⟩, 14252), (⟨13, 0, 19, 0⟩, 3308)] 3671,
  directRow 27 [(⟨159, 1, 22, 6⟩, 2985053), (⟨32, 1, 22, 0⟩, 773992), (⟨21, 1, 22, 0⟩, 159688),
    (⟨15, 1, 22, 0⟩, 28504), (⟨12, 0, 22, 0⟩, 5465)] 3877,
  directRow 28 [(⟨159, 1, 22, 7⟩, 5970106), (⟨32, 1, 22, 0⟩, 1547984), (⟨21, 1, 22, 0⟩, 319375),
    (⟨15, 1, 21, 0⟩, 54436), (⟨12, 1, 21, 0⟩, 10925), (⟨11, 0, 20, 2⟩, 3184)] 3738,
  directRow 29 [(⟨159, 1, 22, 8⟩, 11940211), (⟨32, 1, 22, 0⟩, 3095967), (⟨20, 1, 22, 0⟩, 561581),
    (⟨15, 1, 21, 0⟩, 108872), (⟨12, 1, 20, 0⟩, 20625), (⟨11, 0, 18, 3⟩, 5609)] 3605]

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def directOpeningCalls : ℕ := 88007

/-- Reserve one percent of the per-query budget for the verifier and the
permutation simulation. The prover's profile and query counts stay fixed. -/
def directRoundError : ℚ := (99 / 100) * eps directProfile.securityBits

theorem direct_rows_checked : checkRows directRows directRoundError directOpeningCalls = true := by decide +kernel

theorem direct_profile_checked : directProfile.zkPiop = true ∧ directProfile.zkWhir = true ∧
    directProfile.valid = true ∧
    directRows.map (fun r => r.cfg.numVariables) = List.range' 16 14 ∧
    (directRows.all fun r => directProfile.fits r.cfg.numVariables &&
      (configTable directRows directProfile.logInvRate r.cfg.numVariables).isSome) = true := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> decide +kernel

theorem direct_decoder_checked : directRows.all decoderChecks = true := by decide +kernel

/-- Every dimension a bounded direct header can use has a checked row. -/
theorem profile_complete {lb : ℕ} {d : ZkHeader} (ok : d.bounded lb = true)
    (fits : directProfile.fits (d.nVars lb) = true) :
    (configTable directRows directProfile.logInvRate (d.nVars lb)).isSome = true := by
  have lo : 16 ≤ d.nVars lb := by
    simp only [ZkHeader.bounded, decide_eq_true_eq] at ok
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    unfold ZkHeader.nVars
    refine le_trans ?_ (le_two_pow_log2Ceil _)
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) ok.2.1.1).trans ?_
    exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hi : d.nVars lb < 16 + 14 := by
    simp [directProfile, Profile.fits] at fits
    omega
  have h := List.mem_range'_1.mpr ⟨lo, hi⟩
  rw [← direct_profile_checked.2.2.2.1] at h
  obtain ⟨r, mem, eq⟩ := List.mem_map.mp h
  have rowOk := List.all_eq_true.mp direct_profile_checked.2.2.2.2 r mem
  rw [Bool.and_eq_true, eq] at rowOk
  exact rowOk.2

end ZkLeanVM.Extract
