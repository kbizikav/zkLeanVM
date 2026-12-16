module

public import ZkLeanVM.Chain.Layer
public import ZkLeanVM.Terminal.Check
public import ZkLeanVM.Whir.ZkOpen
public import ZkGuest.Reader

@[expose] public section

/-!
# The two WHIR rows used by the compiled recursive readers

The dimensions checked by the guest fix the row before any proof data
beyond the header is used. The two tables below reject all other rows.
The witnesses for list sizes and exceptional sets are checked in Lean.
-/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Fs ZkLeanVM.Whir ZkLeanVM.Terminal
open ZkLeanVM.Chain

def liftProfile : Profile := ⟨100, 24, 5, 4, 1, 3, 4, false, false⟩
def stepProfile : Profile := ⟨100, 22, 6, 4, 2, 5, 1, true, true⟩

def liftConfig : WhirConfig := ⟨4, 24, 1, 5, 4, 3, 1,
  [⟨39, 1, 24, 0⟩, ⟨20, 1, 24, 0⟩, ⟨14, 1, 24, 4⟩, ⟨11, 1, 24, 6⟩, ⟨9, 0, 24, 13⟩], 0⟩

def stepConfig : WhirConfig := ⟨1, 25, 1, 6, 4, 5, 2,
  [⟨160, 1, 22, 4⟩, ⟨32, 1, 22, 0⟩, ⟨21, 1, 22, 0⟩, ⟨16, 1, 21, 0⟩, ⟨13, 0, 21, 0⟩], 38⟩

private def liftCert : List RoundCert :=
  [⟨2245865242656, 281474976710656, 2164082, 16, 66, 1452, 1928746718334⟩,
   ⟨2529064650752, 281474976710656, 599652, 4, 72, 1728, 481930333957⟩,
   ⟨300763819532, 281474976710656, 97141, 11, 520, 90326, 33913848611472⟩,
   ⟨147790561601, 281474976710656, 17421, 8, 1092, 397688, 53508039551845⟩,
   ⟨79658398056, 281474976710656, 3006, 5, 2128, 1510448, 62952467302968⟩]

private def stepCert : List RoundCert :=
  [⟨1600782188065, 281474976710656, 747531, 63, 89, 2687, 2357416926884⟩,
   ⟨2150849678176, 281474976710656, 193464, 12, 70, 1665, 193490818199⟩,
   ⟨3760452565055, 281474976710656, 39932, 3, 55, 1035, 13046545846⟩,
   ⟨2610664194987, 281474976710656, 8554, 3, 149, 7485, 39825884831⟩,
   ⟨478703822004, 281474976710656, 1842, 4, 364, 44236, 185473426534⟩]

private def maskCert : RoundCert := ⟨34477941850494, 281474976710656, 3808, 3, 31, 337, 75243648⟩

/-- A mask or a blinded column can have a dimension other than a power of two. -/
private def colOk (height dim : ℕ) (c : RoundCert) : Bool :=
  let n := 2 ^ height
  let d := dim - 1
  decide (height ≤ 24 ∧ 2 ≤ dim ∧ dim + 1 ≤ n ∧ 0 < c.u ∧ 0 < c.v ∧ c.u * n ≤ c.a * c.v ∧
    d * n * c.v ^ 2 ≤ (c.a * c.v - c.u * n) ^ 2 ∧ dim ≤ c.a ∧ n * d < c.a * c.a ∧
    3 ≤ c.M ∧ d * c.v ^ 2 ≤ 4 * c.u ^ 2 * c.M ^ 2 * n ∧
    (2 * c.M + 1) ^ 2 * n ≤ 4 * (c.mu + 1) ^ 2 * d ∧
    (2 * c.M + 1) ^ 2 * n ≤ 12 * (c.h + 1) * d ∧
    2 * ((2 * c.mu - 1) * c.h * (c.a - d)
        + (n - d) * (c.h + c.mu + 4 * d * c.mu * c.h)
        + (n - d - 1) * c.mu * (c.a - d)) ≤ c.e * (c.a - d))

private def colList (height dim : ℕ) (c : RoundCert) : ℕ :=
  Code.pairwiseJohnsonListBound (2 ^ height) (dim - 1) c.a

private theorem colOk_spec {height dim : ℕ} {c : RoundCert} (h : colOk height dim c = true) :
    ColCode (2 ^ height) dim (domPt height) c.a (colList height dim c) c.e := by
  simp only [colOk, decide_eq_true_eq] at h
  obtain ⟨hl, hd, hn, hu, hv, h1, h2, ha, hp, hm, h3, h4, h5, h6⟩ := h
  have hsum : c.a * c.v = c.u * 2 ^ height + (c.a * c.v - c.u * 2 ^ height) := by omega
  have hη : 0 < (c.u : ℝ) / c.v := by positivity
  obtain ⟨hagree, he⟩ := johnson_of_squares (D := dim - 1) (by omega) hu hv (by positivity)
    (aD := c.a - (dim - 1)) (by omega) rfl rfl hsum h2 hm h3 h4 h5 h6
  exact colCode_domPt hl hd hn hη hagree ha hp he

private theorem grind {b : ℕ} {x ε : ℚ} (hx : 0 ≤ x) (h : idxFrac b 1 * x ≤ ε) :
    powFrac b * x ≤ ε := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hx) h
  unfold powFrac idxFrac
  rw [one_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_lowBits_le b 0)) (Nat.cast_nonneg _)

def error : ℚ := 1 / 2 ^ 100

set_option maxHeartbeats 1500000 in
private def liftParams : Params liftConfig error where
  a := certA liftCert
  ℓ := certL liftConfig liftCert
  e := certE liftCert
  fold_le := by decide +kernel
  code i hi := by
    have ok : ∀ j ≤ liftConfig.nRounds,
        RoundCert.ok (lh liftConfig j) (nv liftConfig (j + 1)) liftCert[j]! = true := by decide +kernel
    obtain ⟨hl, hm, hn, ha, hp, _, hη, he, hex⟩ := RoundCert.ok_spec (ok i hi)
    exact roundCode_domPt hl hm hn hη he ha hp hex
  ood_pos := by decide +kernel
  queries_pos := by decide +kernel
  hfold i hi := by
    apply grind (by positivity)
    rw [card_EF, idxFrac, Fintype.card_fin]
    revert i
    decide +kernel
  hood := by simp only [card_EF, Nat.choose_two_right]; decide +kernel
  hquery i hi := by
    apply grind (by exact add_nonneg (by positivity) (pow_nonneg (idxFrac_nonneg _ _) _))
    simp only [card_EF, idxFrac, Fintype.card_fin]
    revert i
    decide +kernel
  hlast := by
    apply grind (pow_nonneg (idxFrac_nonneg _ _) _)
    simp only [idxFrac, Fintype.card_fin]
    decide +kernel
  hfinal := by rw [card_EF]; decide +kernel

set_option maxHeartbeats 1800000 in
private def stepParams : ZkParams stepConfig error where
  a := certA stepCert
  ℓ := fun i => colList (stepConfig.oracle i).logHeight (zD stepConfig i) stepCert[i]!
  e := certE stepCert
  am := maskCert.a
  ℓm := colList stepConfig.maskLogDomain (maskDim stepConfig) maskCert
  em := maskCert.e
  fold_le := by decide +kernel
  code i hi := by
    have ok : ∀ j ≤ stepConfig.nRounds,
        colOk (stepConfig.oracle j).logHeight (zD stepConfig j) stepCert[j]! = true := by decide +kernel
    exact colOk_spec (ok i hi)
  mcode := colOk_spec (c := maskCert) (by decide +kernel)
  ood_pos := by decide +kernel
  queries_pos := by decide +kernel
  maskQueries_pos := by decide +kernel
  heps := by rw [card_EF]; decide +kernel
  hfold i hi := by
    apply grind (by positivity)
    rw [card_EF, idxFrac, Fintype.card_fin]
    revert i
    decide +kernel
  hood := by simp only [card_EF, Nat.choose_two_right]; decide +kernel
  hquery i hi := by
    apply grind (by exact add_nonneg (by positivity) (pow_nonneg (idxFrac_nonneg _ _) _))
    simp only [card_EF, idxFrac, Fintype.card_fin]
    revert i
    decide +kernel
  hgamma := by rw [card_EF]; decide +kernel
  hbase := by
    apply grind (by unfold idxFrac; positivity)
    simp only [card_EF, idxFrac, Fintype.card_fin]
    decide +kernel
  hfinal := by rw [card_EF]; decide +kernel

/-- A reader checks exact dimensions, so only the corresponding row is needed. -/
def row (c : WhirConfig) : WhirConfigs := fun a b =>
  if a = c.logInvRate ∧ b = c.numVariables then some c else none

private theorem row_eq {c cfg : WhirConfig} (h : ∃ a b, row c a b = some cfg) : c = cfg := by
  obtain ⟨a, b, e⟩ := h
  unfold row at e
  split at e
  · exact Option.some.inj e
  · contradiction

def κ : ℚ := 1 / 2 ^ 125
def listBound : ℕ := 256

noncomputable opaque liftOpening : WhirSound (row liftConfig) error κ listBound :=
  whirSound _ (fun _ h => (row_eq h) ▸ liftParams)
    (fun _ h => by obtain rfl := row_eq h; change liftParams.ℓ 0 ≤ _; decide +kernel)
    (fun _ h => by obtain rfl := row_eq h; decide +kernel)
    (fun _ h => by obtain rfl := row_eq h; change _ ≤ liftParams.a 0; decide +kernel)
    (fun _ h => by
      obtain rfl := row_eq h
      change ((liftParams.ℓ 0 * (_ + maxValues - 1) : ℕ) : ℚ) / _ ≤ _
      rw [card_EF]
      decide +kernel)

noncomputable opaque stepOpening : ZkWhirSound (row stepConfig) error κ listBound :=
  zkWhirSound _ (fun _ h => (row_eq h) ▸ stepParams)
    (fun _ h => by obtain rfl := row_eq h; change stepParams.ℓ 0 ≤ _; decide +kernel)
    (fun _ h => by obtain rfl := row_eq h; decide +kernel)
    (fun _ h => by obtain rfl := row_eq h; change _ ≤ stepParams.a 0; decide +kernel)
    (fun _ h => by
      obtain rfl := row_eq h
      change ((stepParams.ℓ 0 * maxValues : ℕ) : ℚ) / _ ≤ _
      rw [card_EF]
      decide +kernel)

noncomputable def liftLayer : Layer where
  configs := row liftConfig
  profile := some liftProfile
  valid := by decide +kernel
  near := liftOpening.near
  ε := error
  nonneg := by decide +kernel
  root s hs := by
    refine plain_root (ε := error) (κ := κ) (by decide +kernel) (by decide +kernel)
      (row liftConfig) (some liftProfile) _
      liftOpening.near_length liftOpening.near_base liftOpening.near_size
      (fun _ a b cfg h => ⟨?_, liftOpening.opening a b cfg h⟩) (fun h => ?_)
      hs.2 hs.1 ?_ ?_ ?_ ?_ ?_
    · obtain rfl := row_eq (c := liftConfig) ⟨a, b, h⟩
      decide +kernel
    · exact absurd h (by decide)
    all_goals rw [card_EF]; decide +kernel

noncomputable def stepLayer : Layer where
  configs := row stepConfig
  profile := some stepProfile
  valid := by decide +kernel
  near := stepOpening.near
  ε := error
  nonneg := by decide +kernel
  root s hs := by
    refine zk_root (by decide +kernel) (by decide +kernel) _ stepOpening (some stepProfile) rfl
      hs.2 hs.1 ?_ ?_ ?_ ?_ ?_
    all_goals rw [card_EF]; decide +kernel

noncomputable def layer (masked : Bool) : Layer := if masked then stepLayer else liftLayer

open ZkLeanVM.Guest

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- In the checked verifier program, the very next operation after
these dimensions is a commitment. This also checks the selected row,
including the masked reader's padding and both profiles' size guards. -/
theorem Read.first_commit {m : Memory} {masked : Bool} {cap x code : List F} {tp out : F}
    (h : Read Poseidon.permute m masked cap x tp out) (hx : x.length = 8)
    (hc : code.length = 2 ^ 21) :
    ∃ k next, (layer masked).family.prog (code, x) = .read 5 k ∧
      k ((cells m tp 8).take 5) = .commit next := by
  have hs : SessionOk (code, x) := ⟨by change code.length = _; simp only [hc]; decide, hx⟩
  rw [h.1]
  cases masked
  · change ∃ k next, (if SessionOk (code, x) then
        plainProg (row liftConfig) (some liftProfile) (code, x) else .fail) = .read 5 k ∧ _
    rw [ite_eq_left hs, plainProg, plainBodyP]
    simp only [hc]
    exact ⟨_, _, rfl, rfl⟩
  · change ∃ k next, (if SessionOk (code, x) ∧ (some stepProfile).all (·.valid) = true then
        zkProg (row stepConfig) (some stepProfile) (code, x) else .fail) = .read 5 k ∧ _
    rw [ite_eq_left ⟨hs, rfl⟩, zkProg, zkBodyP]
    simp only [hc]
    exact ⟨_, _, rfl, rfl⟩

end ZkGuest.Reader
