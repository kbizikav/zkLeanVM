module

public import ZkLeanVM.Terminal.Check
public import ZkLeanVM.Fs.Size
public import ZkLeanVM.Whir.ZkOpen

@[expose] public section

/-!
# Verifying masked WHIR rows

Arithmetic certificates are data. The only inputs to the verifier are the selected profile
and the WHIR configuration. Each certificate proves the same error and opening-cost bounds.
-/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Whir ZkLeanVM.Terminal

set_option maxHeartbeats 1500000

structure Row where
  cfg : WhirConfig
  cs : List RoundCert
  mask : RoundCert

/-- `lookup` is the verifier's table. The extractor uses the same row, including its
untrusted arithmetic witnesses, even in a table with duplicate keys. -/
def findRow (rows : List Row) (rate n : ℕ) : Option Row :=
  rows.find? fun r => r.cfg.logInvRate == rate && r.cfg.numVariables == n

def lookup (rows : List Row) (rate n : ℕ) : Option WhirConfig :=
  (findRow rows rate n).map Row.cfg

theorem row_index {rows : List Row} {r : Row} {rate n : ℕ}
    (ok : findRow rows rate n = some r) : r.cfg.logInvRate = rate ∧ r.cfg.numVariables = n := by
  have h := List.find?_some ok
  simpa only [Bool.and_eq_true, beq_iff_eq] using h

/-- The low bits of a field element need not be uniform. -/
def fraction (bits count : ℕ) : ℚ :=
  ((count * ((P - 1) / 2 ^ bits) + lastBlockHits bits count : ℕ) : ℚ) / (P : ℚ)

theorem grind_le (b : ℕ) : powFrac b ≤ fraction b 1 := by
  unfold powFrac fraction
  rw [Fintype.card_fin, one_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_lowBits_le b 0)) (Nat.cast_nonneg _)

theorem idx_eq (b n : ℕ) : idxFrac b n = fraction b n := by
  unfold idxFrac fraction
  rw [Fintype.card_fin]

def eps (bits : ℕ) : ℚ := 1 / 2 ^ bits
def fieldSize : ℚ := ((P ^ 5 : ℕ) : ℚ)
def firstList : ℕ := 32
def kappa : ℚ := eps 125

/-- A mask or a blinded column can have a dimension other than a power of two. -/
def colOk (height dim : ℕ) (c : RoundCert) : Bool :=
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

def colList (height dim : ℕ) (c : RoundCert) : ℕ :=
  Code.pairwiseJohnsonListBound (2 ^ height) (dim - 1) c.a

theorem colOk_spec {height dim : ℕ} {c : RoundCert} (h : colOk height dim c = true) :
    ColCode (2 ^ height) dim (domPt height) c.a (colList height dim c) c.e := by
  simp only [colOk, decide_eq_true_eq] at h
  obtain ⟨hl, hd, hn, hu, hv, h1, h2, ha, hp, hm, h3, h4, h5, h6⟩ := h
  have hsum : c.a * c.v = c.u * 2 ^ height + (c.a * c.v - c.u * 2 ^ height) := by omega
  have hη : 0 < (c.u : ℝ) / c.v := by positivity
  obtain ⟨hagree, he⟩ := johnson_of_squares (D := dim - 1) (by omega) hu hv (by positivity)
    (aD := c.a - (dim - 1)) (by omega) rfl rfl hsum h2 hm h3 h4 h5 h6
  exact colCode_domPt hl hd hn hη hagree ha hp he

/-- The commitments are part of the hypotheses used before opening. -/
def initialOk (cfg : WhirConfig) (L A height dim calls : ℕ) : Bool :=
  decide (L ≤ firstList ∧ height ≤ 24 ∧ dim ≤ A ∧ cfg.commitmentOodSamples = 1 ∧
    ((L * maxValues : ℕ) : ℚ) / fieldSize ≤ kappa ∧ openCalls cfg ≤ calls)

def oracleList (cfg : WhirConfig) (cs : List RoundCert) (i : ℕ) : ℕ :=
  colList (cfg.oracle i).logHeight (zD cfg i) cs[i]!

def maskList (cfg : WhirConfig) (mask : RoundCert) : ℕ :=
  colList cfg.maskLogDomain (maskDim cfg) mask

def hiddenOk (cfg : WhirConfig) (cs : List RoundCert) (mask : RoundCert) (ε : ℚ) (calls : ℕ) : Bool :=
  let l := oracleList cfg cs
  let lm := maskList cfg mask
  let a := certA cs
  let e := certE cs
  let r := cfg.nRounds
  let row := fun i => cfg.rounds.getD i default
  let o := cfg.oracle
  initialOk cfg (l 0) (a 0) (o 0).logHeight (zD cfg 0) calls &&
  colOk cfg.maskLogDomain (maskDim cfg) mask &&
  decide (0 < cfg.maskQueries ∧
    ((List.range (r + 1)).all (fun i => decide ((o i).fold ≤ (o i).vars ∧
      colOk (o i).logHeight (zD cfg i) cs[i]! = true ∧ 0 < (o i).randomness ∧
      ((l i * lm ^ (i + 1) : ℕ) : ℚ) / fieldSize ≤ ε ∧
      fraction (row i).foldingPowBits 1 *
        (((l i * lm ^ (i + 1) * 2 + e i : ℕ) : ℚ) / fieldSize) ≤ ε)) = true) ∧
    ((List.range r).all (fun i => decide (0 < (row i).oodSamples ∧
      ((l (i + 1) * lm * (l (i + 1) * lm - 1) / 2 : ℕ) : ℚ) *
        (((2 ^ (o (i + 1)).vars + ((o i).randomness + (row i).oodSamples) - 1 : ℕ) : ℚ) /
          fieldSize) ^ (row i).oodSamples ≤ ε ∧
      fraction (row i).queryPowBits 1 *
        (((l (i + 1) * lm ^ (i + 2) * ((row i).oodSamples + (o i).randomness) : ℕ) : ℚ) / fieldSize
          + fraction (o i).logHeight (a i - 1) ^ (o i).randomness) ≤ ε)) = true) ∧
    ((e r + mask.e + l r * lm : ℕ) : ℚ) / fieldSize ≤ ε ∧
    fraction (row r).queryPowBits 1 *
      (((2 ^ cfg.maskLogDomain * (maskCount cfg r - 1) : ℕ) : ℚ) / fieldSize
        + fraction cfg.maskLogDomain (mask.a - 1) ^ cfg.maskQueries
        + fraction (o r).logHeight (a r - 1) ^ (o r).randomness) ≤ ε ∧
    2 / fieldSize ≤ ε)

structure Hidden (cfg : WhirConfig) (ε : ℚ) (calls : ℕ) where
  params : ZkParams cfg ε
  initial : initialOk cfg (params.ℓ 0) (params.a 0) (cfg.oracle 0).logHeight (zD cfg 0) calls = true

def ofHidden {cfg : WhirConfig} {cs : List RoundCert} {mask : RoundCert}
    {ε : ℚ} {calls : ℕ} (h : hiddenOk cfg cs mask ε calls = true) : Hidden cfg ε calls := by
  simp only [hiddenOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Nat.lt_succ_iff] at h
  obtain ⟨⟨hi, hc⟩, hq, hr, hm, hg, hb, hf⟩ := h
  refine ⟨⟨certA cs, oracleList cfg cs, certE cs, mask.a, maskList cfg mask, mask.e,
    fun i j => (hr i j).1, fun i j => colOk_spec (hr i j).2.1, colOk_spec hc,
    fun i j => (hm i j).1, fun i j => (hr i j).2.2.1, hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hi⟩
  · intro i j
    rw [card_EF]
    exact (hr i j).2.2.2.1
  · intro i j
    rw [card_EF]
    exact le_trans (mul_le_mul_of_nonneg_right (grind_le _) (by positivity)) (hr i j).2.2.2.2
  · intro i j
    rw [card_EF, Nat.choose_two_right]
    exact (hm i j).2.1
  · intro i j
    rw [card_EF, idx_eq]
    exact le_trans (mul_le_mul_of_nonneg_right (grind_le _) (by unfold fraction; positivity))
      (hm i j).2.2
  · rw [card_EF]
    exact hg
  · rw [card_EF, idx_eq, idx_eq]
    exact le_trans (mul_le_mul_of_nonneg_right (grind_le _) (by unfold fraction; positivity)) hb
  · rw [card_EF]
    exact hf

abbrev Present (rows : List Row) (cfg : WhirConfig) := ∃ a b, lookup rows a b = some cfg

/-- Select the actual first match also when proving the opening hypotheses. -/
def rowFor {rows : List Row} {cfg : WhirConfig} (h : Present rows cfg) : Row :=
  (findRow rows cfg.logInvRate cfg.numVariables).get (by
    obtain ⟨a, b, hit⟩ := h
    obtain ⟨r, ok, rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨rfl, rfl⟩ := row_index ok
    exact Option.isSome_iff_exists.mpr ⟨r, ok⟩)

theorem selected_row {rows : List Row} {cfg : WhirConfig} (h : Present rows cfg)
    {a b : ℕ} (hit : lookup rows a b = some cfg) :
    findRow rows a b = some (rowFor h) ∧ (rowFor h).cfg = cfg := by
  obtain ⟨r, ok, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨rfl, rfl⟩ := row_index ok
  have eq : findRow rows r.cfg.logInvRate r.cfg.numVariables = some (rowFor h) :=
    (Option.some_get _).symm
  rw [Option.some.inj (eq.symm.trans ok)]
  exact ⟨ok, rfl⟩

theorem initial_spec {cfg : WhirConfig} {l a ht d calls : ℕ}
    (h : initialOk cfg l a ht d calls = true) :
    l ≤ firstList ∧ ht ≤ 24 ∧ d ≤ a ∧ cfg.commitmentOodSamples = 1 ∧
      ((l * maxValues : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ kappa ∧ openCalls cfg ≤ calls := by
  rw [card_EF]
  exact of_decide_eq_true h

def checkedHidden (rows : List Row) (ε : ℚ) (calls : ℕ) : Bool :=
  rows.all (fun row => hiddenOk row.cfg row.cs row.mask ε calls)

section
variable {rows : List Row} {ε : ℚ} {calls : ℕ}

def hiddenFrom (h : checkedHidden rows ε calls = true)
    (cfg : WhirConfig) (hc : Present rows cfg) : Hidden cfg ε calls :=
  let row := rowFor hc
  ofHidden (cs := row.cs) (mask := row.mask) (by
    obtain ⟨a, b, hit⟩ := hc
    obtain ⟨found, eq⟩ := selected_row ⟨a, b, hit⟩ hit
    have ok := List.all_eq_true.mp h row (List.mem_of_find?_eq_some found)
    change hiddenOk row.cfg row.cs row.mask ε calls = true at ok
    rwa [show row.cfg = cfg from eq] at ok)

noncomputable def hiddenOpening (h : checkedHidden rows ε calls = true) :
    ZkWhirSound (lookup rows) ε kappa firstList :=
  zkWhirSound (lookup rows) (fun c hc => (hiddenFrom h c hc).params)
    (fun c hc => (initial_spec (hiddenFrom h c hc).initial).1)
    (fun c hc => (initial_spec (hiddenFrom h c hc).initial).2.1)
    (fun c hc => (initial_spec (hiddenFrom h c hc).initial).2.2.1)
    (fun c hc => (initial_spec (hiddenFrom h c hc).initial).2.2.2.2.1)

noncomputable def bound (ε : ℚ) (w : ℕ) : ℕ → ℚ := fsBound ε (verifierCalls w) (proofChunks w)

end

end ZkLeanVM.Extract
