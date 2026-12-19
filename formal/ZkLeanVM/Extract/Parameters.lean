module

public import ZkLeanVM.Terminal.Check
public import ZkLeanVM.Fs.Size
public import ZkLeanVM.Whir.ZkOpen

@[expose] public section

/-!
# Verifying masked WHIR rows

Keep the verifier's WHIR configurations and the arithmetic witnesses in one table.
Only the proof and the extractor use the certificates.
-/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Whir ZkLeanVM.Terminal

set_option maxHeartbeats 1500000

structure ProfileRow where
  cfg : WhirConfig
  certificates : List RoundCert
  maskCert : RoundCert

/-- `configTable` is the verifier's table. The extractor uses the same row, including its
untrusted arithmetic witnesses, even in a table with duplicate keys. -/
def findRow (rows : List ProfileRow) (rate n : ℕ) : Option ProfileRow :=
  rows.find? fun r => r.cfg.logInvRate == rate && r.cfg.numVariables == n

def configTable (rows : List ProfileRow) (rate n : ℕ) : Option WhirConfig :=
  (findRow rows rate n).map ProfileRow.cfg

theorem findRow_key {rows : List ProfileRow} {r : ProfileRow} {rate n : ℕ}
    (ok : findRow rows rate n = some r) : r.cfg.logInvRate = rate ∧ r.cfg.numVariables = n := by
  have h := List.find?_some ok
  simpa only [Bool.and_eq_true, beq_iff_eq] using h

/-- The low bits of a field element need not be uniform. -/
def indexFraction (bits count : ℕ) : ℚ :=
  ((count * ((P - 1) / 2 ^ bits) + lastBlockHits bits count : ℕ) : ℚ) / (P : ℚ)

theorem idxFrac_eq (b n : ℕ) : idxFrac b n = indexFraction b n := by
  unfold idxFrac indexFraction
  rw [Fintype.card_fin]

theorem powFrac_le (b : ℕ) : powFrac b ≤ indexFraction b 1 := by
  rw [← idxFrac_eq]
  exact powFrac_le_idxFrac b

def eps (bits : ℕ) : ℚ := 1 / 2 ^ bits
def extensionFieldSize : ℚ := ((P ^ 5 : ℕ) : ℚ)
def firstListLimit : ℕ := 32
def batchingError : ℚ := eps 125

def initialChecks (cfg : WhirConfig) (L A height dim calls : ℕ) : Bool :=
  decide (L ≤ firstListLimit ∧ height ≤ 24 ∧ dim ≤ A ∧
    ((L * maxValues : ℕ) : ℚ) / extensionFieldSize ≤ batchingError ∧ openCalls cfg ≤ calls)

def oracleListBound (cfg : WhirConfig) (cs : List RoundCert) (i : ℕ) : ℕ :=
  RoundCert.listBound (cfg.oracle i).logHeight (zD cfg i) cs[i]!

def maskListBound (cfg : WhirConfig) (mask : RoundCert) : ℕ :=
  RoundCert.listBound cfg.maskLogDomain (maskDim cfg) mask

def rowChecks (cfg : WhirConfig) (cs : List RoundCert) (mask : RoundCert) (ε : ℚ) (calls : ℕ) : Bool :=
  let l := oracleListBound cfg cs
  let lm := maskListBound cfg mask
  let a := certA cs
  let e := certE cs
  let r := cfg.nRounds
  let row := fun i => cfg.rounds.getD i default
  let o := cfg.oracle
  initialChecks cfg (l 0) (a 0) (o 0).logHeight (zD cfg 0) calls &&
  RoundCert.fits cfg.maskLogDomain (maskDim cfg) mask &&
  decide (0 < cfg.maskQueries ∧
    ((List.range (r + 1)).all (fun i => decide ((o i).fold ≤ (o i).vars ∧
      RoundCert.fits (o i).logHeight (zD cfg i) cs[i]! = true ∧ 0 < (o i).randomness ∧
      ((l i * lm ^ (i + 1) : ℕ) : ℚ) / extensionFieldSize ≤ ε ∧
      indexFraction (row i).foldingPowBits 1 *
        (((l i * lm ^ (i + 1) * 2 + e i : ℕ) : ℚ) / extensionFieldSize) ≤ ε)) = true) ∧
    ((List.range r).all (fun i => decide (0 < (row i).oodSamples ∧
      ((l (i + 1) * lm * (l (i + 1) * lm - 1) / 2 : ℕ) : ℚ) *
        (((2 ^ (o (i + 1)).vars + ((o i).randomness + (row i).oodSamples) - 1 : ℕ) : ℚ) /
          extensionFieldSize) ^ (row i).oodSamples ≤ ε ∧
      indexFraction (row i).queryPowBits 1 *
        (((l (i + 1) * lm ^ (i + 2) * ((row i).oodSamples + (o i).randomness) : ℕ) : ℚ) / extensionFieldSize
          + indexFraction (o i).logHeight (a i - 1) ^ (o i).randomness) ≤ ε)) = true) ∧
    ((e r + mask.e + l r * lm : ℕ) : ℚ) / extensionFieldSize ≤ ε ∧
    indexFraction (row r).queryPowBits 1 *
      (((2 ^ cfg.maskLogDomain * (maskCount cfg r - 1) : ℕ) : ℚ) / extensionFieldSize
        + indexFraction cfg.maskLogDomain (mask.a - 1) ^ cfg.maskQueries
        + indexFraction (o r).logHeight (a r - 1) ^ (o r).randomness) ≤ ε ∧
    2 / extensionFieldSize ≤ ε)

structure CheckedRow (cfg : WhirConfig) (ε : ℚ) (calls : ℕ) where
  params : ZkParams cfg ε
  listSize : params.ℓ 0 ≤ firstListLimit
  height : (cfg.oracle 0).logHeight ≤ 24
  dimension : zD cfg 0 ≤ params.a 0
  batching : ((params.ℓ 0 * maxValues : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ batchingError
  cost : openCalls cfg ≤ calls

def CheckedRow.ofChecks {cfg : WhirConfig} {cs : List RoundCert} {mask : RoundCert}
    {ε : ℚ} {calls : ℕ} (h : rowChecks cfg cs mask ε calls = true) : CheckedRow cfg ε calls := by
  simp only [rowChecks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Nat.lt_succ_iff] at h
  obtain ⟨⟨hi, hc⟩, hq, hr, hm, hg, hb, hf⟩ := h
  obtain ⟨hl, ht, hd, hbnd, cost⟩ := of_decide_eq_true hi
  have batch : ((oracleListBound cfg cs 0 * maxValues : ℕ) : ℚ) / Fintype.card EF ≤ batchingError := by
    rw [card_EF]
    exact hbnd
  refine ⟨⟨certA cs, oracleListBound cfg cs, certE cs, mask.a, maskListBound cfg mask, mask.e,
    fun i j => (hr i j).1, fun i j => RoundCert.colCode (hr i j).2.1, RoundCert.colCode hc,
    fun i j => (hm i j).1, fun i j => (hr i j).2.2.1, hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hl, ht, hd, batch, cost⟩
  · intro i j
    rw [card_EF]
    exact (hr i j).2.2.2.1
  · intro i j
    rw [card_EF]
    exact le_trans (mul_le_mul_of_nonneg_right (powFrac_le _) (by positivity)) (hr i j).2.2.2.2
  · intro i j
    rw [card_EF, Nat.choose_two_right]
    exact (hm i j).2.1
  · intro i j
    rw [card_EF, idxFrac_eq]
    exact le_trans (mul_le_mul_of_nonneg_right (powFrac_le _) (by unfold indexFraction; positivity))
      (hm i j).2.2
  · rw [card_EF]
    exact hg
  · rw [card_EF, idxFrac_eq, idxFrac_eq]
    exact le_trans (mul_le_mul_of_nonneg_right (powFrac_le _) (by unfold indexFraction; positivity)) hb
  · rw [card_EF]
    exact hf

abbrev HasConfig (rows : List ProfileRow) (cfg : WhirConfig) := ∃ a b, configTable rows a b = some cfg

/-- Select the actual first match also when proving the opening hypotheses. -/
def rowFor {rows : List ProfileRow} {cfg : WhirConfig} (h : HasConfig rows cfg) : ProfileRow :=
  (findRow rows cfg.logInvRate cfg.numVariables).get (by
    obtain ⟨a, b, hit⟩ := h
    obtain ⟨r, ok, rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨rfl, rfl⟩ := findRow_key ok
    exact Option.isSome_iff_exists.mpr ⟨r, ok⟩)

theorem rowFor_eq {rows : List ProfileRow} {cfg : WhirConfig} (h : HasConfig rows cfg)
    {a b : ℕ} (hit : configTable rows a b = some cfg) :
    findRow rows a b = some (rowFor h) ∧ (rowFor h).cfg = cfg := by
  obtain ⟨r, ok, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨rfl, rfl⟩ := findRow_key ok
  have eq : findRow rows r.cfg.logInvRate r.cfg.numVariables = some (rowFor h) :=
    (Option.some_get _).symm
  rw [Option.some.inj (eq.symm.trans ok)]
  exact ⟨ok, rfl⟩

def checkRows (rows : List ProfileRow) (ε : ℚ) (calls : ℕ) : Bool :=
  rows.all (fun row => rowChecks row.cfg row.certificates row.maskCert ε calls)

section
variable {rows : List ProfileRow} {ε : ℚ} {calls : ℕ}

def checkedRow (h : checkRows rows ε calls = true)
    (cfg : WhirConfig) (hc : HasConfig rows cfg) : CheckedRow cfg ε calls :=
  let row := rowFor hc
  CheckedRow.ofChecks (cs := row.certificates) (mask := row.maskCert) (by
    obtain ⟨a, b, hit⟩ := hc
    obtain ⟨found, eq⟩ := rowFor_eq ⟨a, b, hit⟩ hit
    have ok := List.all_eq_true.mp h row (List.mem_of_find?_eq_some found)
    change rowChecks row.cfg row.certificates row.maskCert ε calls = true at ok
    rwa [show row.cfg = cfg from eq] at ok)

noncomputable def openingSound (h : checkRows rows ε calls = true) :
    ZkWhirSound (configTable rows) ε batchingError firstListLimit :=
  zkWhirSound (configTable rows) (fun c hc => (checkedRow h c hc).params)
    (fun c hc => (checkedRow h c hc).listSize)
    (fun c hc => (checkedRow h c hc).height)
    (fun c hc => (checkedRow h c hc).dimension)
    (fun c hc => (checkedRow h c hc).batching)

noncomputable def knowledgeError (ε : ℚ) (w : ℕ) : ℕ → ℚ := fsBound ε (verifierCalls w) (proofChunks w)

end

end ZkLeanVM.Extract
