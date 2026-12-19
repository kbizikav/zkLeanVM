module

public import ZkLeanVM.Extract.Parameters
public import ZkLeanVM.Extract.Transform

@[expose] public section

/-!
# From the analytic list to an executable decoder

Only the selected row is decoded. Its certificate gives both the interpolation parameters
and the guaranteed list size, even when the received word was chosen adversarially.
-/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Whir ZkLeanVM.Terminal

def enoughMonomials (n k a m : ℕ) : Bool :=
  let D := m * a - 1
  let L := D / (k - 1)
  decide ((L + 1) * (2*D + 2 - (k-1)*L) / 2 > n * (m * (m+1) / 2))

/-- The multiplicity in the proximity proof is unnecessarily large for decoding.
Take the first value with more monomials than constraints. Zero fails okGs. -/
def multiplicity (r : ProfileRow) : ℕ :=
  let n := 2 ^ (r.cfg.oracle 0).logHeight
  ((List.range' 1 22).find? (enoughMonomials n (zD r.cfg 0) (certA r.certificates 0))).getD 0

def decoderChecks (r : ProfileRow) : Bool :=
  let n := 2 ^ (r.cfg.oracle 0).logHeight
  let k := zD r.cfg 0
  let a := certA r.certificates 0
  let m := multiplicity r
  decide (1 < k ∧ 0 < m ∧ enoughMonomials n k a m = true ∧
    m*a - 1 < m * (n - (n - a)) ∧
    2 ^ (r.cfg.oracle 1).vars ≤ k ∧ (r.cfg.oracle 0).logHeight ≤ 24 ∧
    2 ^ (r.cfg.oracle 1).vars ≤ P ^ 5 ∧ n * (k - 1) < a * a ∧ a ≤ n)

variable (backend : Decoder.Backend)

def decoder (r : ProfileRow) :=
  Decoder.scalar backend (r.cfg.oracle 0).logHeight (zD r.cfg 0) (certA r.certificates 0) (multiplicity r)

theorem decoder_complete {r : ProfileRow} (ok : decoderChecks r = true) :
    Masked.Complete (2 ^ (r.cfg.oracle 0).logHeight) (zD r.cfg 0)
      (domPt (r.cfg.oracle 0).logHeight) (certA r.certificates 0) (decoder backend r) ∧
    2 ^ (r.cfg.oracle 1).vars ≤ zD r.cfg 0 ∧
    2 ^ (r.cfg.oracle 1).vars ≤ Fintype.card EF := by
  simp only [decoderChecks, enoughMonomials, decide_eq_true_eq] at ok
  obtain ⟨hk, hm, space, good, size, small, field, _, _⟩ := ok
  rw [card_EF]
  exact ⟨Decoder.scalar_ok backend small (Decoder.certified hk hm space good)
      (Nat.lt_trans (by decide) hk), size, field⟩

theorem decoder_length {r : ProfileRow} (ok : decoderChecks r = true) (ys : ℕ → EF) :
    (decoder backend r ((List.range (2 ^ (r.cfg.oracle 0).logHeight)).map ys)).length ≤
      oracleListBound r.cfg r.certificates 0 := by
  simp only [decoderChecks, enoughMonomials, decide_eq_true_eq] at ok
  obtain ⟨hk, hm, space, good, _, small, _, pos, limit⟩ := ok
  exact Decoder.scalar_length backend small (Decoder.certified hk hm space good) pos limit ys

def decodeRow (r : ProfileRow) (w : Word) : List (List EF) :=
  let h := (r.cfg.oracle 0).logHeight
  let s := (r.cfg.oracle 0).fold
  let k := zD r.cfg 0
  let m := (r.cfg.oracle 1).vars
  let u := Masked.row (Masked.cache (2 ^ h) (zkTable w h (2 ^ s) true))
  match Transform.tryTable h k m s u with
  | some tab => [tab]
  | none => Masked.tables (decoder backend r) (2 ^ h) k m s (domPt h) (certA r.certificates 0) u

variable {rows : List ProfileRow} {ε : ℚ} {cw : ℕ}

theorem decodeRow_complete (hc : checkRows rows ε cw = true) (hg : rows.all decoderChecks = true)
    {w : Word} {cfg : WhirConfig} {pol : List EF} {a b : ℕ}
    (hit : configTable rows a b = some cfg)
    (mem : pol ∈ (openingSound hc).near cfg w) :
    ∃ r, findRow rows a b = some r ∧ pol ∈ decodeRow backend r w := by
  obtain ⟨present, cols, close, rfl⟩ := zclose0_of_mem (whirConfigs := configTable rows)
    (p := fun c h => (checkedRow hc c h).params) mem
  let r := rowFor present
  obtain ⟨hr, heq⟩ := rowFor_eq present hit
  refine ⟨r, hr, ?_⟩
  change ZClose0 cfg (certA r.certificates 0) w cols at close
  change r.cfg = cfg at heq
  have close' : ZClose0 r.cfg (certA r.certificates 0) w cols := by rw [heq]; exact close
  rw [← heq]
  obtain ⟨full, size, field⟩ := decoder_complete backend (List.all_eq_true.mp hg r (List.mem_of_find?_eq_some hr))
  let spec := CheckedRow.ofChecks (cs := r.certificates) (mask := r.maskCert)
    (List.all_eq_true.mp hc r (List.mem_of_find?_eq_some hr))
  have pos := lt_of_lt_of_le (Nat.two_pow_pos _) size
  have base := base_of_cclose (domPt_inj spec.height) spec.dimension pos
    (fun _ _ => frob_ofBase _) (fun _ _ => zkTable_base _ _ _ _) close'
  have cached := CClose.congr (fun j hj => (Masked.cache_eq _ j hj).symm) close'
  simp only [decodeRow]
  split
  · next tab ok =>
      exact List.mem_singleton.mpr (Transform.tryTable_eq spec.dimension size field base cached ok).symm
  · exact Masked.includes full size field base cached

end ZkLeanVM.Extract
