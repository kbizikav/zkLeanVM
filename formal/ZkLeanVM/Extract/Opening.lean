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

def decodeTables (scalar : Masked.Scalar) (h k m s a : ℕ) (rows : Masked.ColumnTable) :
    List (List EF) :=
  let u := Masked.row (Masked.cache (2 ^ h) rows)
  match Transform.tryTable h k m s u with
  | some tab => [tab]
  | none => Masked.tables scalar (2 ^ h) k m s (domPt h) a u

theorem decodeTables_size {scalar : Masked.Scalar} {h k m s a : ℕ} {u : Masked.ColumnTable}
    {tab : List EF} (pos : 0 < k) (mem : tab ∈ decodeTables scalar h k m s a u) :
    tab.length = 2 ^ s * 2 ^ m := by
  simp only [decodeTables] at mem
  split at mem
  · next msg yes =>
      obtain rfl := List.mem_singleton.mp mem
      unfold Transform.tryTable at yes
      split at yes
      case isFalse => contradiction
      dsimp only at yes
      split at yes
      case isFalse => contradiction
      cases yes
      simp only [List.length_flatMap, Transform.messageColumn, length_evalsOf, List.map_const',
        List.length_map, List.length_range, List.sum_replicate, smul_eq_mul]
  · obtain ⟨cs, ok, rfl⟩ := List.mem_map.mp mem
    have width := (Masked.sound pos ok).2.1
    rw [List.length_map] at width
    simp only [List.length_flatMap, length_evalsOf, List.map_const', width,
      List.sum_replicate, smul_eq_mul]

theorem decodeTables_complete {scalar : Masked.Scalar} {h k m s a : ℕ}
    {u : Masked.ColumnTable} {cols : List (Polynomial EF)}
    (small : h ≤ 24) (threshold : k ≤ a)
    (full : Masked.Complete (2 ^ h) k (domPt h) a scalar) (size : 2 ^ m ≤ k)
    (field : 2 ^ m ≤ Fintype.card EF) (baseRows : ∀ j < 2 ^ h, (u j).map frob = u j)
    (close : CClose (2 ^ h) k (2 ^ s) (domPt h) a u cols) :
    colTable m cols ∈ decodeTables scalar h k m s a u := by
  have pos := lt_of_lt_of_le (Nat.two_pow_pos _) size
  have base := base_of_cclose (domPt_inj small) threshold pos
    (fun _ _ => frob_ofBase _) baseRows close
  have cached := CClose.congr (fun j hj => (Masked.cache_eq _ j hj).symm) close
  simp only [decodeTables]
  split
  · next tab ok =>
      exact List.mem_singleton.mpr (Transform.tryTable_eq threshold size field base cached ok).symm
  · exact Masked.includes full size field base cached

def decodeRow (r : ProfileRow) (w : Word) : List (List EF) :=
  let h := (r.cfg.oracle 0).logHeight
  let s := (r.cfg.oracle 0).fold
  decodeTables (decoder backend r) h (zD r.cfg 0) (r.cfg.oracle 1).vars s
    (certA r.certificates 0) (zkTable w h (2 ^ s) true)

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
  exact decodeTables_complete spec.height spec.dimension full size field
    (fun _ _ => zkTable_base _ _ _ _) close'

end ZkLeanVM.Extract
