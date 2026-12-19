module

public import ZkLeanVM.Extract.Opening
public import ZkLeanVM.Whir.Open

@[expose] public section

/-!
# Recovering an unmasked first commitment

A plain column has exactly the message dimension. Its inverse transform gives one
consecutive block of the stacked witness. Both the terminal and the Lift use this layout.
-/

namespace ZkLeanVM.Extract.Plain

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Whir

private theorem rebuild (p : List EF) (m B : ℕ) (size : B * 2 ^ m ≤ p.length) :
    (List.range B).flatMap (blockAt p m) = p.take (B * 2 ^ m) := by
  induction B with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ih (by rw [Nat.succ_mul] at size; exact (Nat.le_add_right _ _).trans size), Nat.succ_mul, List.take_add,
      take_drop_eq_blockAt size]

private theorem columns {h m s a : ℕ} {p : List EF} {u : Masked.ColumnTable}
    (close : Close (2 ^ h) m s (domPt h) a u p) :
    ∃ cols, CClose (2 ^ h) (2 ^ m) (2 ^ s) (domPt h) a u cols ∧ colTable m cols = p := by
  let cols := (List.range (2 ^ s)).map fun b => uni m (blockAt p m b)
  have eq (x : EF) : colLeaf cols x = encLeaf m s p x := by
    simp only [cols, colLeaf, encLeaf, List.map_map]
    exact List.map_congr_left fun _ _ => eval_uni _ _ _ (length_blockAt _ _ _)
  refine ⟨cols, ⟨by simp [cols], ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
    exact degree_uni_lt _ _
  · simpa only [CAgr, eq, Agr] using close.2
  · have len : p.length = 2 ^ s * 2 ^ m := by rw [close.1, pow_add]
    unfold cols colTable
    rw [List.flatMap_map]
    exact (List.flatMap_congr (g := blockAt p m) fun b _ =>
      unInv_uni _ _ (length_blockAt p m b)).trans
        ((rebuild _ _ _ len.ge).trans (List.take_of_length_le len.le))

def checks (cfg : WhirConfig) (a mult : ℕ) : Bool :=
  let h := lh cfg 0
  let n := 2 ^ h
  let k := 2 ^ nv cfg 1
  decide (h ≤ 24 ∧ 1 < k ∧ k ≤ a ∧ a ≤ n ∧ 0 < mult ∧
    enoughMonomials n k a mult = true ∧ mult * a - 1 < mult * (n - (n - a)) ∧
    n * (k - 1) < a * a ∧ k ≤ P ^ 5)

def decode (backend : Decoder.Backend) (cfg : WhirConfig) (a mult : ℕ) (w : Word) :
    List (List EF) :=
  let h := lh cfg 0
  let m := nv cfg 1
  let s := cfg.factorAt 0
  decodeTables (Decoder.scalar backend h (2 ^ m) a mult) h (2 ^ m) m s a (tableOf w h true s)

theorem complete (backend : Decoder.Backend) {cfg : WhirConfig} {a mult : ℕ}
    (ok : checks cfg a mult = true) {w : Word} {p : List EF} (close : Close0 cfg a w p) :
    p ∈ decode backend cfg a mult w := by
  simp only [checks, enoughMonomials, decide_eq_true_eq] at ok
  obtain ⟨small, hk, threshold, _, hm, room, good, _, field⟩ := ok
  obtain ⟨cols, cc, rfl⟩ := columns close
  exact decodeTables_complete small threshold
    (Decoder.scalar_ok backend small (Decoder.certified hk hm room good) (Nat.two_pow_pos _))
    le_rfl (by rw [card_EF]; exact field) (fun _ _ => tableOf_base _ _ _ _) cc

open ZkLeanVM.Terminal

variable {cfg : WhirConfig} {c : RoundCert} {mult : ℕ}

/-- Count the attempted joins even if the whole received word is rejected. -/
theorem work (backend : Decoder.Backend) (ok : checks cfg c.a mult = true)
    (fit : c.fits (lh cfg 0) (2 ^ nv cfg 1) = true) (u : Masked.ColumnTable) :
    let h := lh cfg 0
    let k := 2 ^ nv cfg 1
    let s := cfg.factorAt 0
    let L := c.listBound h k
    let r := Masked.recover (Decoder.scalar backend h k c.a mult) (2 ^ h) k (domPt h) c.a s u
    r.decodes = 2 ^ s ∧ r.tests ≤ 2 ^ s * L + (2 ^ s - 1) * L ^ 2 ∧ r.blocks.length ≤ L := by
  simp only [checks, enoughMonomials, decide_eq_true_eq] at ok
  obtain ⟨small, hk, _, limit, hm, room, good, pos, _⟩ := ok
  have code := RoundCert.colCode fit
  have bound := Decoder.scalar_length backend small (Decoder.certified hk hm room good) pos limit
  obtain ⟨count, tests⟩ := Masked.work (Nat.two_pow_pos _) code bound (cfg.factorAt 0) u
  exact ⟨count, tests, Masked.length_le (Nat.two_pow_pos _) code _ _ _⟩

theorem length_le (backend : Decoder.Backend) (ok : checks cfg c.a mult = true)
    (fit : c.fits (lh cfg 0) (2 ^ nv cfg 1) = true)
    (pos : 1 ≤ c.listBound (lh cfg 0) (2 ^ nv cfg 1)) (w : Word) :
    (decode backend cfg c.a mult w).length ≤ c.listBound (lh cfg 0) (2 ^ nv cfg 1) := by
  simp only [decode, decodeTables]
  split
  · exact pos
  · rw [Masked.tables, List.length_map]
    exact (work backend ok fit _).2.2

end ZkLeanVM.Extract.Plain
