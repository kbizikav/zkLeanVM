module

public import ZkLeanVM.Extract.Source
public import ZkLeanVM.Extract.Direct

@[expose] public section

/-! A missing or malformed row defaults to zero. A nonzero polynomial can
agree with this default at fewer points than the column dimension. -/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM.Fs ZkLeanVM.Whir ZkLeanVM.Terminal
open Polynomial

/-- Count positions. Repeated leaves may share the same permutation calls. -/
def nonzeroPositions (h width : ℕ) (u : Masked.ColumnTable) : Finset (Fin (2 ^ h)) :=
  Finset.univ.filter fun j => u j ≠ List.replicate width 0

private theorem table_zero (m width : ℕ) :
    colTable m (List.replicate width 0) = List.replicate (width * 2 ^ m) 0 := by
  have z : unInv m 0 = List.replicate (2 ^ m) 0 := by
    induction m with
    | zero => simp [unInv]
    | succ m ih =>
      have step : contract 2 (0 : EF[X]) = 0 := by ext; simp [coeff_contract (by decide : 2 ≠ 0)]
      simp [unInv, step, ih, pow_succ, mul_two]
  simp [colTable, List.flatMap_def, z]

private theorem close_coverage {h k width m a lb : ℕ} {u : Masked.ColumnTable}
    {cols : List EF[X]} {d : ZkHeader} {e : Execution} (small : h ≤ 24)
    (close : CClose (2 ^ h) k width (domPt h) a u cols)
    (src : e = d.recover lb (colTable m cols))
    (nz : e.fp ≠ 0 ∨ ∃ i, e.memory.cell i ≠ 0) :
    a ≤ (nonzeroPositions h width u).card + (k - 1) := by
  let A := CAgrF (2 ^ h) (domPt h) u
  let z := List.replicate width (0 : EF[X])
  have diff : cols ≠ z := by
    intro eq
    rw [src, eq] at nz
    unfold z at nz
    rw [table_zero, ← unpack_eq, unpack_zero] at nz
    simp [unpack, show (0 : EF).c0 = 0 from rfl] at nz
  have overlap := card_inter_CAgrF_le (domPt_inj small) u close.1
    (List.length_replicate ..) close.2.1 (by simp) diff
  have subset : A cols ⊆ nonzeroPositions h width u ∪ (A cols ∩ A z) := by
    intro j hj
    refine Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun zero => ?_)
    refine Finset.mem_inter.mpr ⟨hj, mem_CAgrF.mpr ?_⟩
    simpa [nonzeroPositions, colLeaf, z] using zero
  have enough : a ≤ (A cols).card := by
    unfold A
    rw [card_CAgrF]
    exact close.2.2
  exact enough.trans ((Finset.card_le_card subset).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left overlap _)))

namespace Plain

def nonzeroRows (w : Word) (h s : ℕ) :=
  nonzeroPositions h (2 ^ s) (tableOf w h true s)

theorem committed_coverage {cfg : WhirConfig} {a mult lb : ℕ} {t : Array F}
    {get : List F → Word} {e : Execution} (ok : checks cfg a mult = true)
    (src : Committed cfg a lb t get e) {i : ℕ} (nonzero : e.memory.cell i ≠ 0) :
    a ≤ (nonzeroRows (get (firstRoot t)) (lh cfg 0) (cfg.factorAt 0)).card + (2 ^ nv cfg 1 - 1) := by
  obtain ⟨d, p, _, _, _, close, rfl⟩ := src
  obtain ⟨cols, near, rfl⟩ := columns close
  simp only [checks, decide_eq_true_eq] at ok
  exact close_coverage ok.1 near rfl (.inr ⟨i, nonzero⟩)

theorem read_of_positive {w : Word} {h s : ℕ} (enough : 0 < (nonzeroRows w h s).card) :
    ∃ j : Fin (2 ^ h), (w h j).isSome = true := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp enough
  refine ⟨j, Option.isSome_iff_ne_none.mpr fun miss => ?_⟩
  exact (Finset.mem_filter.mp hj).2 (by simp [tableOf, leafOf, miss])

end Plain

def maskedRows (r : ProfileRow) (log : Log) (b : Proof) :=
  let o := r.cfg.oracle 0
  let width := 2 ^ o.fold
  let word := Merkle.word (index log).get (firstRoot b.transcript) width
  nonzeroPositions o.logHeight width (zkTable word o.logHeight width true)

private theorem fraction :
    (directRows.all fun r =>
      decide (363 * 2 ^ (r.cfg.oracle 0).logHeight ≤
        2048 * (certA r.certificates 0 - (zD r.cfg 0 - 1)))) = true := by
  decide +kernel

/-- The smallest direct profile has 2,048 rows. All larger profiles
require at least the same fraction of rows with nonzero payloads. -/
theorem direct_coverage (backend : Decoder.Backend) {p : Program} {x : List F}
    {log : Log} {b : Proof} {e : Execution} (hit : extract backend directRows p x log b = some e)
    (nz : e.fp ≠ 0 ∨ ∃ i, e.memory.cell i ≠ 0) :
    ∃ d r, selectRow directRows (logCode p) b.transcript = some (d, r) ∧
      certA r.certificates 0 ≤ (maskedRows r log b).card + (zD r.cfg 0 - 1) ∧
      363 * 2 ^ (r.cfg.oracle 0).logHeight ≤ 2048 * (maskedRows r log b).card := by
  obtain ⟨d, r, _, row, close, eq⟩ := extract_source backend direct_decoder_checked hit
  have mem := (selectRow_spec row).1
  have cfg := List.all_eq_true.mp direct_decoder_checked _ mem
  simp only [decoderChecks, decide_eq_true_eq] at cfg
  have enough := close_coverage cfg.2.2.2.2.2.1 close eq nz
  refine ⟨d, r, row, enough, ?_⟩
  exact (of_decide_eq_true (List.all_eq_true.mp fraction _ mem)).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr enough))

end ZkLeanVM.Extract
