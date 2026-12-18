module

public import ZkGuest.Reveals
public import ZkGuest.ReaderMaskedToBase

@[expose] public section

/-! Read exactly the coefficients used for each reveal, preserving the trailing zero checks of each separately padded transcript block. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

variable {m : Memory} {fs dst fp ptr : F} {n : ℕ} {b : Bool} {xs : List (ℕ × ℕ)}

def rowCells (n : ℕ) := 8 * Reveals.chunks n
def revealCells (xs : List (ℕ × ℕ)) :=
  (xs.map fun x => rowCells (Reveals.rowSize x.2)).sum

def members (m : Memory) (fp : F) (xs : List (ℕ × ℕ)) :=
  xs.map fun x => efs m (slot m fp x.1) (Reveals.rowSize x.2)

theorem read_row (pos : 0 < n) (read : Reveals.Read Poseidon.permute m n fs dst ptr) :
    Span m fs dst b true (rowCells n) (nextEFs Poseidon.permute n) (efs m ptr n) := by
  obtain ⟨k, len⟩ : ∃ k, Reveals.chunks n = k + 1 :=
    ⟨Reveals.chunks n - 1, by unfold Reveals.chunks; omega⟩
  rw [Reveals.Read, len] at read
  rw [rowCells, len]
  exact receive (by rw [rate, ← len, Reveals.chunks]; omega) read.1 read.2

theorem read_members (h : Reveals.Rows Poseidon.permute m fp fs dst xs) :
    Span m fs dst true true (revealCells xs)
      ((xs.map Prod.snd).mapM fun n => nextEFs Poseidon.permute (Reveals.rowSize n))
      (members m fp xs) := by
  induction h with
  | nil =>
    rw [List.map_nil, List.mapM_nil]
    exact Span.result _
  | @cons fs mid dst j n xs read tail ih =>
    have pos : 0 < Reveals.rowSize n := Nat.add_pos_right n (by decide : 0 < stepConfig.maskQueries)
    rw [List.map_cons, List.mapM_cons, revealCells, List.map_cons, List.sum_cons]
    refine (read_row pos read).bind (ih.bind (k := 0) ?_)
    exact Span.result _

theorem short_lengths (m : Memory) (fp : F) (i : ℕ) :
    ((gammas m fp i).map (powers · zkWhirEll)).map List.length =
      (Reveals.short i).map Prod.snd := by
  simp only [gammas, efs, powers, List.map_map, Function.comp_def, List.length_map,
    List.length_range, Reveals.short]

theorem batch_lengths (m : Memory) (fp : F) (i : ℕ) (r : Relation) :
    (batchRel m fp i r).masks.map List.length =
      r.masks.map List.length ++ (Reveals.short i).map Prod.snd := by
  rw [batchRel, List.map_append, short_lengths]
  simp only [List.map_map, Function.comp_def, List.length_map]

theorem insert_lengths {i : ℕ} (a : Addition m fp i) (r : Relation) :
    (a.insert r).masks.map List.length = (batchRel m fp i r).masks.map List.length ++
      [Reveals.long i].map Prod.snd := by
  rw [Addition.insert, afterSwitch, List.map_append, List.map_singleton, a.valid.size]
  rfl

theorem Saved.mask_lengths (p : Saved m fp) {r : Relation} (start : r.masks = []) :
    (p.finalState r).2.1.masks.map List.length = Reveals.plan.map Prod.snd := by
  rw [Saved.finalState, batchState, Saved.beforeLast]
  simp only [batch_lengths, insert_lengths, start, List.map_nil, List.nil_append, Reveals.plan,
    List.map_append]

theorem reveals_read (h : Reveals.Rows Poseidon.permute m fp fs dst Reveals.plan)
    (p : Saved m fp) {r : Relation} (start : r.masks = []) :
    Span m fs dst true true 6520
      ((p.finalState r).2.1.masks.mapM fun v => nextEFs Poseidon.permute (v.length + stepConfig.maskQueries))
      (members m fp Reveals.plan) := by
  have span := read_members h
  rw [show revealCells Reveals.plan = 6520 by decide +kernel, ← p.mask_lengths start,
    List.mapM_map] at span
  exact span

def blindClaim (m : Memory) (fp : F) := ef m (slot m fp 329)
def blindScalar (m : Memory) (fp : F) := ef m (slot m fp 330)
def message (m : Memory) (fp : F) := efs m (slot m fp 333) 21

def checksAfterReveals (p : Saved m fp) (r : Relation) :=
  baseChecks stepConfig (p.finalState r) (cells m (slot m fp 326) 8)
    (cells m (slot m fp 326 + 8) 8) (blindClaim m fp) (blindScalar m fp)
    (message m fp) (members m fp Reveals.plan)

theorem base_read {r : Relation} {p : Saved m fp} {out : List EF}
    (h : Reveals.Post Poseidon.permute m fp) (start : r.masks = [])
    (tail : WithPaths m (slot m fp 447) dst true false 56 (checksAfterReveals p r) out) :
    WithPaths m (slot m fp 316) dst false false 6712
      (baseCase stepConfig (p.finalState r)) out := by
  obtain ⟨both, claim, x, y, z, gamma, final, _, rows⟩ := h
  have list := reveals_read rows p start
  unfold checksAfterReveals blindScalar at tail
  rw [gamma] at tail
  rw [baseCase]
  refine roots (k := 6696) both.1 ?_
  refine (single (b := true) claim x y z).withPaths.bind (k := 6688) ?_
  refine squeeze.withPaths.start ?_
  refine (read_row (b := false) (by decide) final).withPaths.bind (k := 6576) ?_
  refine list.withPaths.bind (k := 56) ?_
  exact tail

end ZkGuest.Reader.Masked
