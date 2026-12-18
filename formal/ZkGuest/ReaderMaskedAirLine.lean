module

public import ZkGuest.ReaderMaskedAirFinal

@[expose] public section

/-! The coefficients and evaluations occupy separate padded reads, with one challenge in between. The image consumes the final ten pads. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedLayer (atPad)

variable {m : Memory} {fp : F} {last : Affine}

def rawLine (m : Memory) (fp : F) :=
  (efs m (cell m (fp + 15908)) 10, ef m (cell m (fp + 15907) + 8), lineValues m fp)

def airForms (m : Memory) (fp : F) :=
  let data := rawLine m fp
  lineForms 1584 1758 10 (airCheck m fp) data.1 data.2.1 data.2.2

def lineSize := 56 + 872

theorem read_line (h : MaskedAir.Line.Post Poseidon.permute m fp) :
    InN m (cell m (cell m (fp + 15902) + 16)) lineSize ∧
    Span m (cell m (fp + 15902)) (cell m (fp + 15911)) false true lineSize
      (lineRead 174 10) (rawLine m fp) := by
  obtain ⟨src, first, middle, c, z₀, z₁, z₂, z₃, z₄, z₅, _, mid, last, dst, v, z₆, z₇, _⟩ := h
  rw [src, middle, c] at first
  rw [mid, dst, v] at last
  have left := receive (n := 10) (k := 6) (b := false) rfl first.1 (by
    intro i lo hi
    interval_cases i
    exacts [z₀, z₁, z₂, z₃, z₄, z₅])
  have right := receive (n := 174) (k := 108) (b := false) rfl last.1 (by
    intro i lo hi
    interval_cases i
    exacts [z₆, z₇])
  constructor
  · have l := first.2
    have r := last.2
    rw [first.1.1] at l
    rw [last.1.1, left.1] at r
    exact inN_append l r
  rw [lineRead]
  exact left.bind (k := 872) (squeeze.start (right.bind (k := 0) (Span.result _)))

theorem final_relation (b : Blocks m fp) (dir : Directories m fp)
    (init : MaskedAir.Initial.Post Poseidon.permute m fp)
    (h : MaskedAir.Line.Post Poseidon.permute m fp)
    (st : Stored m (cell m (fp + 123)) (cell m (fp + 15904)) (cell m (fp + 15905)) last) :
    Stored m (cell m (fp + 123)) (atPad (cell m (fp + 9084)) 42) (atPad (cell m (fp + 9300)) 42)
      (difference last (airForms m fp).2) := by
  obtain ⟨src, hp, dst, ptr, constant, value, lastPads, temp, weight, outC, outW⟩ := afterFacts h 80
  rw [src, (afterFacts h 10).1, dst] at hp
  rw [dotSum_of m (by decide) constant, ptr] at value
  rw [temp, dotSum_of m (by decide) weight, lastPads, ptr] at outW
  have img := image (d := 10) hp (cell m (fp + 15908)) (cell m (fp + 123))
    (cell m (fp + 15912)) 1584 1758 174 (airCheck m fp)
  rw [← show lineValues m fp = efs m (cell m (fp + 15912)) 174 from rfl, air_final b dir init h, value, add_sub_cancel_left,
    show atPad (cell m (fp + 123)) 1758 = cell m (fp + 123) + 8790 from rfl] at img
  rw [Stored, b.memory.constants, b.memory.masks, atPad, atPad, add_assoc fp, add_assoc fp,
    show (9085 : F) + natToF (5 * 42) = 9295 from rfl,
    show (9301 : F) + natToF (5 * 42) = 9511 from rfl]
  apply compare st img outC
  rw [outW]
  ring

def finalLedger (l : Ledger) (last img : Affine) :=
  checkedLedger l (174 + 10) (difference last img)

theorem ledger_line {l : Ledger} (b : Blocks m fp) (dir : Directories m fp)
    (init : MaskedAir.Initial.Post Poseidon.permute m fp)
    (h : MaskedAir.Line.Post Poseidon.permute m fp)
    (small : Local 1584 last)
    (value : Stored m (cell m (fp + 123)) (cell m (fp + 15904)) (cell m (fp + 15905)) last)
    (prior : LedgerAt m fp 42 1584 l) :
    LedgerAt m fp 43 1768 (finalLedger l last (airForms m fp).2) := by
  have le : 1584 ≤ 1768 := by decide
  have loc : Local 1768 (airForms m fp).2 := local_lineImage 1584 1758 10 _ _ _ _ le_rfl
  exact ⟨congrArg (· + (174 + 10)) prior.next,
    recorded.push prior.checked (final_relation b dir init h value),
    (prior.kept.mono le).push (local_pair _ _ (small.mono le) loc)⟩

end ZkGuest.Reader.Masked
