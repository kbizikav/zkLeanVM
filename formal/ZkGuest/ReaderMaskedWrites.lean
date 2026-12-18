module

public import ZkGuest.ReaderMaskedDirectory
public import ZkGuest.ReaderTailPadding

@[expose] public section

/-! After 9,469,952 occupied positions the remaining denominators are one. The guest writes the two comparisons immediately after the top GKR relation. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedLayer (atPad)

def restored (m : Memory) (fp : F) (i : ℕ) :=
  (ef m (atPad (cell m (fp + 9084)) i), ef m (atPad (cell m (fp + 9300)) i))

structure Writes (m : Memory) (fp : F) : Prop where
  fill : ef m (fp + 15616) = ef m (fp + 15593) + mleOfZerosThenOnes 9469952 (point m fp)
  num : ef m (fp + 15559) = fieldAt m fp 9543 + (restored m fp 39).1
  numMask : ef m (fp + 12588) = fieldAt m fp 9544 + (restored m fp 39).2
  den : ef m (fp + 15616) = fieldAt m fp 9545 + (restored m fp 40).1
  denMask : ef m (fp + 15609) = fieldAt m fp 9546 + (restored m fp 40).2

abbrev LastBatch.Post (π : List F → List F) (m : Memory) (src dst : ℕ)
    (slots keys : List ℕ) (first last : F → F) (h k : ℕ) (a b : F → Partial)
    (xs : List RowSpec) (fp : F) :=
  Batch.Post π m src dst slots keys first last h k a b xs fp ∧ Writes m fp

abbrev Checked (π : List F → List F) (m : Memory) (fp : F) :=
  Initial.Post π m fp ∧ Blocks m fp ∧ Writes m fp

theorem layout_value {m : Memory} {fp frame : F}
    (pt : cell m (frame + 2) = cell m (fp + 9542)) (count : cell m (frame + 3) = 9469952)
    (dim : cell m (frame + 4) = 24) (spec : Zeros.Spec m frame) :
    ef m (cell m (frame + 5)) = mleOfZerosThenOnes 9469952 (point m fp) := by
  refine zeros_at 24 9469952 (by decide) (by decide) (by decide) pt count dim spec ?_
  intro g bits eq
  obtain ⟨_, _, lo, hi, _, dec, total⟩ := bits
  rw [eq, val_natToF (by decide)] at total
  refine ⟨lo, ?_, by omega⟩
  rw [add_assoc, show (5 : F) + (31 - natToF 24) = 12 from rfl]
  simpa only [cells, natToF_add, ← add_assoc, show natToF 12 = 12 from rfl] using dec

end ZkGuest.Reader.Masked
