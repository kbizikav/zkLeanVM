module

public import ZkGuest.ReaderMaskedBounds

@[expose] public section

/-! The first 41 relations come from LogUp. The claim for 19 rounds takes twelve pads per variable and records one further relation. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedLayer (atPad)

structure LedgerAt (m : Memory) (fp : F) (count used : ℕ) (l : Ledger) : Prop where
  next : l.next = used
  checked : Relations m fp count l
  kept : Bounded used l.relations

def scPoint (m : Memory) (fp : F) := (efs m (cell m (fp + 15803)) 19).reverse

variable {m : Memory} {fp : F} {g : Fraction × Ledger} {n d : Affine} {l : Ledger}

theorem air_sum (zeros : cells m 8 8 = List.replicate 8 0)
    (checked : Checked Poseidon.permute m fp) (h : MaskedAir.Initial.Post Poseidon.permute m fp)
    (dir : Directories m fp) (prior : LedgerAt m fp 41 1356 l) :
    ∃ last l', Local 1584 last ∧
      Stored m (cell m (fp + 123)) (cell m (fp + 15904)) (cell m (fp + 15905)) last ∧
      LedgerAt m fp 42 1584 l' ∧
      Span m (cell m (fp + 15523)) (cell m (fp + 15902)) false false (sumCells 11 19)
        ((zkSumcheck Poseidon.permute 19 11 (target m fp)).run l) ((scPoint m fp, last), l') := by
  obtain ⟨zero, one, _⟩ := checked.1.2.link.1
  obtain ⟨ptr, c, w, fs, size, input, weight, half, first, atPoint, atC, atW, post, dst, val, mask⟩ :=
    afterFacts h 56
  have data := sum_data (n := 19) zeros zero one size (by decide) (by decide) post
  have st := initial_stored h checked.2.1 dir zero
  rw [← input, ← weight] at st
  have entry : cell m (cell m (fp + 15903) + 7) = atPad (cell m (fp + 123)) l.next := by
    rw [first, ptr, prior.next]
    rfl
  obtain ⟨rel, last, small, bound, rc, rv, run⟩ := sumcheck data (by decide) st half entry
    (prior.next.symm ▸ local_target)
  rw [atC, atW, c, w] at rc
  rw [val, mask] at rv
  rw [fs, dst, atPoint] at run
  rw [prior.next] at small bound
  exact ⟨last, checkedLedger l (19 * (11 + 1)) rel, bound, rv,
    ⟨congrArg (· + 19 * (11 + 1)) prior.next, recorded.push prior.checked rc,
      (prior.kept.mono (show 1356 ≤ 1584 by decide)).push small⟩, run⟩

end ZkGuest.Reader.Masked
