module

public import ZkGuest.ReaderMaskedLoop
public import ZkGuest.ReaderGkrStep

@[expose] public section

/-! The guest proves that the scalar used for unmasking is nonzero by multiplying it by the witness inverse. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def sentSum (n d : ℕ) : VerifierM Id (EF × EF × List EF × EF) := do
  require (n > 0)
  Verifier.duplex Poseidon.permute
  let eps ← sampleEF Poseidon.permute
  let v ← nextEF Poseidon.permute
  let (point, last) ← verifySumcheck Poseidon.permute v n d 0
  require (eps != 0)
  pure (eps, v, point, last)

def sumCells (d n : ℕ) := 8 + n * roundCells d

variable {m : Memory} {fs new mid ch r a v : F} {d n : ℕ}

theorem single {b : Bool} (rd : Receipt Poseidon.permute m 1 fs new a)
    (x : cell m (a + 5) = 0) (y : cell m (a + 6) = 0) (z : cell m (a + 7) = 0) :
    Span m fs new b true 8 (nextEF Poseidon.permute) (ef m a) := by
  have vals := receive (n := 1) (k := 0) (b := b) rfl rd.1
    (by intro i lo hi; interval_cases i; exacts [x, y, z])
  rw [nextEF]
  refine vals.bind (k := 0) ?_
  rw [show efs m a 1 = [ef m a] by simp [efs, natToF_zero]]
  exact Span.result _

theorem checked_sum (zeros : cells m 8 8 = List.replicate 8 0)
    (pos : Pos Poseidon.permute m fs 8 mid false none true)
    (index : cell m (mid + 16) = cell m (fs + 16))
    (sent : Span m mid r false true 8 (nextEF Poseidon.permute) (ef m a))
    (rounds : Rounds Poseidon.permute m d n r a new v ch)
    (positive : 0 < n) (nonzero : ef m (mid + 8) ≠ 0) :
    Span m fs new false false (sumCells d n) (sentSum n d)
      (ef m (mid + 8), ef m a, (efs m ch n).reverse, ef m v) := by
  have p := advanceSpan (b := false) zeros (pos_duplex _ _ pos) index
  have valid : (ef m (mid + 8) != 0) = true := by simp [nonzero]
  have yes : (require true : VerifierM Id Unit) = pure () := rfl
  simp only [sentSum, positive, decide_true, yes, pure_bind]
  refine p.start (squeeze.start (sent.bind ?_))
  refine (sumcheck_from (b := true) (by omega) rounds).bind (k := 0) ?_
  simp only [valid, yes, pure_bind]
  exact Span.result _

end ZkGuest.Reader.Masked
