module

public import ZkGuest.ReaderGrinding
public import ZkGuest.Replay

@[expose] public section

/-! Unlike the AIR helper, the WHIR loop stores its folding challenges in draw order. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fs new t u r : F} {bits n : ℕ}

def foldCells (n bits : ℕ) := n * (16 + workCells bits)

private theorem ground_one (zero : cells m 8 8 = List.replicate 8 0)
    (h : GRound Poseidon.permute m 2 bits fs t new u r) (point : List EF) :
    Span m fs new false false (16 + workCells bits) (scRound 2 bits (ef m t, point))
      (.yield (ef m u, point ++ [ef m r])) := by
  obtain ⟨a, mid, read, pad, eq, work, value, copy⟩ := h
  rw [scRound, value, copy]
  refine (receive (n := 3) (k := 1) rfl read pad).bind ?_
  simp only [eq, beq_self_eq_true, show (require true : VerifierM Id Unit) = pure () from rfl,
    pure_bind]
  refine (work_span zero work).bind (k := 0) ?_
  exact squeeze.bind (k := 0) (Span.result _)

theorem folding_span {R : F → F → F → F → F → Prop} (zero : cells m 8 8 = List.replicate 8 0)
    (promote : ∀ {a b c d e}, R a b c d e → GRound Poseidon.permute m 2 bits a b c d e)
    (hn : n < P) (run : Summed m R (natToF n) fs t new u r) :
    Span m fs new false false (foldCells n bits)
      (verifySumcheck Poseidon.permute (ef m t) n 2 bits) (efs m r n, ef m u) := by
  have walk := run.fold (fun k f v ys last w => ∀ (i : ℕ) (point : List EF),
      Span m f last false false (foldCells k bits)
        (forIn (List.range' i k) (ef m v, point) fun _ s => scRound 2 bits s)
        (ef m w, point ++ ys)) (by
      intro f v i point
      rw [List.range'_zero, List.forIn_nil, List.append_nil, foldCells, Nat.zero_mul]
      exact Span.result _) (by
      intro k f v g w ch ys last endVal step tail i point
      rw [List.range'_succ, List.forIn_cons, foldCells, Nat.succ_mul, Nat.add_comm (k * _),
        ← List.singleton_append, ← List.append_assoc]
      refine (ground_one zero (promote step) point).bind ?_
      exact tail (i + 1) _)
  rw [show (natToF n).val = n from Nat.mod_eq_of_lt hn] at walk
  rw [sumcheck_eq]
  refine (walk 0 []).bind (k := 0) ?_
  exact Span.result _

theorem plain_span (zero : cells m 8 8 = List.replicate 8 0)
    (hn : n < P) (run : Summed m (Round Poseidon.permute m 2) (natToF n) fs t new u r) :
    Span m fs new false false (foldCells n 0)
      (verifySumcheck Poseidon.permute (ef m t) n 2 0) (efs m r n, ef m u) := by
  refine folding_span zero ?_ hn run
  rintro a b c d e ⟨tp, h, pad, sum, eval, copy⟩
  exact ⟨tp, c, h, pad, sum, ⟨fun _ => rfl, fun ne => (ne rfl).elim⟩, eval, copy⟩

end ZkGuest.Reader
