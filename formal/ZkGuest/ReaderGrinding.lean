module

public import ZkGuest.ReaderSumcheck
public import ZkGuest.Sumloop

@[expose] public section

/-! Grinding checks the low bits of the absorbed rate and permutes once more before sampling. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fs new a : F} {b : Bool} {bits : ℕ}

def workCells (bits : ℕ) : ℕ := if bits = 0 then 0 else 8

theorem block_span (read : Received Poseidon.permute m 1 fs new a) :
    Span m fs new b true 8 (readPadded Poseidon.permute 8) (cells m a 8) := by
  refine ⟨by rw [read.2.2, read.1, Nat.mul_one], fun s tail hs _ ht => ?_⟩
  rw [← read.1] at ht
  exact read_root read hs (by rw [ht, take_cells_append])

theorem work_span (zero : cells m 8 8 = List.replicate 8 0)
    (work : Ground Poseidon.permute m bits fs new) :
    Span m fs new true true (workCells bits) (checkPowGrinding Poseidon.permute bits) () := by
  unfold workCells checkPowGrinding
  by_cases no : bits = 0
  · rw [ite_eq_left no, ite_eq_left no, work.1 no]
    exact Span.result _
  obtain ⟨mid, read, low, perm, ptr⟩ := work.2 no
  rw [ite_eq_right no, ite_eq_right no]
  have at_rate : (cells m mid 16).getD capacity 0 = cell m (mid + 8) := by
    rw [show 16 = 8 + 8 from rfl, cells_add, cells_eight, cells_eight]
    rfl
  refine (block_span (b := true) read).bind (k := 0) ?_
  refine ⟨by rw [natToF_zero, add_zero, ptr], fun s tail hs hf _ => ?_⟩
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hs, at_rate, low, beq_self_eq_true,
    show (require true : VerifierM Id Unit) = pure () from rfl, StateT.run_pure]
  rw [duplex_run, shifted, perm, zero, hs, Nat.add_zero]

theorem commitment_span {root pt ans : F} (zero : cells m 8 8 = List.replicate 8 0)
    (read : Committed Poseidon.permute m 1 fs new root pt ans) (vars : ℕ) :
    Span m fs new false true 16 (WhirCommitment.parse Poseidon.permute vars 1)
      ⟨vars, cells m root 8, efs m pt 1, efs m ans 1⟩ := by
  obtain ⟨mid, next, recv, draw, val, pad⟩ := read
  rw [WhirCommitment.parse, nextBaseScalars]
  refine (block_span recv).bind (k := 8) ?_
  refine (squeezeMany (n := 1) (k := 0) zero rfl draw).start ?_
  exact (receive (n := 1) (k := 0) rfl val pad).bind (k := 0) (Span.result _)

end ZkGuest.Reader
