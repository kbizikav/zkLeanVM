module

public import ZkGuest.ReaderGrinding

@[expose] public section

/-! STIR indices use the low bits of the first n cells, with the remaining cells of the final rate discarded. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fs new a : F} {n : ℕ}

def indices (m : Memory) (a : F) (H n : ℕ) :=
  (List.range n).map fun j => (cell m (a + natToF j)).val % 2 ^ H

theorem indices_span (zero : cells m 8 8 = List.replicate 8 0)
    (positive : 0 < n) (h : Sampled Poseidon.permute m ((n + 7) / 8) fs new a) (H : ℕ) :
    Span m fs new true false 0 (sampleInRange Poseidon.permute H n) (indices m a H n) := by
  obtain ⟨k, hk⟩ : ∃ k, (n + 7) / 8 = k + 1 := ⟨(n + 7) / 8 - 1, by omega⟩
  rw [hk] at h
  obtain ⟨flat, last, addr⟩ := h
  rw [zero] at flat last
  have size : (n + rate - 1) / rate = k + 1 := by rw [rate]; omega
  have front : (cells m a (8 * (k + 1))).take n = cells m a n := by
    conv => lhs; arg 2; arg 3; rw [← Nat.add_sub_of_le (show n ≤ 8 * (k + 1) by omega)]
    rw [cells_add, take_cells_append]
  refine ⟨by rw [natToF_zero, add_zero, addr], fun s tail hs hf _ => ?_⟩
  simp only [sampleInRange, size, StateT.run_bind, read_rates _ _ hf, pure_bind, StateT.run_pure,
    hs, ← flat, front, shifted, last, Nat.add_sub_cancel, Nat.add_zero]
  rw [indices, cells, List.map_map]
  rfl

end ZkGuest.Reader
