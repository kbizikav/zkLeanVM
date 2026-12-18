module

public import ZkGuest.ReaderMaskedFold
public import ZkGuest.ReaderMaskedWhir
public import ZkGuest.SaltedSwitch

@[expose] public section

/-! The guest absorbs both consecutive roots in one call. The verifier reads the two blocks separately, with the same state after the second block. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fs mid dst a : F} {b c : Bool} {k : ℕ} {α : Type}

private theorem root_block {s : State} {xs : List F}
    (h : (s.transcript.toList.drop s.offset).take 8 = xs) (len : xs.length = 8) :
    (nextBaseScalars (m := Id) Poseidon.permute 8).run s =
      pure (xs, { s with
        offset := s.offset + 8, rateFresh := true,
        sponge := observe Poseidon.permute s.sponge xs }) := by
  have rd := read_chunk (s := s) (n := 8) rfl h len (by
    rw [List.drop_eq_nil_of_le len.le]; rfl)
  rwa [List.take_of_length_le len.le] at rd

theorem roots {f : List F → List F → VerifierM Id α} {x : α}
    (h : Received Poseidon.permute m 2 fs mid a)
    (tail : WithPaths m mid dst true c k (f (cells m a 8) (cells m (a + 8) 8)) x) :
    WithPaths m fs dst b c (16 + k) (do
      let left ← nextBaseScalars Poseidon.permute 8
      let right ← nextBaseScalars Poseidon.permute 8
      f left right) x := by
  obtain ⟨rfl, val, step⟩ := h
  obtain ⟨ptr, opens, run⟩ := tail
  let a := cell m (fs + 16)
  change cell m (mid + 16) = a + natToF 16 at step
  refine ⟨by rw [ptr, step, natToF_add, add_assoc], opens, fun s rest paths hs hf ht ho => ?_⟩
  rw [cells_add, ← step, cells_add m _ 8 8, List.append_assoc, List.append_assoc] at ht
  have left := root_block (s := s) (xs := cells m a 8) (by rw [ht, take_cells_append]) (length_cells _ _ _)
  let t := { s with
    offset := s.offset + 8, rateFresh := true,
    sponge := observe Poseidon.permute s.sponge (cells m a 8) }
  have next : t.transcript.toList.drop t.offset =
      cells m (a + 8) 8 ++ (cells m (cell m (mid + 16)) k ++ rest) := by
    simp only [t, ← List.drop_drop, ht, drop_cells_append]
    rfl
  have right := root_block (s := t) (xs := cells m (a + 8) 8)
    (by rw [next, take_cells_append]) (length_cells _ _ _)
  let u := { t with
    offset := t.offset + 8, rateFresh := true,
    sponge := observe Poseidon.permute t.sponge (cells m (a + 8) 8) }
  have sponge : u.sponge = cells m mid 16 := by
    rw [val, cells_add m (cell m (fs + 16)) 8 8, absorb, absorb, absorb, take_cells_append, drop_cells_append,
      List.take_of_length_le (length_cells m _ 8).le]
    simp only [u, t, hs, observe]
    rfl
  have rem : u.transcript.toList.drop u.offset = cells m (cell m (mid + 16)) k ++ rest := by
    change t.transcript.toList.drop (t.offset + 8) = _
    rw [← List.drop_drop, next, drop_cells_append]
  rw [StateT.run_bind, left, pure_bind, StateT.run_bind, right, pure_bind,
    run u rest paths sponge rfl rem ho]
  simp only [u, t, shifted, Nat.add_assoc, show 8 + (8 + k) = 16 + k by omega]

end ZkGuest.Reader.Masked
