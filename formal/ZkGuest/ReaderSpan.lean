module

public import ZkGuest.ChallengeRun

@[expose] public section

/-! Replay a contiguous part of a guest proof on any transcript with the same next cells. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def shifted (m : Memory) (s : State) (fs : F) (fresh : Bool) (n : ℕ) : State :=
  { s with sponge := cells m fs 16, rateFresh := fresh, offset := s.offset + n }

/-- The VM pointer and the verifier's transcript cursor advance together.
The caller keeps the entire remaining suffix and all auxiliary openings. -/
def Span {α : Type} (m : Memory) (fs new : F) (before after : Bool) (n : ℕ)
    (p : VerifierM Id α) (x : α) : Prop :=
  cell m (new + 16) = cell m (fs + 16) + natToF n ∧
    ∀ (s : State) tail, s.sponge = cells m fs 16 → s.rateFresh = before →
      s.transcript.toList.drop s.offset = cells m (cell m (fs + 16)) n ++ tail →
      p.run s = pure (x, shifted m s new after n)

variable {m : Memory} {fs mid new a : F} {b c d : Bool} {n k : ℕ} {α β : Type}

theorem Span.result (x : α) : Span m fs fs b b 0 (pure x) x := by
  refine ⟨by rw [natToF_zero, add_zero], fun s _ hs hf _ => ?_⟩
  rw [StateT.run_pure, shifted, ← hs, ← hf, Nat.add_zero]

theorem Span.bind {p : VerifierM Id α} {f : α → VerifierM Id β} {x : α} {y : β}
    (h : Span m fs mid b c n p x) (g : Span m mid new c d k (f x) y) :
    Span m fs new b d (n + k) (p >>= f) y := by
  refine ⟨by rw [g.1, h.1, natToF_add, add_assoc], fun s tail hs hf ht => ?_⟩
  rw [cells_add, List.append_assoc, ← h.1] at ht
  rw [StateT.run_bind, h.2 s _ hs hf ht, pure_bind, g.2 _ tail rfl rfl ?_]
  · simp only [shifted, add_assoc]
  · simp only [shifted, ← List.drop_drop, ht, drop_cells_append]

theorem Span.start {p : VerifierM Id α}
    {f : α → VerifierM Id β} {x : α} {y : β}
    (h : Span m fs mid b c 0 p x) (g : Span m mid new c d n (f x) y) :
    Span m fs new b d n (p >>= f) y := by
  simpa only [Nat.zero_add] using h.bind g

private theorem observed {xs : List F} (len : xs.length = 8 * (k + 1)) (s : State) :
    (observeMany (m := Id) Poseidon.permute xs).run s =
      pure ((), { s with
        sponge := absorb Poseidon.permute (k + 1) s.sponge xs, rateFresh := true }) := by
  induction k generalizing xs s with
  | zero =>
    have he : xs.length = rate := len
    have ne := List.isEmpty_eq_false_iff.mpr (show xs ≠ [] by rintro rfl; contradiction)
    rw [observeMany, dite_eq_left he.le, ite_eq_right (by simp [ne]), he, Nat.sub_self,
      List.replicate_zero, List.append_nil, absorb, absorb, List.take_of_length_le len.le,
      List.take_of_length_le (Chain.Permutation.length _).le]
    rfl
  | succ k ih =>
    have more : ¬ xs.length ≤ rate := by rw [len, rate]; omega
    have rest : (xs.drop rate).length = 8 * (k + 1) := by rw [List.length_drop, len, rate]; omega
    rw [observeMany, dite_eq_right more, StateT.run_bind, absorb,
      List.take_of_length_le (Chain.Permutation.length _).le]
    exact ih rest { s with
      sponge := Poseidon.permute (s.sponge.take 8 ++ xs.take 8), rateFresh := true }

private theorem padded (pad : ∀ i, n ≤ i → i < k → cell m (a + natToF i) = 0) :
    ((cells m a k).drop n).all (· == 0) = true := by
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  rw [List.length_drop, length_cells] at hi
  simp only [List.getElem_drop, cells, List.getElem_map, List.getElem_range, beq_iff_eq]
  exact pad _ (by omega) (by omega)

theorem receive (hk : (5 * n + rate - 1) / rate = k + 1)
    (read : Received Poseidon.permute m (k + 1) fs new a)
    (pad : ∀ i, 5 * n ≤ i → i < 8 * (k + 1) → cell m (a + natToF i) = 0) :
    Span m fs new b true (8 * (k + 1)) (nextEFs Poseidon.permute n) (efs m a n) := by
  obtain ⟨rfl, sponge, tp⟩ := read
  refine ⟨tp, fun s tail hs _ ht => ?_⟩
  have size : s.offset + 8 * (k + 1) ≤ s.transcript.size := by
    have h := congrArg List.length ht
    rw [List.length_drop, List.length_append, length_cells, Array.length_toList] at h
    omega
  have enough : 5 * n ≤ 8 * (k + 1) := by rw [rate] at hk; omega
  have chunks : (5 * n + rate - 1) / rate * rate = 8 * (k + 1) := by rw [hk, rate, Nat.mul_comm]
  simp only [nextEFs, readPadded, StateT.run_bind, StateT.run_get, pure_bind, chunks,
    require, decide_eq_true size, ↓reduceIte, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left, ht, take_cells_append, padded pad, StateT.run_set,
    observed (k := k) (length_cells _ _ _), StateT.run_pure, parsed _ _ enough,
    shifted, hs, sponge]

theorem squeeze : Span m fs fs true false 0 (sampleEF Poseidon.permute) (ef m (fs + 8)) := by
  refine ⟨by rw [natToF_zero, add_zero], fun s _ hs hf _ => ?_⟩
  rw [sample_gamma hs hf, shifted, ← hs, Nat.add_zero]

theorem squeezeMany (zero : cells m 8 8 = List.replicate 8 0)
    (hk : (5 * n + rate - 1) / rate = k + 1)
    (h : Sampled Poseidon.permute m (k + 1) fs new a) :
    Span m fs new true false 0 (sampleEFs Poseidon.permute n) (efs m a n) := by
  refine ⟨by rw [natToF_zero, add_zero, h.2.2], fun s _ hs hf _ => ?_⟩
  rw [draw zero hk (by rw [rate] at hk; omega) h hs hf, shifted, Nat.add_zero]

theorem advanceSpan (zero : cells m 8 8 = List.replicate 8 0)
    (perm : cells m new 16 = Guest.duplex Poseidon.permute (cells m 8 8) (cells m fs 16))
    (tp : cell m (new + 16) = cell m (fs + 16)) :
    Span m fs new b true 0 (Verifier.duplex Poseidon.permute) () := by
  refine ⟨by rw [natToF_zero, add_zero, tp], fun s _ hs _ _ => ?_⟩
  rw [duplex_run, shifted, hs, perm, zero, Nat.add_zero]

end ZkGuest.Reader
