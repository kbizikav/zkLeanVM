module

public import ZkGuest.Parameters

@[expose] public section

/-!
# The first commitment in the compiled proof readers

At a masked opening the verifier reads the eight root cells and nothing
else. At a plain opening it uses the new rate for its evaluation point
and consumes one additional padded chunk for the answer.
-/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM.Guest

variable {m : Memory} {fs new tp : F}

private theorem read_root {s : State} (hr : Received Poseidon.permute m 1 fs new tp)
    (hs : s.sponge = cells m fs 16)
    (ht : (s.transcript.toList.drop s.offset).take 8 = cells m tp 8) :
    (nextBaseScalars (m := Id) Poseidon.permute 8).run s =
      pure (cells m tp 8, { s with
        offset := s.offset + 8, sponge := cells m new 16, rateFresh := true }) := by
  have h := read_chunk (s := s) (n := 8) rfl ht (length_cells m _ _) (by
    rw [List.drop_eq_nil_of_le (length_cells m _ 8).le]; rfl)
  rw [hs, List.take_of_length_le (length_cells m _ 8).le] at h
  rw [hr.2.1, absorb, absorb, Nat.mul_one, List.take_of_length_le (length_cells m _ 8).le]
  exact h

private theorem empty_read (s : State) (hs : s.offset ≤ s.transcript.size) :
    (readPadded (m := Id) Poseidon.permute 0).run s = pure ([], s) := by
  have hp : (0 + rate - 1) / rate * rate = 0 := rfl
  simp only [readPadded, StateT.run_bind, StateT.run_get, pure_bind, hp, Nat.add_zero,
    require, decide_eq_true hs, ↓reduceIte, Array.toList_extract, List.extract_eq_take_drop,
    Nat.sub_self, List.take_zero, List.drop_zero, List.all_nil, StateT.run_set]
  rw [observeMany]
  rfl

private theorem parsed_masked {s : State} {n : ℕ}
    (hr : Received Poseidon.permute m 1 fs new tp) (hs : s.sponge = cells m fs 16)
    (ht : (s.transcript.toList.drop s.offset).take 8 = cells m tp 8) :
    (WhirCommitment.parse (m := Id) Poseidon.permute n 0).run s =
      pure (⟨n, cells m tp 8, [], []⟩, { s with
        offset := s.offset + 8, sponge := cells m new 16, rateFresh := true }) := by
  have hsize : s.offset + 8 ≤ s.transcript.size := by
    have h := length_cells m tp 8
    rw [← ht, List.length_take, List.length_drop] at h
    rw [Array.size_eq_length_toList]
    omega
  have hz (state : State) : (sampleEFs (m := Id) Poseidon.permute 0).run state =
      pure ([], state) := rfl
  simp only [WhirCommitment.parse, StateT.run_bind, read_root hr hs ht, pure_bind,
    hz, nextEFs, Nat.mul_zero, StateT.run_pure]
  rw [empty_read _ hsize]
  rfl

private theorem sample_one (s : State) (fresh : s.rateFresh = true) :
    (sampleEFs (m := Id) Poseidon.permute 1).run s =
      pure (embedEF ((s.sponge.drop 8).take 5), { s with rateFresh := false }) := by
  have hn : (5 * 1 + rate - 1) / rate = 1 := rfl
  simp only [sampleEFs, hn, sampleRates, sampleRate, StateT.run_bind, StateT.run_get, pure_bind,
    require, fresh, ↓reduceIte, StateT.run_set, StateT.run_pure]
  rfl

private theorem embed_one (m : Memory) (p : F) :
    embedEF ((cells m p 8).take 5) = [ef m p] := by rw [cells_eight]; rfl

private theorem parsed_plain {s : State} {n : ℕ} {pt ev : F}
    (hc : Committed Poseidon.permute m 1 fs new tp pt ev) (hs : s.sponge = cells m fs 16)
    (ht : (s.transcript.toList.drop s.offset).take 8 = cells m tp 8)
    (he : (s.transcript.toList.drop (s.offset + 8)).take 8 = cells m ev 8) :
    (WhirCommitment.parse (m := Id) Poseidon.permute n 1).run s =
      pure (⟨n, cells m tp 8, [ef m pt], [ef m ev]⟩, { s with
        offset := s.offset + 16, sponge := cells m new 16, rateFresh := true }) := by
  obtain ⟨a, b, r, sample, answer, pad⟩ := hc
  have hp : ((cells m ev 8).drop 5).all (· == 0) = true := by
    have h5 : cell m (ev + 5) = 0 := pad 5 (by decide) (by decide)
    have h6 : cell m (ev + 6) = 0 := pad 6 (by decide) (by decide)
    have h7 : cell m (ev + 7) = 0 := pad 7 (by decide) (by decide)
    rw [cells_eight, h5, h6, h7]
    rfl
  have hpt : cells m pt 8 = (cells m a 16).drop 8 := by
    have h : Sampled Poseidon.permute m 1 a b pt := sample
    simpa only [Nat.mul_one, rates, List.append_nil] using h.1
  have hstate : cells m b 16 = cells m a 16 := sample.2.1
  have hout : cells m new 16 = observe Poseidon.permute (cells m a 16) (cells m ev 8) := by
    have h : Received Poseidon.permute m 1 b new ev := answer
    rw [h.2.1, absorb, absorb, Nat.mul_one, hstate, List.take_of_length_le (length_cells m _ 8).le]
    rfl
  simp only [WhirCommitment.parse, StateT.run_bind, read_root r hs ht, pure_bind,
    sample_one, ← hpt, embed_one, nextEFs, Nat.mul_one, StateT.run_pure]
  rw [read_chunk (n := 5) rfl he (length_cells m _ 8) hp]
  simp only [pure_bind, embed_one, hout]

def readPrefix (masked : Bool) (x : List F) : VerifierM Id WhirCommitment := do
  let cfg := if masked then stepConfig else liftConfig
  let profile := if masked then stepProfile else liftProfile
  let _ ← readDimensions (some profile) x
  WhirCommitment.parse (m := Id) Poseidon.permute cfg.numVariables
    (if profile.zkWhir then 0 else cfg.commitmentOodSamples)

def commitmentAt (m : Memory) (fp : F) (masked : Bool) : WhirCommitment :=
  if masked then ⟨stepConfig.numVariables, cells m (cell m (fp + 100)) 8, [], []⟩
  else ⟨liftConfig.numVariables, cells m (cell m (fp + 42)) 8,
    [ef m (cell m (fp + 43))], [ef m (cell m (fp + 44))]⟩

private theorem after_dimensions {masked : Bool} {x dims : List F} {s t : State}
    (h : (readDimensions (some (if masked then stepProfile else liftProfile)) x).run s =
      pure (dims, t)) :
    (readPrefix masked x).run s =
      (WhirCommitment.parse (m := Id) Poseidon.permute
        (if masked then stepConfig else liftConfig).numVariables (if masked then 0 else 1)).run t := by
  simp only [readPrefix, StateT.run_bind, h, pure_bind]
  cases masked <;> rfl

private theorem positions {π : List F → List F} {pt ev start : F}
    (hc : Committed π m 1 fs new tp pt ev)
    (hs : cell m (fs + 16) = start + 8) :
    tp = start + 8 ∧ ev = start + 8 + 8 ∧ cell m (new + 16) = start + natToF 24 := by
  obtain ⟨a, b, r, s, e, _⟩ := hc
  have hr := r.1.trans hs
  have he : ev = start + 8 + 8 :=
    e.1.trans (s.2.2.trans (r.2.2.trans (congrArg (· + 8) hr)))
  refine ⟨hr, he, ?_⟩
  rw [e.2.2, he, add_assoc, add_assoc]
  rfl

/-- The VM can read the entire prefix in one slice, with its bounds check. -/
theorem Header.read_slice {π : List F → List F} {fp : F} {masked : Bool}
    (h : Header π m masked fp) :
    let start := cell m (fp + 6)
    let size := if masked then 16 else 24
    m.readSlice start size = some (cells m start size) := by
  refine (readSlice_eq_some m _ _ _).mpr ⟨?_, rfl⟩
  cases masked
  · obtain ⟨root, ev, _⟩ := positions h.2.1 h.1.1.2.1
    refine inN_append (n := 8) (k := 16) h.1.2 (inN_append (n := 8) (k := 8) ?_ ?_)
    · rw [show natToF 8 = 8 from rfl, ← root]
      exact h.2.2.1
    · rw [show natToF 8 = 8 from rfl, ← ev]
      exact h.2.2.2
  · refine inN_append (n := 8) (k := 8) h.1.2 ?_
    rw [show natToF 8 = 8 from rfl, ← h.2.1.1.trans h.1.1.2.1]
    exact h.2.2

/-- Any completion of the prefix in the reader's frame yields the same
commitment and the same sponge. The next proof cell is at offset 16
for the step proof and 24 for the lift proof. -/
theorem Header.verifier {fp : F} {masked : Bool} (h : Header Poseidon.permute m masked fp)
    {proof : Proof} {suffix : List F}
    (ht : proof.transcript.toList =
      cells m (cell m (fp + 6)) (if masked then 16 else 24) ++ suffix) :
    let post := cell m (fp + if masked then 98 else 40)
    let size := if masked then 16 else 24
    let start := State.start (cells m (cell m (fp + 3)) 8) proof
    cell m (post + 16) = cell m (fp + 6) + natToF size ∧
    (readPrefix masked (cells m (cell m (fp + 2)) 8)).run start =
      pure (commitmentAt m fp masked, { start with
        sponge := cells m post 16, rateFresh := true, offset := size }) := by
  have dims := h.1.1
  have hl := length_cells m (cell m (fp + 3)) 8
  have hx := length_cells m (cell m (fp + 2)) 8
  cases masked
  · have c : Committed Poseidon.permute m 1 (cell m (fp + 34)) (cell m (fp + 40))
        (cell m (fp + 42)) (cell m (fp + 43)) (cell m (fp + 44)) := h.2.1
    obtain ⟨root, ev, next⟩ := positions c dims.2.1
    rw [ite_eq_right (by decide), cells_add m _ 8 16, cells_add m _ 8 8,
      show natToF 8 = 8 from rfl, ← ev, ← root, List.append_assoc, List.append_assoc] at ht
    have first := (dims.verifier hl hx (p := some liftProfile) rfl rfl (proof := proof)
      (by rw [ht, take_cells_append])).2
    refine ⟨next, ?_⟩
    rw [after_dimensions (masked := false) first]
    simp only [commitmentAt, Bool.false_eq_true, ↓reduceIte]
    refine parsed_plain (n := liftConfig.numVariables) c rfl ?_ ?_
    · change (proof.transcript.toList.drop 8).take 8 = _
      rw [ht, drop_cells_append, take_cells_append]
    · change (proof.transcript.toList.drop (8 + 8)).take 8 = _
      rw [← List.drop_drop, ht, drop_cells_append, drop_cells_append, take_cells_append]
  · have r : Received Poseidon.permute m 1 (cell m (fp + 95)) (cell m (fp + 98))
        (cell m (fp + 100)) := h.2.1
    have root : cell m (fp + 100) = cell m (fp + 6) + 8 := r.1.trans dims.2.1
    rw [ite_eq_left rfl, cells_add m _ 8 8, show natToF 8 = 8 from rfl, ← root,
      List.append_assoc] at ht
    have first := (dims.verifier hl hx (p := some stepProfile) rfl rfl (proof := proof)
      (by rw [ht, take_cells_append])).2
    constructor
    · exact r.2.2.trans ((congrArg (· + 8) root).trans (by rw [add_assoc]; rfl))
    rw [after_dimensions (masked := true) first]
    simp only [commitmentAt, ↓reduceIte]
    refine parsed_masked (n := stepConfig.numVariables) r rfl ?_
    change (proof.transcript.toList.drop 8).take 8 = _
    rw [ht, drop_cells_append, take_cells_append]

end ZkGuest.Reader
