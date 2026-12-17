module

public import ZkGuest.Challenges
public import ZkGuest.Commitment
public import ZkLeanVM.Chain.Permutation

@[expose] public section

/-! The challenges used by the statement verifier are those in the VM frame. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

private abbrev advance := Guest.duplex Poseidon.permute (List.replicate 8 0)

private theorem rates_last (k : ℕ) (v : List F) :
    rates Poseidon.permute (List.replicate 8 0) (k + 1) v =
      rates Poseidon.permute (List.replicate 8 0) k v ++ ((advance^[k]) v).drop 8 := by
  induction k generalizing v with
  | zero => simp [rates]
  | succ k ih =>
    rw [rates, ih, rates, List.append_assoc, Function.iterate_succ_apply]

private theorem duplex_run (s : State) :
    (Verifier.duplex (m := Id) Poseidon.permute).run s =
      pure ((), { s with sponge := advance s.sponge, rateFresh := true }) := by
  unfold advance Guest.duplex
  rw [List.take_of_length_le (Chain.Permutation.length _).le]
  rfl

private theorem read_rate (s : State) (hf : s.rateFresh = true) :
    (sampleRate (m := Id)).run s =
      pure (s.sponge.drop 8, { s with rateFresh := false }) := by
  simp only [sampleRate, StateT.run_bind, StateT.run_get, pure_bind, require, hf,
    ↓reduceIte, StateT.run_set, StateT.run_pure]
  rfl

private theorem read_rates (k : ℕ) (s : State) (hf : s.rateFresh = true) :
    (sampleRates (m := Id) Poseidon.permute (k + 1)).run s =
      pure (rates Poseidon.permute (List.replicate 8 0) (k + 1) s.sponge,
        { s with sponge := (advance^[k]) s.sponge, rateFresh := false }) := by
  induction k with
  | zero =>
    rw [sampleRates, read_rate _ hf, rates, rates, List.append_nil]
    rfl
  | succ k ih =>
    rw [sampleRates, rates_last (k + 1), Function.iterate_succ_apply']
    · simp only [StateT.run_bind, ih, pure_bind, duplex_run, read_rate, StateT.run_pure]
    · simp

private theorem embedded (xs : List EF) : embedEF (xs.flatMap EF.toList) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact congrArg (x :: ·) ih

private theorem parsed (m : Memory) (a : F) {n k : ℕ} (h : 5 * n ≤ 8 * k) :
    embedEF ((cells m a (8 * k)).take (5 * n)) = efs m a n := by
  conv => lhs; arg 1; arg 2; arg 3; rw [← Nat.add_sub_of_le h]
  rw [cells_add, take_cells_append, ← flat_efs, embedded]

variable {m : Memory} {s : State} {fs new a : F}
  (zero : cells m 8 8 = List.replicate 8 0)

include zero in
theorem draw {n k : ℕ} (hk : (5 * n + rate - 1) / rate = k + 1)
    (enough : 5 * n ≤ 8 * (k + 1)) (sample : Sampled Poseidon.permute m (k + 1) fs new a)
    (hs : s.sponge = cells m fs 16) (hf : s.rateFresh = true) :
    (sampleEFs (m := Id) Poseidon.permute n).run s =
      pure (efs m a n, { s with sponge := cells m new 16, rateFresh := false }) := by
  have flat := sample.1
  have last := sample.2.1
  rw [zero] at flat last
  simp only [sampleEFs, hk, StateT.run_bind, read_rates _ _ hf, pure_bind, StateT.run_pure,
    hs, ← flat, parsed m a enough, last, Nat.add_sub_cancel]

include zero in
private theorem permuted (call : Pos Poseidon.permute m fs 8 new false none true)
    (hs : s.sponge = cells m fs 16) :
    (Verifier.duplex (m := Id) Poseidon.permute).run s =
      pure ((), { s with sponge := cells m new 16, rateFresh := true }) := by
  rw [duplex_run, pos_duplex _ _ call, zero, hs]

private theorem sample_gamma (hs : s.sponge = cells m fs 16) (hf : s.rateFresh = true) :
    (sampleEF (m := Id) Poseidon.permute).run s =
      pure (ef m (fs + 8), { s with rateFresh := false }) := by
  have flat : (sampleEFs (m := Id) Poseidon.permute 1).run s =
      pure ([ef m (fs + 8)], { s with rateFresh := false }) := by
    have hn : (5 * 1 + rate - 1) / rate = 1 := rfl
    simp only [sampleEFs, hn, sampleRates, StateT.run_bind, read_rate _ hf, pure_bind,
      StateT.run_pure, hs, drop_cells, cells_eight]
    rfl
  simp only [sampleEF, StateT.run_bind, flat, pure_bind, StateT.run_pure]

def padAt (m : Memory) (masked : Bool) (fp : F) : List EF :=
  if masked then efs m (cell m (fp + 103)) zkPadVars else []

def gammaAt (m : Memory) (masked : Bool) (fp : F) : EF :=
  ef m (gammaState m masked fp + 8)

def betaAt (m : Memory) (masked : Bool) (fp : F) : List EF :=
  efs m (betaPtr m masked fp) 4

abbrev Rest := List EF → EF → List EF → VerifierM Id Unit

def beforeLogUp (masked : Bool) (rest : Rest) : VerifierM Id Unit := do
  let mut pad := []
  if masked then
    pad ← sampleEFs (m := Id) Poseidon.permute zkPadVars
    Verifier.duplex (m := Id) Poseidon.permute
  let gamma ← sampleEF (m := Id) Poseidon.permute
  Verifier.duplex (m := Id) Poseidon.permute
  let beta ← sampleEFs (m := Id) Poseidon.permute 4
  rest pad gamma beta

include zero in
theorem Draws.run {masked : Bool} {fp : F} (h : Draws Poseidon.permute m masked fp)
    (hs : s.sponge = cells m (cell m (fp + if masked then 98 else 40)) 16)
    (hf : s.rateFresh = true) (rest : Rest) :
    (beforeLogUp masked rest).run s =
      (rest (padAt m masked fp) (gammaAt m masked fp) (betaAt m masked fp)).run
        { s with sponge := cells m (betaState m masked fp) 16, rateFresh := false } := by
  obtain ⟨pad, b, p, _, sample⟩ := h
  have beta : ∀ u : State, u.sponge = cells m b 16 → u.rateFresh = true →
      (sampleEFs (m := Id) Poseidon.permute 4).run u =
        pure (betaAt m masked fp,
          { u with sponge := cells m (betaState m masked fp) 16, rateFresh := false }) := fun _ hb fresh =>
    draw zero rfl (by decide) sample hb fresh
  cases masked
  · have hg : s.sponge = cells m (gammaState m false fp) 16 := hs
    simp only [beforeLogUp, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, pure_bind,
      sample_gamma hg hf, permuted zero p, hg, beta, padAt, gammaAt]
  · obtain ⟨z, hz, _⟩ := pad
    have pads := draw (n := zkPadVars) zero rfl (by decide) z hs hf
    simp only [beforeLogUp, ↓reduceIte, StateT.run_bind, pure_bind, pads, padAt, gammaAt,
      permuted zero hz, sample_gamma (m := m) (fs := gammaState m true fp), permuted zero p, beta]

end ZkGuest.Reader
