module

public import ZkGuest.Recursion
public import ZkGuest.Records
public import ZkLeanVM.Fs.Seed

@[expose] public section

/-!
# The start of the two compiled proof readers

The caller supplies a capacity and a public input. The proof starts with
the dimensions. The masked reader absorbs two mode tags before the public
input. Neither reader consumes a proof element for the tags or the input.
-/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM.Guest ZkLeanVM.Chain ZkLeanVM.Fs

def dimensions (masked : Bool) : List F :=
  if masked then [1, 20, 19, 18, 15, 0, 0, 0] else [4, 19, 18, 17, 14, 0, 0, 0]

variable (π : List F → List F) (m : Memory)

def observe (st chunk : List F) : List F := (π (st.take 8 ++ chunk)).take 16

/-- The dimensions occupy eight cells even though only five entries encode
parameters. The padding and the position of the next read matter for replay. -/
def Read (masked : Bool) (cap x : List F) (tp out : F) : Prop :=
  cells m tp 8 = dimensions masked ∧ cell m (out + 16) = tp + 8 ∧
  ∀ p : Option Profile, p.any (·.zkWhir) = masked → p.any (·.zkPiop) = masked →
    cells m out 16 = (seedObs p x ++ [dimensions masked]).foldl (observe π) cap

def AtDimensions (masked : Bool) (fp : F) : Prop :=
  Read π m masked (cells m (cell m (fp + 3)) 8) (cells m (cell m (fp + 2)) 8)
    (cell m (fp + 6)) (cell m (fp + if masked then 95 else 34)) ∧
    InN m (cell m (fp + 6)) 8

/-- The masked opening supplies its root alone. The plain opening also
samples one point and reads the proof's answer there. -/
def Header (masked : Bool) (fp : F) : Prop :=
  AtDimensions π m masked fp ∧
    if masked then
      Receipt π m 1 (cell m (fp + 95)) (cell m (fp + 98)) (cell m (fp + 100))
    else
      CommitmentRead π m 1 (cell m (fp + 34)) (cell m (fp + 40)) (cell m (fp + 42))
        (cell m (fp + 43)) (cell m (fp + 44))

def initial (masked : Bool) (cap : List F) : List F :=
  if masked then (observe π (observe π cap zkWhirModeObservation) zkPiopModeObservation).take 8
  else cap

theorem copied {fp : F} (one : ef m 32 = 1)
    (h : ef m (cell m (fp + 3)) = ef m (cell m (fp + 7)) * ef m 32)
    (a : cell m (fp + 25) = cell m (fp + 7) + 3)
    (b : cell m (fp + 26) = cell m (fp + 3) + 3)
    (h' : ef m (cell m (fp + 26)) = ef m (cell m (fp + 25)) * ef m 32) :
    cells m (cell m (fp + 7)) 8 = cells m (cell m (fp + 3)) 8 := by
  simp only [one, mul_one] at h h'
  exact (cells_eight_of_ef m b a h h').symm

theorem after_modes {fp : F} (cap : cells m (fp + 8) 8 = cells m (cell m (fp + 3)) 8)
    (whir : cells m (fp + 32) 8 = zkWhirModeObservation)
    (piop : cells m (fp + 40) 8 = zkPiopModeObservation)
    (h : Pos π m (fp + 8) (fp + 32) (fp + 54) false none true)
    (h' : Pos π m (fp + 54) (fp + 40) (fp + 76) false none true) :
    cells m (fp + 76) 8 = initial π true (cells m (cell m (fp + 3)) 8) := by
  have half (a : F) : cells m a 8 = (cells m a 16).take 8 := by
    rw [cells_add m a 8 8, take_cells_append]
  rw [half (fp + 76), pos_full π m h', half (fp + 54), pos_full π m h,
    whir, piop, cap, initial, ite_eq_left rfl, observe, observe,
    List.take_of_length_le (length_cells m _ 8).le]

theorem received {fp start a b tp : F} {masked : Bool}
    (hc : cells m start 8 = initial π masked (cells m (cell m (fp + 3)) 8))
    (ht : cell m (start + 16) = cell m (fp + 6))
    (ho : Observe.Spec π m a) (h₁ : cell m (a + 2) = start)
    (h₂ : cell m (a + 3) = cell m (fp + 2))
    (hr : Receipt π m 1 (cell m (b + 2)) (cell m (b + 3)) (cell m (b + 4)))
    (h₃ : cell m (b + 2) = cell m (a + 4))
    (h₄ : cell m (b + 3) = cell m (fp + if masked then 95 else 34))
    (h₅ : cell m (b + 4) = tp)
    (hd : cells m tp 8 = dimensions masked) : AtDimensions π m masked fp := by
  rw [Observe.Spec, h₁, h₂, hc, ht] at ho
  rw [Receipt, Received, h₃, h₄, h₅, ho.1, ho.2] at hr
  obtain ⟨⟨rfl, state, next⟩, bounds⟩ := hr
  refine ⟨⟨hd, next, fun p hw hp => ?_⟩, bounds⟩
  rw [state, absorb, absorb, seedObs, hw, hp, Nat.mul_one,
    List.take_of_length_le (length_cells m _ 8).le, hd]
  cases masked
  · simp only [initial, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
      List.foldl_cons, List.foldl_nil, observe, List.take_of_length_le (length_cells m _ 8).le]
  · rfl

/-- The plain reader checks the lift's fixed dimensions. -/
theorem plain {fp : F} (one : ef m 32 = 1) (h : Rec1.Post π m fp) : Header π m false fp := by
  obtain ⟨a, b, c, d, e, _, _, _, _, _, _, _, ptr, s, x, obs, st, next, recv, out, tp,
    p5, p6, p7, p0, p1, p2, p3, p4, _, _, _, _, _, fromFS, _, commit, toFS, root, pt, ev, _⟩ := h
  rw [fromFS, toFS, root, pt, ev] at commit
  refine ⟨received π m (masked := false) (copied m one b c d e)
    (by simpa only [a, guest_code] using ptr) obs s x recv (next.trans st.symm) out tp ?_, commit⟩
  rw [cells_eight, p0, p1, p2, p3, p4, p5, p6, p7]
  rfl

abbrev Masked.Post (fp : F) := Header π m true fp

/-- The same frame supplies the returned claim, the caller's arguments
and the actual state that the rest of the reader uses. -/
def Started (p : Program) (pc : F) (masked : Bool) (e : Execution)
    (fp : F) (cap x : List F) (c : BClaim) : Prop :=
  ReaderFrame π p pc e fp cap x c ∧ Header π e.memory masked fp

def Runs (p : Program) (pc : F) (masked : Bool) (e : Execution) : Prop :=
  ∀ d fp, After π p e.memory e.steps d ⟨pc, fp⟩ →
    ∃ d', After π p e.memory e.steps d' ⟨cell e.memory fp, cell e.memory (fp + 1)⟩ ∧
      Header π e.memory masked fp

variable {π} {p : Program} {pc : F} {masked : Bool} {e : Execution}

theorem Runs.returns (r : Runs π p pc masked e) :
    Returns π p e.memory e.steps pc := fun d fp h =>
  (r d fp h).imp fun _ s => s.1

theorem Runs.started {fp cap x c} (r : Runs π p pc masked e)
    (h : ReaderFrame π p pc e fp cap x c) : Started π p pc masked e fp cap x c := by
  refine ⟨h, ?_⟩
  obtain ⟨d, call, _⟩ := h
  obtain ⟨_, _, hh⟩ := r d fp call
  exact hh

/-- The prefix of `verifyExecutionM` after it installs the initial capacity. -/
def readDimensions (p : Option Profile) (x : List F) : VerifierM Id (List F) := do
  if p.any (·.zkWhir) then observeMany (m := Id) Poseidon.permute zkWhirModeObservation
  if p.any (·.zkPiop) then observeMany (m := Id) Poseidon.permute zkPiopModeObservation
  observeMany (m := Id) Poseidon.permute x
  nextBaseScalars (m := Id) Poseidon.permute (2 + tables.length)

private theorem absorb_eight {x : List F} (h : x.length = 8) (s : State) :
    (observeMany (m := Id) Poseidon.permute x).run s =
      pure ((), { s with sponge := observe Poseidon.permute s.sponge x, rateFresh := true }) := by
  have hne : x.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by rintro rfl; contradiction)
  rw [observeMany, dite_eq_left (show x.length ≤ rate from h.le), ite_eq_right (by simp [hne]),
    h, rate, Nat.sub_self, List.replicate_zero, List.append_nil, observe,
    List.take_of_length_le (show (Poseidon.permute _).length ≤ 16 by exact le_refl 16)]
  rfl

theorem read_chunk {s : State} {xs : List F} {n : ℕ}
    (hpad : (n + rate - 1) / rate * rate = 8)
    (ht : (s.transcript.toList.drop s.offset).take 8 = xs) (hl : xs.length = 8)
    (hp : (xs.drop n).all (· == 0) = true) :
    (readPadded (m := Id) Poseidon.permute n).run s =
      pure (xs.take n, { s with
        offset := s.offset + 8, sponge := observe Poseidon.permute s.sponge xs, rateFresh := true }) := by
  have hs : s.offset + 8 ≤ s.transcript.size := by
    rw [Array.size_eq_length_toList]
    rw [← ht, List.length_take, List.length_drop] at hl
    omega
  simp only [readPadded, StateT.run_bind, StateT.run_get, pure_bind, hpad, require,
    decide_eq_true hs, ↓reduceIte, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left, ht, hp, StateT.run_set, absorb_eight hl, StateT.run_pure]

/-- For any completion of the same header, the two readers agree on the
dimensions, the sponge and the next proof position. -/
theorem Read.verifier {m : Memory} {masked : Bool} {cap x : List F} {tp out : F}
    (r : Read Poseidon.permute m masked cap x tp out)
    (hc : cap.length = 8) (hx : x.length = 8) {p : Option Profile}
    (hw : p.any (·.zkWhir) = masked) (hp : p.any (·.zkPiop) = masked)
    {proof : Proof} (ht : proof.transcript.toList.take 8 = cells m tp 8) :
    cell m (out + 16) = tp + 8 ∧
    (readDimensions p x).run (State.start cap proof) =
      pure ((dimensions masked).take 5,
        { State.start cap proof with sponge := cells m out 16, rateFresh := true, offset := 8 }) := by
  refine ⟨r.2.1, ?_⟩
  have hr := ht.trans r.1
  rw [r.2.2 p hw hp, readDimensions, seedObs, hw, hp]
  have hs (v : List F) : observe Poseidon.permute (State.start cap proof).sponge v =
      observe Poseidon.permute cap v := by
    rw [observe, observe, State.start, List.take_left' hc, List.take_of_length_le hc.le]
  have len : (dimensions masked).length = 8 := by cases masked <;> rfl
  have pad : ((dimensions masked).drop 5).all (· == 0) = true := by cases masked <;> rfl
  cases masked <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil, StateT.run_bind,
    pure_bind, absorb_eight hx, absorb_eight (show zkWhirModeObservation.length = 8 by rfl),
    absorb_eight (show zkPiopModeObservation.length = 8 by rfl), hs]
  all_goals exact read_chunk (n := 5) rfl hr len pad

end ZkGuest.Reader
