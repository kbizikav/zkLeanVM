module

public import ZkGuest.ReaderMaskedTotals

@[expose] public section

/-! After the sealed reads the verifier appends the numerator and denominator comparisons to the same ledger as the top and the layer checks. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open ZkStatement.Rpm

def difference (x y : Affine) := Affine.combine [(1, x), (0 - 1, y)]

def afterComparisons (g : Fraction × Ledger) (num den : Affine) : Ledger :=
  ⟨1356, g.2.relations ++ [g.1.1] ++ [difference num g.1.2.2.1] ++ [difference den g.1.2.2.2]⟩

variable {m : Memory} {fp : F} {code : List F} {g : Fraction × Ledger}
    {program : Program} {x cap : List F}

theorem compare {weights : ℕ → EF} {a b : Affine} {c w u v r s : EF}
    (x : Form weights a c w) (y : Form weights b u v)
    (constant : c = u + r) (mask : w = v + s) :
    Form weights (difference a b) r s := by
  obtain ⟨hc, hv⟩ := x
  obtain ⟨hb, hw⟩ := y
  constructor
  · simp only [difference, Affine.combine, Affine.const, List.foldl_cons, List.foldl_nil,
      hc, hb, constant]
    ring
  · rw [difference, padEval_combine]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv, hw, mask, constant]
    ring

def Relations (m : Memory) (fp : F) (n : ℕ) (l : Ledger) :=
  recorded m (cell m (fp + 123)) (cell m (fp + 9084)) (cell m (fp + 9300)) n l.relations

theorem compared {n d : Affine} (b : Blocks m fp) (writes : Writes m fp)
    (one : ef m 32 = 1) (ready : Ready m fp g)
    (truth : Chain.trueOf program (readerClaim m fp)) (h : Computed m fp program.bytecode n d) :
    Directories m fp ∧ Relations m fp 41 (afterComparisons g n d) := by
  obtain ⟨ptr, sums⟩ := b.sums (b.weights one) writes truth
  have ok (t : EF) :
      (padEval (scale m fp t) n, padEval (scale m fp t) d) =
        tally m fp t 15559 12588 15616 15609 := by
    obtain ⟨num, den⟩ := h (scale m fp t)
    rw [num, den, sums, computed_eq]
  have num := form_of_scale (m := m) (fp := fp) n (ef m (fp + 15559)) (ef m (fp + 12588))
    (fun t => congrArg Prod.fst (ok t))
  have den := form_of_scale (m := m) (fp := fp) d (ef m (fp + 15616)) (ef m (fp + 15609))
    (fun t => congrArg Prod.snd (ok t))
  have first := compare num ready.1.2.1 writes.num writes.numMask
  have second := compare den ready.1.2.2 writes.den writes.denMask
  exact ⟨ptr, (ready.2.2.1.push first).push second⟩

theorem sealed_span (h : MaskedInput.All Poseidon.permute m fp) (ready : Ready m fp g)
    (width : code.length = 2 ^ 21) :
    ∃ n d, Computed m fp code n d ∧
      Span m (cell m (fp + 9540)) (cell m (fp + 15523)) false true 656
        ((columns code (gammaAt m true fp) (betaAt m true fp) g.1).run g.2)
        (columnsAt m fp, afterComparisons g n d) := by
  have pt : g.1.2.1 = point m fp := ready.1.1
  obtain ⟨n, d, claim, cols⟩ := computed width h
    (l := { g.2 with relations := g.2.relations ++ [g.1.1] }) ready.2.1
  refine ⟨n, d, claim, ?_⟩
  simp only [columns, pt, assertZero, modify, StateT.run_bind, StateT.run_modifyGet, pure_bind,
    StateT.run_pure]
  refine cols.bind (k := 0) ?_
  simp only [advance, ready.2.1]
  exact Span.result _

def airOffset := offset + 656

theorem airOffset_eq : airOffset = 8448 := congrArg (· + 656) offset_eq

def resumeAir (m : Memory) (fp : F) (x cap : List F) (l : Ledger) (proof : Proof) :=
  (afterColumns x (commitmentAt m fp true) (padAt m true fp) (gammaAt m true fp)
    (betaAt m true fp) (columnsAt m fp, l)).run { State.start cap proof with
      sponge := cells m (cell m (fp + 15523)) 16, rateFresh := true, offset := airOffset }

structure AtAir (m : Memory) (fp : F) (program : Program) (x cap : List F)
    (g : Fraction × Ledger) (n d : Affine) : Prop where
  buses : AtBuses m fp program x cap g
  sums : Computed m fp program.bytecode n d
  pointers : Directories m fp
  checked : Relations m fp 41 (afterComparisons g n d)
  read : m.readSlice (cell m (fp + 6)) airOffset = some (cells m (cell m (fp + 6)) airOffset)
  cursor : cell m (cell m (fp + 15523) + 16) = cell m (fp + 6) + natToF airOffset
  replay : ∀ (proof : Proof) suffix, proof.transcript.toList =
    cells m (cell m (fp + 6)) airOffset ++ suffix →
    (verifyExecutionM (m := Id) Poseidon.permute (row stepConfig) (some stepProfile)
      program.bytecode x proof).run (State.start [] proof) =
        resumeAir m fp x cap (afterComparisons g n d) proof

theorem AtBuses.columns (b : AtBuses m fp program x cap g)
    (h : Checked Poseidon.permute m fp) (width : program.bytecode.length = 2 ^ 21)
    (truth : Chain.trueOf program (readerClaim m fp)) :
    ∃ n d, AtAir m fp program x cap g n d := by
  obtain ⟨link, reads⟩ := h.1.2.link
  obtain ⟨n, d, sums, span⟩ := sealed_span reads b.ready width
  obtain ⟨ptrs, checks⟩ := compared h.2.1 h.2.2 link.2.1 b.ready truth sums
  refine ⟨n, d, b, sums, ptrs, checks, ?_, ?_, fun proof suffix ht => ?_⟩
  · have start := ((readSlice_eq_some m _ _ _).mp b.read).1
    have tail := (sealed_feed reads).bounds
    rw [b.cursor] at tail
    exact (readSlice_eq_some m _ _ _).mpr ⟨inN_append start tail, rfl⟩
  · exact span.1.trans (by rw [b.cursor, add_assoc, ← natToF_add]; rfl)
  · have split : cells m (cell m (fp + 6)) airOffset = _ := cells_add m _ offset 656
    rw [split, List.append_assoc, ← b.cursor] at ht
    refine (b.replay proof _ ht).trans ?_
    let s : State := { State.start cap proof with
      sponge := cells m (cell m (fp + 9540)) 16, rateFresh := false, offset := offset }
    have run := span.2 s suffix rfl rfl (by
      change proof.transcript.toList.drop offset = _
      rw [ht, drop_cells_append])
    rw [resume, afterGkr, StateT.run_bind, run, pure_bind]
    rfl

def AirGap (m : Memory) (fp : F) (program : Program) (x cap : List F) : Prop :=
  ∃ g n d, AtAir m fp program x cap g n d ∧ ∀ (proof : Proof) suffix,
    proof.transcript.toList = cells m (cell m (fp + 6)) airOffset ++ suffix →
    (resumeAir m fp x cap (afterComparisons g n d) proof).run = none

theorem AtAir.gap {n d : Affine} (h : AtAir m fp program x cap g n d)
    (missing : ¬ ∃ proof, verifier (m := Id) Poseidon.permute (row stepConfig)
      (some stepProfile) program x proof = true) : AirGap m fp program x cap := by
  refine ⟨g, n, d, h, fun proof suffix ht => ?_⟩
  rw [← h.replay proof suffix ht]
  by_contra ne
  exact missing ⟨proof, Option.isSome_iff_ne_none.mpr ne⟩

end ZkGuest.Reader.Masked
