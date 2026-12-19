module

public import ZkLeanVM.Extract.MissingRoot
public import ZkLeanVM.Extract.Replay

@[expose] public section

/-!
# Extract a VM execution from a masked proof

The first read fixes the dimensions and the next chunk fixes the commitment. Binding both
to the proof removes the need to search a product of dimensions or unrelated roots.
-/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM.Fs

def instructionOK : Instruction → Bool
  | .poseidon16 _ _ _ offset _ => decide ((offset.getD 0).val < 2 ^ 26)
  | .extensionOp _ _ n _ _ => decide (n < 2 ^ 24)
  | _ => true

theorem instruction_iff (i : Instruction) : instructionOK i = true ↔ i.WellFormed := by
  cases i <;> simp [instructionOK, Instruction.WellFormed]

/-- Reject oversized extension operations even when the input program is dishonest. -/
def programOK (p : Program) : Bool := p.code.all instructionOK

theorem program_iff (p : Program) : programOK p = true ↔ p.WellFormed := by
  simp only [programOK, Array.all_eq_true, instruction_iff, Program.WellFormed]

def sizeOK (e : Execution) :=
  (List.range 27).any fun k => decide (16 ≤ k ∧ e.memory.size = 2 ^ k)

private theorem size_iff (e : Execution) :
    sizeOK e = true ↔ ∃ k : Nat, e.memory.size = 2 ^ k ∧ 16 ≤ k ∧ k ≤ 26 := by
  simp only [sizeOK, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨k, upper, lower, size⟩ => ⟨k, size, lower, Nat.le_of_lt_succ upper⟩,
    fun ⟨k, size, lower, upper⟩ => ⟨k, Nat.lt_succ_of_le upper, lower, size⟩⟩

/-- Reject excessive step counts before replaying an untrusted candidate. -/
def verify (limit : Nat) (p : Program) (input : List F) (e : Execution) : Bool :=
  decide (e.steps ≤ limit) && sizeOK e && decide (input.length = publicInputLen) &&
    ((List.finRange input.length).all fun i => decide (e.memory.cell i.val = input[i])) &&
    (Replay.run p e.memory e.steps ⟨0, e.fp⟩ 0).2.any fun out =>
      decide (out.pc = natToF p.endingPc)

theorem verify_iff (limit : Nat) (p : Program) (input : List F) (e : Execution) :
    verify limit p input e = true ↔ e.steps ≤ limit ∧ e.Valid Poseidon.permute p input := by
  simp only [verify, Replay.run_eq, Bool.and_eq_true, size_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const, Option.any_eq_true, Execution.Valid]
  constructor
  · rintro ⟨⟨⟨⟨cost, size⟩, len⟩, same⟩, ran⟩
    exact ⟨cost, size, len, fun i h => same ⟨i, h⟩, ran⟩
  · rintro ⟨cost, size, len, same, ran⟩
    exact ⟨⟨⟨⟨cost, size⟩, len⟩, fun i => same i.val i.isLt⟩, ran⟩

def logCode (p : Program) := Nat.log2 (16 * p.code.size) - 4

def readHeader (t : Array F) : Option ZkHeader :=
  if t.size < 16 then none else
  match (t.extract 0 8).toList.take 5 with
  | [r, m, e, x, p] => some ⟨r, m, e, x, p⟩
  | _ => none

def firstRoot (t : Array F) := (t.extract 8 16).toList

theorem header_of_events {t : Array F} {d : ZkHeader} {r : List F} {w : Word} {h : List Ev}
    (tape : OnTape t 0 h) (pre : [Ev.read d.cells, Ev.commit r w] <+: h) :
    readHeader t = some d ∧ firstRoot t = r := by
  obtain ⟨tail, rfl⟩ := pre
  simp only [List.cons_append, List.nil_append, OnTape] at tape
  rw [show d.cells.length = 5 by rfl, show padded 5 = 8 by decide] at tape
  change d.cells = (t.extract 0 8).toList.take 5 ∧ 16 ≤ t.size ∧
    r = firstRoot t ∧ OnTape t 16 tail at tape
  unfold readHeader
  rw [ite_eq_right (Nat.not_lt.mpr tape.2.1), ← tape.1]
  exact ⟨rfl, tape.2.2.1.symm⟩

def selectRow (rows : List ProfileRow) (lb : ℕ) (t : Array F) : Option (ZkHeader × ProfileRow) := do
  let d ← readHeader t
  guard (d.bounded lb)
  let r ← findRow rows d.invRate.val (d.nVars lb)
  return (d, r)

theorem selectRow_spec {rows : List ProfileRow} {lb : ℕ} {t : Array F} {d : ZkHeader} {r : ProfileRow}
    (h : selectRow rows lb t = some (d, r)) :
    r ∈ rows ∧ d.bounded lb = true ∧ r.cfg.numVariables = d.nVars lb := by
  cases hh : readHeader t with
  | none => simp [selectRow, hh] at h
  | some c =>
    cases hb : c.bounded lb with
    | false => simp [selectRow, hh, hb] at h
    | true =>
      cases hs : findRow rows c.invRate.val (c.nVars lb) with
      | none => simp [selectRow, hh, hb, hs] at h
      | some a =>
        simp [selectRow, hh, hb, hs] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨List.mem_of_find?_eq_some hs, hb, (findRow_key hs).2⟩

open ZkLeanVM.Vm ZkLeanVM.Air

/-- Keep only the base-field memory and the initial frame pointer. Materializing each
block of the trace by repeated indexing into the polynomial would take quadratic time. -/
def unpack (d : ZkHeader) (lb : ℕ) (pol : List EF) : Execution :=
  let n := 2 ^ d.memory.val
  let he := d.execution.val
  let off := tableOffset d.memory.val lb (wh3 he d.extension.val d.poseidon.val) "execution"
  let fp := (pol.getD ((off >>> he + 1) * 2 ^ he) 0).c0
  let cells := ((pol.take n).map EF.c0).toArray
  ⟨⟨n, fun i => cells[i]?.getD 0⟩, fp, 2 ^ he - 1⟩

theorem unpack_eq (d : ZkHeader) (lb : ℕ) (pol : List EF) :
    unpack d lb pol = d.recover lb pol := by
  let he := d.execution.val
  let wh := wh3 he d.extension.val d.poseidon.val
  let w := stackedWitness pol 0 [] d.memory.val lb wh
  have getFp := flat_c0 (w.table "execution") executionTable 0 (i := 1) (by decide)
  change _ = ((blockAt pol he
    ((tableOffset d.memory.val lb wh "execution") >>> he + 1)).getD 0 0).c0 at getFp
  rw [blockAt_getD, ite_eq_left (Nat.two_pow_pos _), Nat.add_zero] at getFp
  simp only [unpack, ZkHeader.recover, execOf, Trace.execution, Trace.memory, traceOf]
  congr 1
  · congr 1
    funext i
    change _ = ((blockAt pol d.memory.val 0).getD i 0).c0
    rw [blockAt_getD, Nat.zero_mul, Nat.zero_add]
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_take,
      List.getD_eq_getElem?_getD]
    split <;> cases pol[i]? <;> rfl
  · exact getFp.symm

theorem unpack_zero (d : ZkHeader) (lb n : ℕ) :
    unpack d lb (List.replicate n 0) = unpack d lb [] := by
  simp only [unpack]
  congr 1
  · congr 1
    funext i
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_take,
      List.getElem?_replicate, List.getElem?_nil]
    split_ifs <;> rfl
  · simp

variable (backend : Decoder.Backend)

/-- The default zero message can be replayed without constructing an empty
tree. A zero execution may be valid for the submitted program. -/
def executionCandidates (rows : List ProfileRow) (p : Program) (log : Log) (b : Proof) : List Execution :=
  let lb := logCode p
  match selectRow rows lb b.transcript with
  | none => []
  | some (d, r) =>
    let root := firstRoot b.transcript
    let idx := index log
    let h := (r.cfg.oracle 0).logHeight
    if h ≤ 24 ∧ idx.get (Merkle.rootSelector h) root = none then [unpack d lb []]
    else
      let w := Merkle.word idx.get root (2 ^ (r.cfg.oracle 0).fold)
      (decodeRow backend r w).map (unpack d lb)

theorem executionCandidates_eq (rows : List ProfileRow) (p : Program) (log : Log) (b : Proof) :
    executionCandidates backend rows p log b =
      match selectRow rows (logCode p) b.transcript with
      | none => []
      | some (d, r) =>
        let w := Merkle.word (index log).get (firstRoot b.transcript) (2 ^ (r.cfg.oracle 0).fold)
        (decodeRow backend r w).map (unpack d (logCode p)) := by
  simp only [executionCandidates]
  split
  · rfl
  split
  · next h => rw [decodeRow_missing backend h.1 h.2, List.map_singleton, unpack_zero]
  · rfl

def maxSteps : ℕ := 2 ^ 26 - 1

def extract (rows : List ProfileRow) : StraightLineExtractor := fun p x log b =>
  if programOK p && x.length == publicInputLen then
    (executionCandidates backend rows p log b).find? (verify maxSteps p x)
  else none

variable {rows : List ProfileRow} {ε : ℚ} {cw : ℕ} {p : Program} {x : List F} {log : Log} {b : Proof}

theorem extract_wellFormed {e : Execution} (hit : extract backend rows p x log b = some e) :
    p.WellFormed := by
  by_contra h
  simp [extract, program_iff, h] at hit

theorem extract_valid {e : Execution} (ok : extract backend rows p x log b = some e) :
    e.Valid Poseidon.permute p x := by
  unfold extract at ok
  split at ok
  · exact ((verify_iff _ _ _ _).mp (List.find?_some ok)).2
  · contradiction

theorem extract_of_candidate {e : Execution} (wf : p.WellFormed)
    (mem : e ∈ executionCandidates backend rows p log b)
    (steps : e.steps ≤ maxSteps) (valid : e.Valid Poseidon.permute p x) :
    ∃ out, extract backend rows p x log b = some out ∧ out.Valid Poseidon.permute p x := by
  cases eq : extract backend rows p x log b with
  | some out => exact ⟨out, rfl, extract_valid backend eq⟩
  | none =>
    have good := (verify_iff _ _ _ _).mpr ⟨steps, valid⟩
    rw [extract, ite_eq_left (by simp [program_iff, wf, valid.2.1])] at eq
    have bad := List.find?_eq_none.mp eq _ mem
    simp [good] at bad

theorem candidate_of_events (hc : checkRows rows ε cw = true) (hg : rows.all decoderChecks = true)
    {h : List Ev} {e : Execution} (ok : NoFail (recorded log))
    (tape : OnTape b.transcript 0 h)
    (words : ∀ r w, Ev.commit r w ∈ h → w = wordIn (recorded log) r)
    (cand : zkCandidate (configTable rows) (openingSound hc).near p h e) :
    e ∈ executionCandidates backend rows p log b ∧ e.steps ≤ maxSteps := by
  obtain ⟨d, r, w, cfg, pol, pre, size, hit, close, rfl⟩ := cand
  obtain ⟨head, root⟩ := header_of_events tape pre
  obtain ⟨row, selected, member⟩ := decodeRow_complete backend hc hg hit close
  rw [length_bytecode] at size selected ⊢
  have found : selectRow rows (logCode p) b.transcript = some (d, row) := by
    change d.bounded (logCode p) = true at size
    change findRow rows d.invRate.val (d.nVars (logCode p)) = some row at selected
    simp [selectRow, head, size, selected]
  constructor
  · have word := words r w (pre.subset (by simp))
    simp only [executionCandidates_eq, found, root, index_eq, decodeRow, Merkle.table_eq ok, ← word]
    exact List.mem_map.mpr ⟨pol, member, unpack_eq _ _ _⟩
  · simp only [ZkHeader.bounded, decide_eq_true_eq] at size
    change 2 ^ d.execution.val - 1 ≤ 2 ^ 26 - 1
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) size.2.2.1.2) _

end ZkLeanVM.Extract
