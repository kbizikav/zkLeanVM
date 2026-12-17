module

public import ZkGuest.BaseMemory

@[expose] public section

/-!
# Running the zero-child path of the sample step programs

The paths are checked against the instruction chunks. The returned
registers are transferred to the statement's ordinary VM semantics.
-/

namespace ZkGuest.Fixture.Base

open ZkStatement ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain

private def code (i : Fin 2) := if i = 0 then Step0.chunks else Step1.chunks

def salt (i : Fin 2) : F := if i = 0 then 1 else 2

private theorem fetch (i : Fin 2) (pc : ℕ) (op : Instruction)
    (h : look (code i) pc = some op) : (programs.step i).code[pc]? = some op := by
  fin_cases i
  · exact Step0.code_at _ _ h
  · exact Step1.code_at _ _ h

private def exec (i : Fin 2) (a : Record) : ℕ → Registers → Option Registers
  | 0, r => some r
  | n + 1, r => do
    let op ← look (code i) r.pc.val
    let next ← step Poseidon.permute (memory (salt i) a) r op
    exec i a n next

variable {i : Fin 2} {a : Record}

private theorem transfer {r s : Registers} {n : ℕ} (h : exec i a n r = some s) :
    run Poseidon.permute (programs.step i) (memory (salt i) a) n r = some s := by
  induction n generalizing r with
  | zero => exact h
  | succ n ih =>
    rw [exec] at h
    obtain ⟨op, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hlt, eq⟩ := getElem?_eq_some_iff.mp (fetch _ _ _ hc)
    rw [run, dite_eq_left hlt, eq, ht]
    exact ih h

private theorem append {n k : ℕ} {r s t : Registers}
    (h : exec i a n r = some s) (g : exec i a k s = some t) :
    exec i a (n + k) r = some t := by
  induction n generalizing r with
  | zero =>
    obtain rfl : r = s := Option.some.inj h
    rwa [Nat.zero_add]
  | succ n ih =>
    rw [exec] at h
    obtain ⟨op, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Nat.succ_add, exec]
    exact Option.bind_eq_some_iff.mpr ⟨op, ho, Option.bind_eq_some_iff.mpr ⟨r', hr, ih h⟩⟩

private def Block (i : Fin 2) (a : Record) (pc : F) (n : ℕ) (stop : F) : Prop :=
  exec i a n ⟨pc, 128⟩ = some ⟨stop, 128⟩

private theorem Block.then {n k : ℕ} {r s t : F}
    (h : Block i a r n s) (g : Block i a s k t) : Block i a r (n + k) t := append h g

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem preamble (i : Fin 2) (a : Record) : Block i a 0 93 45821 := by
  unfold Block
  refine append (n := 34) (k := 59) (s := ⟨34, 128⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 25) (k := 34) (s := ⟨59, 128⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 13) (k := 21) (s := ⟨40857, 500⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 2) (k := 19) (s := ⟨49003, 128⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 7) (k := 12) (s := ⟨45809, 128⟩) (by fin_cases i <;> exact rfl) ?_
  fin_cases i <;> exact rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem loops (i : Fin 2) (a : Record) : Block i a 45824 92 45852 := by
  unfold Block
  refine append (n := 10) (k := 82) (s := ⟨120, 510⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 7) (k := 75) (s := ⟨49011, 128⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 6) (k := 69) (s := ⟨126, 530⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 8) (k := 61) (s := ⟨42039, 530⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 1) (k := 60) (s := ⟨42040, 530⟩) (by fin_cases i <;> rfl') ?_
  refine append (n := 2) (k := 58) (s := ⟨42042, 530⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 1) (k := 57) (s := ⟨42043, 530⟩) (by fin_cases i <;> rfl') ?_
  refine append (n := 7) (k := 50) (s := ⟨126, 550⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 8) (k := 42) (s := ⟨42039, 550⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 1) (k := 41) (s := ⟨42040, 550⟩) (by fin_cases i <;> rfl') ?_
  refine append (n := 2) (k := 39) (s := ⟨42042, 550⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 1) (k := 38) (s := ⟨42043, 550⟩) (by fin_cases i <;> rfl') ?_
  refine append (n := 7) (k := 31) (s := ⟨126, 570⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 7) (k := 24) (s := ⟨49017, 128⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 7) (k := 17) (s := ⟨40902, 590⟩) (by fin_cases i <;> exact rfl) ?_
  refine append (n := 2) (k := 15) (s := ⟨49024, 128⟩) (by fin_cases i <;> exact rfl) ?_
  fin_cases i <;> exact rfl

private theorem one {pc : F} (op : Instruction) (hop : look (code i) pc.val = some op)
    (holds : Holds Poseidon.permute (memory (salt i) a) 128 op)
    (hn : next (memory (salt i) a) ⟨pc, 128⟩ op = ⟨pc + 1, 128⟩) :
    Block i a pc 1 (pc + 1) := by
  unfold Block
  rw [exec]
  exact Option.bind_eq_some_iff.mpr ⟨op, hop, Option.bind_eq_some_iff.mpr
    ⟨_, (step_eq_some _ _ op).mpr ⟨holds, hn.symm⟩, rfl⟩⟩

set_option maxRecDepth 5000 in
private theorem pointers (i : Fin 2) (a : Record) : Block i a 45821 3 45824 := by
  have h₁ : Block i a 45821 1 (45821 + 1) := by
    apply one (.deref 155 0 (.memoryAfterFp 156)) (by fin_cases i <;> decide +kernel) _ rfl
    refine ⟨show 283 < 65536 by decide, show 0 < 65536 by decide, show 284 < 65536 by decide, ?_⟩
    change (memory (salt i) a).cell 0 = (memory (salt i) a).cell 284
    simp only [memory]
    split_ifs <;> first | omega | rfl
  have h₂ : Block i a 45822 1 45823 := by unfold Block; fin_cases i <;> exact rfl
  have h₃ : Block i a 45823 1 (45823 + 1) := by
    apply one (.deref 157 0 (.memoryAfterFp 158)) (by fin_cases i <;> decide +kernel) _ rfl
    refine ⟨show 285 < 65536 by decide, show 2 < 65536 by decide, show 286 < 65536 by decide, ?_⟩
    change (memory (salt i) a).cell 2 = (memory (salt i) a).cell 286
    simp only [memory]
    split_ifs <;> first | omega | rfl
  exact (h₁.then h₂).then h₃

private def spongeOp (j : ℕ) : Instruction :=
  .poseidon16 (.fpRelative (natToF (189 + 8 * j)) (natToF (18 + 8 * j)))
    (.fpRelative (natToF (189 + 8 * (j + 1)))) true none true

private theorem spongeCode (i : Fin 2) :
    ∀ j : Fin 16, look (code i) (45852 + j.val) = some (spongeOp j.val) := by
  fin_cases i <;> decide +kernel

private theorem hashes (i : Fin 2) (a : Record) (n : ℕ) (hn : n ≤ 16) :
    Block i a 45852 n (natToF (45852 + n)) := by
  induction n with
  | zero => exact Eq.refl _
  | succ n ih =>
    rw [← Nat.add_assoc, ← natToF_succ]
    refine (ih (by omega)).then (one (spongeOp n) ?_ ?_ rfl)
    · rw [show (natToF (45852 + n)).val = 45852 + n from
        Nat.mod_eq_of_lt (by unfold P; omega)]
      exact spongeCode i ⟨n, hn⟩
    · rw [spongeOp, holds_poseidon]
      refine ⟨trivial, trivial, ?_⟩
      simp only [pVal, cVal, show (128 : F) = natToF 128 from rfl, ← natToF_add,
        ← Nat.add_assoc]
      exact half_call _ a hn

set_option maxRecDepth 5000 in
private theorem lastHash (i : Fin 2) (a : Record) : Block i a 45868 2 45870 := by
  have init : Block i a 45868 1 45869 := by unfold Block; fin_cases i <;> exact rfl
  refine init.then (one (.poseidon16 (.fpRelative 317 146) (.fpRelative 326) false none true)
    (by fin_cases i <;> decide +kernel) ?_ rfl)
  rw [holds_poseidon]
  exact ⟨trivial, trivial, last_call _ a⟩

private theorem five (s : F) (a : Record) {k : ℕ} (h : k + 5 ≤ 2 ^ 16) :
    In5 (memory s a) (natToF k) := by
  have e := inside (a := a) s h
  exact ⟨by simpa only [natToF_zero, add_zero] using e 0 (by decide),
    e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide)⟩

private def copyOp (x y : F) : Instruction :=
  .extensionOp (.values (.memoryAfterFp x) (.constant 32)) (.memoryAfterFp y) 1 .dotProduct false

/-- Two overlapping five-cell comparisons cover all eight public cells. -/
private theorem copy (s : F) (a : Record) {x y : F} {k : ℕ} (hk : k = 0 ∨ k = 3)
    (hx : In (memory s a) (128 + x)) (hy : In (memory s a) (128 + y))
    (ix : cell (memory s a) (128 + x) = natToF (462 + k))
    (iy : cell (memory s a) (128 + y) = natToF k) :
    Holds Poseidon.permute (memory s a) 128 (copyOp x y) := by
  rw [copyOp, holds_ext]
  refine ⟨⟨hx, trivial⟩, hy, ?_⟩
  simp only [pVal, aVal, cVal, ix, iy, extOk, extAOk, Bool.false_eq_true, ↓reduceIte,
    mul_zero, natToF_zero, add_zero, extVal_one, extA_ef, ExtensionOp.term,
    show ef (memory s a) 32 = 1 from rfl, mul_one]
  refine ⟨⟨five _ _ (by omega), five _ _ (k := 32) (by decide), .inl trivial⟩,
    five _ _ (by omega), ?_⟩
  apply Terminal.toList_inj
  rw [← cells_five, ← cells_five]
  unfold cells
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [cell, cell, ← natToF_add, ← natToF_add, Nat.add_assoc 462,
    show (natToF (k + i)).val = k + i from Nat.mod_eq_of_lt (by unfold P; omega),
    show (natToF (462 + (k + i))).val = 462 + (k + i) from Nat.mod_eq_of_lt (by unfold P; omega)]
  exact public_cell s a _ (by omega)

set_option maxRecDepth 5000 in
private theorem compareOutput (i : Fin 2) (a : Record) : Block i a 45870 6 45876 := by
  have h₁ : Block i a 45870 2 45872 := by unfold Block; fin_cases i <;> exact rfl
  have h₂ : Block i a 45872 1 (45872 + 1) := by
    refine one (copyOp 342 343) (by fin_cases i <;> decide +kernel) ?_ rfl
    exact copy _ _ (k := 0) (.inl rfl) (show 470 < 65536 by decide)
      (show 471 < 65536 by decide) rfl rfl
  have h₃ : Block i a 45873 2 45875 := by unfold Block; fin_cases i <;> exact rfl
  have h₄ : Block i a 45875 1 (45875 + 1) := by
    refine one (copyOp 344 345) (by fin_cases i <;> decide +kernel) ?_ rfl
    exact copy _ _ (k := 3) (.inr rfl) (show 472 < 65536 by decide)
      (show 473 < 65536 by decide) rfl rfl
  exact ((h₁.then h₂).then h₃).then h₄

set_option maxRecDepth 5000 in
private theorem run_to_end (i : Fin 2) (a : Record) :
    run Poseidon.permute (programs.step i) (memory (salt i) a) 214 ⟨0, 128⟩ =
      some ⟨131071, 0⟩ := by
  have init := ((preamble i a).then (pointers i a)).then (loops i a)
  have hash := (hashes i a 16 le_rfl).then (lastHash i a)
  have body := (init.then hash).then (compareOutput i a)
  apply transfer
  refine append (k := 2) body ?_
  fin_cases i <;> exact rfl

/-- Neither compiled sample step restricts a correctly sized record on
the zero-child branch. No claim about an application rule follows. -/
theorem leaf (i : Fin 2) {a : Record} (h : Sized a) :
    ∃ e : Execution, e.Valid Poseidon.permute (programs.step i) (programs.hashStep a) ∧
      Step.record e = a ∧ Step.children e = [] := by
  let m := memory (salt i) a
  refine ⟨⟨m, 128, 214⟩, ?_, record _ h, rfl⟩
  refine ⟨⟨16, rfl, le_rfl, by decide⟩, ?_, ?_, ⟨⟨131071, 0⟩, run_to_end i a, ?_⟩⟩
  · rw [← output (salt i) a h, length_cells]; rfl
  · rw [← output (salt i) a h]
    intro j hj
    have lt : j < 8 := hj.trans_eq (length_cells _ _ _)
    simp only [cells, List.getElem_map, List.getElem_range]
    change m.cell j = cell m (natToF 462 + natToF j)
    rw [cell, ← natToF_add, show (natToF (462 + j)).val = 462 + j from
      Nat.mod_eq_of_lt (by unfold P; omega)]
    exact public_cell _ _ _ lt
  · fin_cases i
    · change (131071 : F) = natToF Step0.program.endingPc
      rw [Step0.endingPc_eq]; rfl
    · change (131071 : F) = natToF Step1.program.endingPc
      rw [Step1.endingPc_eq]; rfl

end ZkGuest.Fixture.Base
