module

public import LeanVM.Field
public import LeanVM.Guest.Attr
public import LeanVMStatement.Vm

@[expose] public section

/-!
# What a run to the end asks of the memory

A valid execution runs a bytecode from its first instruction to its last on a memory that is
never written (`LeanVMStatement.Execution.Valid`). Here: what such a run, from any instruction on,
asks of the memory, instruction by instruction (`Sem`, `sem_of_after`). The memory being read
only, what an instruction asks is a fact about the memory that holds whatever runs before or
after it, and frames that overlap only ask more.

`Sem` follows the code where the next instruction is known: a jump to a constant that keeps the
frame is followed, on a condition both ways. Where it is not (a call, a return), `Sem` stops at
`After`: the run goes on from there, with fewer steps left, which is what a function's
contract is applied to and what an induction on the steps left reads.
-/

namespace LeanVM.Guest

open LeanVMStatement

variable (permute : List F → List F) (program : Program) (m : Memory)

/-! ## Cells and operands -/

/-- The cell at an address. -/
def cell (a : F) : F := m.cell a.val

/-- The address is in the memory. -/
def In (a : F) : Prop := a.val < m.size

theorem read_eq_some {a v : F} : m.read a = some v ↔ In m a ∧ cell m a = v := by
  unfold Memory.read In cell
  split <;> simp_all

/-- An operand names a cell of the memory, or none. -/
def aOk (fp : F) : MemOrConstant → Prop
  | .constant _ => True
  | .memoryAfterFp offset => In m (fp + offset)

/-- An operand's value. -/
def aVal (fp : F) : MemOrConstant → F
  | .constant c => c
  | .memoryAfterFp offset => cell m (fp + offset)

theorem aValue_eq_some {fp v : F} (a : MemOrConstant) :
    a.value m fp = some v ↔ aOk m fp a ∧ aVal m fp a = v := by
  cases a <;> simp [MemOrConstant.value, aOk, aVal, read_eq_some]

def cOk (fp : F) : MemOrFpOrConstant → Prop
  | .memoryAfterFp offset => In m (fp + offset)
  | _ => True

def cVal (fp : F) : MemOrFpOrConstant → F
  | .memoryAfterFp offset => cell m (fp + offset)
  | .fpRelative offset => fp + offset
  | .constant c => c

theorem cValue_eq_some {fp v : F} (c : MemOrFpOrConstant) :
    c.value m fp = some v ↔ cOk m fp c ∧ cVal m fp c = v := by
  cases c <;> simp [MemOrFpOrConstant.value, cOk, cVal, read_eq_some]

/-! ## An instruction -/

/-- What an instruction asks of the memory, with the frame at `fp`. A precompile's is left as
the statement has it. -/
def Holds (fp : F) : Instruction → Prop
  | .computation op a c res =>
    aOk m fp a ∧ cOk m fp c ∧ aOk m fp res ∧ aVal m fp res = op.apply (aVal m fp a) (cVal m fp c)
  | .deref shift0 shift1 res =>
    In m (fp + shift0) ∧ In m (cell m (fp + shift0) + shift1) ∧ cOk m fp res
      ∧ cell m (cell m (fp + shift0) + shift1) = cVal m fp res
  | .jump condition dest updatedFp =>
    aOk m fp condition ∧ aOk m fp dest ∧ cOk m fp updatedFp
      ∧ (aVal m fp condition = 0 ∨ aVal m fp condition = 1)
  | i => (step permute m ⟨0, fp⟩ i).isSome = true

/-- Where an instruction goes next. -/
def next (r : Registers) : Instruction → Registers
  | .jump condition dest updatedFp =>
    if aVal m r.fp condition = 0 then { r with pc := r.pc + 1 }
    else ⟨aVal m r.fp dest, cVal m r.fp updatedFp⟩
  | _ => { r with pc := r.pc + 1 }

theorem bind_map {α β γ : Type} (x : Option α) (f : α → Option β) (g : α → Option γ)
    (h : γ → β) (e : ∀ a, f a = (g a).map h) : x.bind f = (x.bind g).map h := by
  cases x <;> simp [e]

/-- A precompile goes to the next instruction, and what it asks does not depend on where it
is. -/
theorem step_poseidon (r : Registers) (args : PrecompileArgs) (res : MemOrFpOrConstant)
    (halfOutput : Bool) (left : Option F) (permuteOnly : Bool) :
    step permute m r (.poseidon16 args res halfOutput left permuteOnly)
      = (step permute m ⟨0, r.fp⟩ (.poseidon16 args res halfOutput left permuteOnly)).map
        fun _ => { r with pc := r.pc + 1 } := by
  simp only [step, Option.bind_eq_bind, Option.pure_def]
  refine bind_map _ _ _ _ fun ab => ?_
  obtain ⟨a, b⟩ := ab
  dsimp only
  refine bind_map _ _ _ _ fun c => ?_
  cases left <;> dsimp only <;>
    (refine bind_map _ _ _ _ fun _ => bind_map _ _ _ _ fun _ => bind_map _ _ _ _ fun _ =>
      bind_map _ _ _ _ fun _ => ?_) <;> split_ifs <;> rfl

theorem step_extensionOp (r : Registers) (args : PrecompileArgs) (res : MemOrFpOrConstant)
    (size : ℕ) (op : ExtensionOp) (baseA : Bool) :
    step permute m r (.extensionOp args res size op baseA)
      = (step permute m ⟨0, r.fp⟩ (.extensionOp args res size op baseA)).map
        fun _ => { r with pc := r.pc + 1 } := by
  simp only [step, Option.bind_eq_bind, Option.pure_def]
  refine bind_map _ _ _ _ fun ab => ?_
  obtain ⟨a, b⟩ := ab
  dsimp only
  refine bind_map _ _ _ _ fun c => bind_map _ _ _ _ fun _ => bind_map _ _ _ _ fun _ => ?_
  split <;> rfl

theorem step_eq_some {r r' : Registers} (i : Instruction) :
    step permute m r i = some r' ↔ Holds permute m r.fp i ∧ r' = next m r i := by
  cases i with
  | computation op a c res =>
    simp only [step, Holds, next, Option.bind_eq_bind, Option.pure_def]
    constructor
    · intro h
      obtain ⟨va, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vc, hc, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vb, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ha', rfl⟩ := (aValue_eq_some m a).mp ha
      obtain ⟨hc', rfl⟩ := (cValue_eq_some m c).mp hc
      obtain ⟨hb', rfl⟩ := (aValue_eq_some m res).mp hb
      split at h
      · next e => exact ⟨⟨ha', hc', hb', e⟩, (Option.some.inj h).symm⟩
      · exact absurd h (by simp)
    · rintro ⟨⟨ha, hc, hb, e⟩, rfl⟩
      rw [(aValue_eq_some m a).mpr ⟨ha, rfl⟩, (cValue_eq_some m c).mpr ⟨hc, rfl⟩,
        (aValue_eq_some m res).mpr ⟨hb, rfl⟩]
      simp [e]
  | deref shift0 shift1 res =>
    simp only [step, Holds, next, Option.bind_eq_bind, Option.pure_def]
    constructor
    · intro h
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hp', rfl⟩ := (read_eq_some m).mp hp
      obtain ⟨hv', rfl⟩ := (read_eq_some m).mp hv
      obtain ⟨hx', rfl⟩ := (cValue_eq_some m res).mp hx
      split at h
      · next e => exact ⟨⟨hp', hv', hx', e⟩, (Option.some.inj h).symm⟩
      · exact absurd h (by simp)
    · rintro ⟨⟨hp, hv, hx, e⟩, rfl⟩
      rw [(read_eq_some m).mpr ⟨hp, rfl⟩]
      simp only [Option.bind_some]
      rw [(read_eq_some m).mpr ⟨hv, rfl⟩, (cValue_eq_some m res).mpr ⟨hx, rfl⟩]
      simp [e]
  | jump condition dest updatedFp =>
    simp only [step, Holds, next, Option.bind_eq_bind, Option.pure_def]
    constructor
    · intro h
      obtain ⟨vc, hc, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vd, hd, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vu, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hc', rfl⟩ := (aValue_eq_some m condition).mp hc
      obtain ⟨hd', rfl⟩ := (aValue_eq_some m dest).mp hd
      obtain ⟨hu', rfl⟩ := (cValue_eq_some m updatedFp).mp hu
      by_cases h0 : aVal m r.fp condition = 0
      · simp only [h0, ↓reduceIte] at h ⊢
        exact ⟨⟨hc', hd', hu', Or.inl trivial⟩, (Option.some.inj h).symm⟩
      · simp only [h0, ↓reduceIte] at h ⊢
        split at h
        · next h1 => exact ⟨⟨hc', hd', hu', Or.inr h1⟩, (Option.some.inj h).symm⟩
        · exact absurd h (by simp)
    · rintro ⟨⟨hc, hd, hu, e⟩, rfl⟩
      rw [(aValue_eq_some m condition).mpr ⟨hc, rfl⟩, (aValue_eq_some m dest).mpr ⟨hd, rfl⟩,
        (cValue_eq_some m updatedFp).mpr ⟨hu, rfl⟩]
      by_cases h0 : aVal m r.fp condition = 0
      · simp [h0]
      · simp [e.resolve_left h0]
  | poseidon16 args res halfOutput hardcodedOffsetLeft permuteOnly =>
    rw [step_poseidon]
    simp only [Holds, next, Option.map_eq_some_iff, Option.isSome_iff_exists]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e.symm⟩, fun ⟨⟨x, hx⟩, e⟩ => ⟨x, hx, e.symm⟩⟩
  | extensionOp args res size op baseA =>
    rw [step_extensionOp]
    simp only [Holds, next, Option.map_eq_some_iff, Option.isSome_iff_exists]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e.symm⟩, fun ⟨⟨x, hx⟩, e⟩ => ⟨x, hx, e.symm⟩⟩

/-! ## A run -/

/-- From `r`, the run reaches the program's end in `n` steps. -/
def Ends (n : ℕ) (r : Registers) : Prop :=
  ∃ final, run permute program m n r = some final ∧ final.pc = natToF program.endingPc

/-- `d` steps into a run that reaches the end in `n`, the run is at `r`. -/
def After (n d : ℕ) (r : Registers) : Prop :=
  ∃ n', n' + d = n ∧ Ends permute program m n' r

/-- **What a run to the end asks of the memory**, from the instruction at `pc` with the frame at
`fp`, `d` steps into a run of `n`, for the `k` instructions after which it is known where the
run is. -/
def Sem (n : ℕ) : ℕ → ℕ → F → ℕ → Prop
  | 0, pc, fp, d => After permute program m n d ⟨natToF pc, fp⟩
  | k + 1, pc, fp, d =>
    if pc = program.endingPc then True
    else match program.code[pc]? with
      | none => After permute program m n d ⟨natToF pc, fp⟩
      | some (.jump condition dest updatedFp) =>
        Holds permute m fp (.jump condition dest updatedFp)
          ∧ ((aVal m fp condition = 0 ∧ Sem n k (pc + 1) fp (d + 1))
            ∨ (aVal m fp condition = 1 ∧
              match dest, updatedFp with
              | .constant target, .fpRelative offset =>
                if offset = 0 then Sem n k target.val fp (d + 1)
                else After permute program m n (d + 1) ⟨target, fp + offset⟩
              | _, _ => After permute program m n (d + 1)
                  ⟨aVal m fp dest, cVal m fp updatedFp⟩))
      | some i => Holds permute m fp i ∧ Sem n k (pc + 1) fp (d + 1)

theorem natToF_succ (n : ℕ) : natToF n + 1 = natToF (n + 1) := by
  rw [natToF_eq, natToF_eq]
  push_cast
  rfl

theorem natToF_val_self (a : F) : natToF a.val = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem ends_succ {n : ℕ} {r : Registers} (h : Ends permute program m (n + 1) r) :
    ∃ hlt : r.pc.val < program.code.size, ∃ r',
      step permute m r program.code[r.pc.val] = some r' ∧ Ends permute program m n r' := by
  obtain ⟨final, hrun, hfinal⟩ := h
  unfold run at hrun
  split at hrun
  · next hlt =>
    obtain ⟨r', hs, hr⟩ := Option.bind_eq_some_iff.mp hrun
    exact ⟨hlt, r', hs, final, hr, hfinal⟩
  · exact absurd hrun (by simp)

/-- **A run to the end asks what `Sem` says**, for a program of fewer instructions than the
field has elements. -/
theorem sem_of_after (hsize : program.code.size ≤ P) (n : ℕ) : ∀ (k pc : ℕ) (fp : F) (d : ℕ),
    After permute program m n d ⟨natToF pc, fp⟩ → Sem permute program m n k pc fp d
  | 0, _, _, _, h => h
  | k + 1, pc, fp, d, h => by
    unfold Sem
    split
    · trivial
    next hend =>
    cases hi : program.code[pc]? with
    | none => exact h
    | some i =>
      obtain ⟨hpc, hi'⟩ := Array.getElem?_eq_some_iff.mp hi
      have hval : (natToF pc).val = pc := Nat.mod_eq_of_lt (lt_of_lt_of_le hpc hsize)
      obtain ⟨n', hn, hE⟩ := h
      cases n' with
      | zero =>
        exfalso
        obtain ⟨final, hrun, hfinal⟩ := hE
        simp only [run, Option.some.injEq] at hrun
        rw [← hrun] at hfinal
        have := congrArg Fin.val hfinal
        rw [hval, show (natToF program.endingPc).val = program.endingPc from
          Nat.mod_eq_of_lt (by unfold Program.endingPc; omega)] at this
        exact hend this
      | succ n'' =>
        obtain ⟨hlt, r', hs, hE'⟩ := ends_succ permute program m hE
        have hinst : program.code[(natToF pc).val] = i := by
          simp only [hval]
          exact hi'
        rw [hinst, step_eq_some] at hs
        obtain ⟨hH, rfl⟩ := hs
        have hA : ∀ r, Ends permute program m n'' r → After permute program m n (d + 1) r :=
          fun r hr => ⟨n'', by omega, hr⟩
        have hnext : Ends permute program m n'' ⟨natToF pc + 1, fp⟩ →
            Sem permute program m n k (pc + 1) fp (d + 1) := fun hr =>
          sem_of_after hsize n k (pc + 1) fp (d + 1) (by
            rw [← natToF_succ]
            exact hA _ hr)
        cases i with
        | jump condition dest updatedFp =>
          refine ⟨hH, ?_⟩
          simp only [next] at hE'
          rcases hH.2.2.2 with h0 | h1
          · simp only [h0, ↓reduceIte] at hE'
            exact Or.inl ⟨h0, hnext hE'⟩
          · simp only [h1, one_ne_zero, ↓reduceIte] at hE'
            refine Or.inr ⟨h1, ?_⟩
            split
            · next target offset =>
              split
              · next h0 =>
                refine sem_of_after hsize n k target.val fp (d + 1) ?_
                rw [natToF_val_self]
                simpa [aVal, cVal, h0] using hA _ hE'
              · exact hA _ hE'
            · exact hA _ hE'
        | computation op a c res => exact ⟨hH, hnext hE'⟩
        | deref shift0 shift1 res => exact ⟨hH, hnext hE'⟩
        | poseidon16 args res halfOutput left permuteOnly => exact ⟨hH, hnext hE'⟩
        | extensionOp args res size op baseA => exact ⟨hH, hnext hE'⟩

/-- The same from a program counter that is a field element, as a call and a return give it. -/
theorem sem_of_after' (hsize : program.code.size ≤ P) {n d : ℕ} {pc fp : F}
    (h : After permute program m n d ⟨pc, fp⟩) (k : ℕ) :
    Sem permute program m n k pc.val fp d :=
  sem_of_after permute program m hsize n k pc.val fp d (by rwa [natToF_val_self])

/-- A valid execution's run, at its first instruction. -/
theorem after_of_valid {publicInput : List F} {e : Execution}
    (h : e.Valid permute program publicInput) :
    After permute program e.memory e.steps 0 ⟨natToF 0, e.fp⟩ := by
  obtain ⟨_, _, _, final, hrun, hfinal⟩ := h
  exact ⟨e.steps, rfl, final, hrun, hfinal⟩

/-- What is no earlier than a later step is no earlier than this one. -/
theorem later {d e : ℕ} {p : ℕ → Prop} (h : ∃ d', e ≤ d' ∧ p d') (hle : d ≤ e) :
    ∃ d', d ≤ d' ∧ p d' :=
  h.imp fun _ h => ⟨hle.trans h.1, h.2⟩

/-- **A loop**: a function that either returns, `exit` holding of its frame, or is later at its
first instruction again with the frame `next`, to return where it would, `body` holding. It
returns, after some turns: `body` holds of each turn's frame, and `exit` of the last. The run is
finite, which is why. -/
theorem loop_of {n : ℕ} {pc : F} (next : F → F) (exit body : F → Prop)
    (step : ∀ {d : ℕ} {fp : F}, After permute program m n d ⟨pc, fp⟩ →
      (∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩ ∧ exit fp)
      ∨ (∃ d', d < d' ∧ After permute program m n d' ⟨pc, next fp⟩ ∧ body fp
          ∧ cell m (next fp) = cell m fp ∧ cell m (next fp + 1) = cell m (fp + 1)))
    {d : ℕ} {fp : F} (h : After permute program m n d ⟨pc, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ ∃ k, (∀ j < k, body (next^[j] fp)) ∧ exit (next^[k] fp) := by
  suffices H : ∀ (r d : ℕ) (fp : F), n - d ≤ r → After permute program m n d ⟨pc, fp⟩ →
      ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
        ∧ ∃ k, (∀ j < k, body (next^[j] fp)) ∧ exit (next^[k] fp) from H _ _ _ le_rfl h
  intro r
  induction r with
  | zero =>
    intro d fp hr h
    rcases step h with ⟨d', le, h', he⟩ | ⟨d', lt, ⟨n', e, -⟩, -⟩
    · exact ⟨d', le, h', 0, fun j hj => absurd hj (Nat.not_lt_zero j), he⟩
    · omega
  | succ r ih =>
    intro d fp hr h
    rcases step h with ⟨d', le, h', he⟩ | ⟨d', lt, h', hb, e0, e1⟩
    · exact ⟨d', le, h', 0, fun j hj => absurd hj (Nat.not_lt_zero j), he⟩
    · obtain ⟨d'', le', h'', k, hbody, hexit⟩ :=
        ih d' (next fp) (by obtain ⟨n', e, -⟩ := h'; omega) h'
      rw [e0, e1] at h''
      refine ⟨d'', by omega, h'', k + 1, fun j hj => ?_, ?_⟩
      · cases j with
        | zero => exact hb
        | succ j => exact hbody j (by omega)
      · exact hexit

/-- **A loop that keeps something of its frame** (`inv`), which a turn needs to go on: as
`loop_of`, the turns being of frames that have it. -/
theorem loop_of_inv {n : ℕ} {pc : F} (next : F → F) (inv exit body : F → Prop)
    (step : ∀ {d : ℕ} {fp : F}, inv fp → After permute program m n d ⟨pc, fp⟩ →
      (∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩ ∧ exit fp)
      ∨ (∃ d', d < d' ∧ After permute program m n d' ⟨pc, next fp⟩ ∧ body fp ∧ inv (next fp)
          ∧ cell m (next fp) = cell m fp ∧ cell m (next fp + 1) = cell m (fp + 1)))
    {d : ℕ} {fp : F} (hi : inv fp) (h : After permute program m n d ⟨pc, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ ∃ k, (∀ j < k, body (next^[j] fp)) ∧ exit (next^[k] fp) := by
  suffices H : ∀ (r d : ℕ) (fp : F), n - d ≤ r → inv fp → After permute program m n d ⟨pc, fp⟩ →
      ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
        ∧ ∃ k, (∀ j < k, body (next^[j] fp)) ∧ exit (next^[k] fp) from H _ _ _ le_rfl hi h
  intro r
  induction r with
  | zero =>
    intro d fp hr hi h
    rcases step hi h with ⟨d', le, h', he⟩ | ⟨d', lt, ⟨n', e, -⟩, -⟩
    · exact ⟨d', le, h', 0, fun j hj => absurd hj (Nat.not_lt_zero j), he⟩
    · omega
  | succ r ih =>
    intro d fp hr hi h
    rcases step hi h with ⟨d', le, h', he⟩ | ⟨d', lt, h', hb, hi', e0, e1⟩
    · exact ⟨d', le, h', 0, fun j hj => absurd hj (Nat.not_lt_zero j), he⟩
    · obtain ⟨d'', le', h'', k, hbody, hexit⟩ :=
        ih d' (next fp) (by obtain ⟨n', e, -⟩ := h'; omega) hi' h'
      rw [e0, e1] at h''
      refine ⟨d'', by omega, h'', k + 1, fun j hj => ?_, ?_⟩
      · cases j with
        | zero => exact hb
        | succ j => exact hbody j (by omega)
      · exact hexit

/-- Unfolds `Sem` in a hypothesis to what the instructions ask of the memory, reading the code by
the simp set `guest_code`. A computation and a dereference each leave three facts that their
operands are in the memory (`aOk`, `cOk`, `In`) and an equation; a jump leaves three such facts,
and what follows it. -/
macro "sem_simp" " at " h:ident : tactic =>
  `(tactic| simp (maxSteps := 10000000) only [guest_code, Sem, Holds, aVal, cVal, Operation.apply,
    Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Nat.add_assoc, add_zero, zero_add, one_ne_zero,
    true_and, and_true, false_and, false_or, or_true, true_or] at $h:ident)

end LeanVM.Guest
