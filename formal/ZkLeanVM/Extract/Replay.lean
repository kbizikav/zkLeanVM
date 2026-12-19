module

public import ZkLeanVM.Vm.ExtStep

@[expose] public section

/-!
# Replaying a candidate execution

One VM instruction can request up to 2^24 - 1 extension terms. Use the statement’s
single-term evaluator and charge vector lengths as well as instruction fetches.
-/

namespace ZkLeanVM.Extract.Replay

open ZkStatement ZkLeanVM.Vm

section Extension

variable (m : Memory) (op : ExtensionOp) (base : Bool) (a b : F)

/-- Descending order preserves the VM's right association with constant stack usage. -/
def fold : ℕ → EF → Option EF
  | 0, v => some v
  | i + 1, v =>
    match extensionOpValue m op base a b i 1 with
    | none => none
    | some x => fold i (combine op x v)

private theorem unroll (i k : ℕ) :
    extensionOpValue m op base a b i (k + 2) =
      (extensionOpValue m op base a b i 1).bind fun x =>
        (extensionOpValue m op base a b (i + 1) (k + 1)).map (combine op x) := by
  rw [extensionOpValue.eq_2 m op base a b i (k+1), extensionOpValue.eq_2 m op base a b i 0]
  cases base <;> cases op <;>
    simp [Option.bind_assoc, Option.map_eq_bind] <;> rfl

private theorem fold_eq (i k : ℕ) :
    (extensionOpValue m op base a b i (k + 1)).bind (fold m op base a b i) =
      extensionOpValue m op base a b 0 (i + k + 1) := by
  induction i generalizing k with
  | zero => simp [fold]
  | succ i ih =>
    rw [show i + 1 + k + 1 = i + (k + 1) + 1 by omega, ← ih (k + 1), unroll]
    cases hx : extensionOpValue m op base a b i 1 <;>
      cases extensionOpValue m op base a b (i+1) (k+1) <;> simp [fold, hx]

def value : ℕ → Option EF
  | 0 => none
  | i + 1 => (extensionOpValue m op base a b i 1).bind (fold m op base a b i)

theorem value_eq (n : ℕ) : value m op base a b n = extensionOpValue m op base a b 0 n := by
  cases n with
  | zero => rfl
  | succ i => exact fold_eq m op base a b i 0

end Extension

def step (m : Memory) (r : Registers) : Instruction → Option Registers
  | .extensionOp args res size op base => do
    let (a, b) ← args.value m r.fp
    let c ← res.value m r.fp
    let v ← value m op base a b size
    let out ← m.readEF c
    if out = v then pure {r with pc := r.pc + 1} else none
  | instr => ZkStatement.step Poseidon.permute m r instr

private theorem step_eq (m : Memory) (r : Registers) (x : Instruction) :
    step m r x = ZkStatement.step Poseidon.permute m r x := by
  cases x <;> first | rfl | simp only [step, value_eq, ZkStatement.step]

/-- Charge the entire vector even when a failed read shortens an instruction. -/
def charge : Instruction → ℕ
  | .extensionOp _ _ n _ _ => n + 1
  | _ => 1

private theorem charge_le {x : Instruction} (wf : x.WellFormed) : charge x ≤ 2^24 := by
  cases x <;> simp only [charge, Instruction.WellFormed] at wf ⊢ <;> omega

variable (p : Program) (m : Memory)

def run : ℕ → Registers → ℕ → ℕ × Option Registers
  | 0, r, work => (work, some r)
  | n + 1, r, work =>
    if h : r.pc.val < p.code.size then
      let x := p.code[r.pc.val]
      let spent := work + charge x
      match step m r x with
      | none => (spent, none)
      | some next => run n next spent
    else (work + 1, none)

theorem run_eq (n : ℕ) (r : Registers) (work : ℕ) :
    (run p m n r work).2 = ZkStatement.run Poseidon.permute p m n r := by
  induction n generalizing r work with
  | zero => rfl
  | succ n ih =>
    rw [run, ZkStatement.run]
    split
    · simp only [step_eq]
      split <;> simp [*]
    · rfl

theorem work_le_of {k : ℕ} (positive : 0 < k)
    (limit : ∀ i (h : i < p.code.size), charge p.code[i] ≤ k)
    (n : ℕ) (r : Registers) (work : ℕ) :
    (run p m n r work).1 ≤ work + k * n := by
  induction n generalizing r work with
  | zero => simp [run]
  | succ n ih =>
    rw [run, Nat.mul_succ]
    split
    · next h =>
      have bound := limit _ h
      dsimp only
      split
      · dsimp only; omega
      · exact le_trans (ih _ _) (by omega)
    · dsimp only; omega

theorem work_le (wf : p.WellFormed) (n : ℕ) (r : Registers) (work : ℕ) :
    (run p m n r work).1 ≤ work + 2^24 * n :=
  work_le_of p m (Nat.two_pow_pos _) (fun i h => charge_le (wf i h)) n r work

end ZkLeanVM.Extract.Replay
