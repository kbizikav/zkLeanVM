module

public import ZkLeanVM.Vm.Bus

@[expose] public section

/-!
# A trace over the base field

The three tables and the memory with base-field values (`Trace`), and what the proof system's
argument gives of them (`Trace.Ok`): the constraints vanish on every row, and the bus counts
(`BusCount`). The rest of `ZkLeanVM/Vm` is about a trace only.

First of it, the lengths of the extension-operation table are natural numbers (`Trace.Ok.ext_len`):
on every row, `len` is at least 1 and at most the number of rows that remain.
-/

namespace ZkLeanVM.Vm

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air Finset

/-! ## The base field in the extension -/

attribute [coe] EF.ofBase

@[simp, norm_cast] theorem ofBase_add (a b : F) : EF.ofBase (a + b) = EF.ofBase a + EF.ofBase b :=
  map_add ofBaseHom a b

@[simp, norm_cast] theorem ofBase_mul (a b : F) : EF.ofBase (a * b) = EF.ofBase a * EF.ofBase b :=
  map_mul ofBaseHom a b

@[simp, norm_cast] theorem ofBase_sub (a b : F) : EF.ofBase (a - b) = EF.ofBase a - EF.ofBase b :=
  map_sub ofBaseHom a b

@[simp, norm_cast] theorem ofBase_zero' : EF.ofBase 0 = 0 := rfl

@[simp, norm_cast] theorem ofBase_one' : EF.ofBase 1 = 1 := rfl

theorem of_cast {a b : F} (h : EF.ofBase a = EF.ofBase b) : a = b := ofBaseHom.injective h

/-- A natural number in the base field, in the extension. -/
theorem ofBase_natToF (n : ℕ) : EF.ofBase (natToF n) = (n : EF) := by
  rw [natToF_eq]
  exact map_natCast ofBaseHom n

theorem const_eq (n : ℕ) : const n = (n : EF) := ofBase_natToF n

theorem natCast_inj {a b : ℕ} (h : (a : EF) = b) (ha : a < P) (hb : b < P) : a = b :=
  Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast EF P).mp h) ha hb

/-- A row of base-field values, as the constraints read it: its first `n` cells. -/
def castRow (n : ℕ) (g : List F) : List EF := (List.range n).map fun i => EF.ofBase (g.getD i 0)

theorem getD_castRow {n i : ℕ} (g : List F) (h : i < n) :
    (castRow n g).getD i 0 = EF.ofBase (g.getD i 0) := by
  simp [castRow, List.getD, h]

/-! ## The bus's counts -/

open Classical in
/-- What `vm_count` gives, of any three tables' rows. -/
def BusCount (logMemory lb he hx hp : ℕ) (bytecode : List F) (mem : ℕ → EF)
    (e x p : ℕ → List EF) : Prop :=
  ∀ X : List EF → Prop,
    (∀ row < 2 ^ logMemory, ¬ X (memT (EF.ofBase (natToF row)) (mem row))) →
    (∀ row < 2 ^ lb, ¬ X (bytecodeTuple bytecode row)) →
    (∀ r < 2 ^ he, X (Exec.pushT (e r)) → Exec.flagPre (e r) = 0 ∨ Exec.flagPre (e r) = 1) →
    (∀ r < 2 ^ hx, X (Ext.pushT (x r)) → Ext.mult (x r) = 0) →
    (∀ r < 2 ^ hp, X (Pos.pushT (p r)) →
      (p r).getD 0 0 = 0 ∨ ((p r).getD 0 0 = 1 ∧ ∃ t ∈ Pos.looks (p r), X t)) →
    (∀ r < 2 ^ he, ¬ (X (Exec.pushT (e r)) ∧ Exec.flagPre (e r) = 1)
        ∧ ∀ t ∈ Exec.looks (e r), ¬ X t)
      ∧ (∀ r < 2 ^ hx, ∀ t ∈ Ext.looks (x r), ¬ X t)
      ∧ (∀ r < 2 ^ hp, ((Pos.looks (p r)).countP fun t => decide (X t))
        = if X (Pos.pushT (p r)) ∧ (p r).getD 0 0 = 1 then 1 else 0)

theorem BusOk.count {W : Witness} {beta : List EF} {bytecode : List F}
    {logMemory lb he hx hp : ℕ} (h : BusOk W beta bytecode logMemory lb he hx hp) :
    BusCount logMemory lb he hx hp bytecode (fun row => W.memory.getD row 0)
      (fun r => flatRow (W.table "execution") executionTable r)
      (fun r => flatRow (W.table "extension") extensionTable r)
      (fun r => flatRow (W.table "poseidon") poseidonTable r) :=
  fun X => vm_count h X

/-! ## The trace -/

/-- The memory and the three tables' rows, over the base field. -/
structure Trace where
  logMemory : ℕ
  lb : ℕ
  he : ℕ
  hx : ℕ
  hp : ℕ
  mem : ℕ → F
  exec : ℕ → List F
  ext : ℕ → List F
  pos : ℕ → List F

/-- The row after `r` in a table of `2^h` rows; the last row is its own. -/
def nx (h r : ℕ) : ℕ := if r + 1 < 2 ^ h then r + 1 else r

namespace Trace

variable (T : Trace)

def eRow (r : ℕ) : List EF := castRow 20 (T.exec r)

def eNext (r : ℕ) : List EF := castRow 2 (T.exec (nx T.he r))

def xRow (r : ℕ) : List EF := castRow 29 (T.ext r)

def xNext (r : ℕ) : List EF := castRow 13 (T.ext (nx T.hx r))

def pRow (r : ℕ) : List EF := castRow 110 (T.pos r)

/-- What the argument gives of a trace of `bytecode`. -/
structure Ok (bytecode : List F) : Prop where
  logMemory_le : T.logMemory ≤ 26
  hx_le : T.hx ≤ 22
  count : BusCount T.logMemory T.lb T.he T.hx T.hp bytecode (fun row => EF.ofBase (T.mem row))
    T.eRow T.xRow T.pRow
  exec_air : ∀ r < 2 ^ T.he, ∃ b, ∀ k, 2 ≤ k → k < 14 →
    (executionConstraints (T.eRow r) (T.eNext r) b).getD k 0 = 0
  ext_air : ∀ r < 2 ^ T.hx, ∃ b, ∀ k, 2 ≤ k → k < 35 →
    (extensionConstraints (T.xRow r) (T.xNext r) b).getD k 0 = 0
  pos_air : ∀ r < 2 ^ T.hp, ∃ b, ∀ k, 2 ≤ k → k < 96 →
    (poseidonConstraints (T.pRow r) [] b).getD k 0 = 0

theorem xNext_getD {i : ℕ} (h : i < 13) (r : ℕ) :
    (T.xNext r).getD i 0 = (T.xRow (nx T.hx r)).getD i 0 := by
  rw [xNext, xRow, getD_castRow _ h, getD_castRow _ (by omega)]

theorem eNext_getD {i : ℕ} (h : i < 2) (r : ℕ) :
    (T.eNext r).getD i 0 = (T.eRow (nx T.he r)).getD i 0 := by
  rw [eNext, eRow, getD_castRow _ h, getD_castRow _ (by omega)]

end Trace

/-! ## The extension-operation table's constraints, by name -/

/-- The constraints of the extension-operation table that are on the flags, the length and the
addresses, on a row `f` followed by `n`. -/
structure Ext.Air (f n : List EF) : Prop where
  be_bool : f.getD 0 0 * (1 - f.getD 0 0) = 0
  start_bool : f.getD 1 0 * (1 - f.getD 1 0) = 0
  add_bool : f.getD 3 0 * (1 - f.getD 3 0) = 0
  dot_bool : f.getD 4 0 * (1 - f.getD 4 0) = 0
  eq_bool : f.getD 5 0 * (1 - f.getD 5 0) = 0
  len_next : (1 - n.getD 1 0) * (f.getD 2 0 - (n.getD 2 0 + 1)) = 0
  be_next : (1 - n.getD 1 0) * (f.getD 0 0 - n.getD 0 0) = 0
  add_next : (1 - n.getD 1 0) * (f.getD 3 0 - n.getD 3 0) = 0
  dot_next : (1 - n.getD 1 0) * (f.getD 4 0 - n.getD 4 0) = 0
  eq_next : (1 - n.getD 1 0) * (f.getD 5 0 - n.getD 5 0) = 0
  idxA_next : (1 - n.getD 1 0)
    * (n.getD 6 0 - f.getD 6 0 - (f.getD 0 0 + (1 - f.getD 0 0) * const 5)) = 0
  idxB_next : (1 - n.getD 1 0) * (n.getD 7 0 - f.getD 7 0 - const 5) = 0
  len_end : n.getD 1 0 * (f.getD 2 0 - 1) = 0

theorem Ext.air_of {f n b : List EF}
    (h : ∀ k, 2 ≤ k → k < 35 → (extensionConstraints f n b).getD k 0 = 0) : Ext.Air f n :=
  have g : ∀ k, 2 ≤ k ∧ k < 35 → (extensionConstraints f n b).getD k 0 = 0 :=
    fun k hk => h k hk.1 hk.2
  ⟨g 2 (by norm_num), g 3 (by norm_num), g 4 (by norm_num), g 5 (by norm_num),
    g 6 (by norm_num), g 27 (by norm_num), g 28 (by norm_num), g 29 (by norm_num),
    g 30 (by norm_num), g 31 (by norm_num), g 32 (by norm_num), g 33 (by norm_num),
    g 34 (by norm_num)⟩

variable {T : Trace} {bytecode : List F}

theorem Trace.Ok.extAir (h : T.Ok bytecode) {r : ℕ} (hr : r < 2 ^ T.hx) :
    Ext.Air (T.xRow r) (T.xNext r) := by
  obtain ⟨b, hb⟩ := h.ext_air r hr
  exact Ext.air_of hb

/-- **The lengths are natural numbers.** On the row `d` before the last, `len` is between 1 and
`d + 1`. -/
theorem Trace.Ok.ext_len (h : T.Ok bytecode) : ∀ d r, r + d + 1 = 2 ^ T.hx →
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ d + 1 ∧ (T.xRow r).getD 2 0 = (L : EF) := by
  intro d
  induction d with
  | zero =>
    intro r hr
    have a := h.extAir (r := r) (by omega)
    have hn : nx T.hx r = r := by rw [nx, ite_eq_right (by omega)]
    have e1 := a.len_next
    have e2 := a.len_end
    rw [T.xNext_getD (by norm_num), hn] at e1 e2
    rw [T.xNext_getD (by norm_num), hn] at e1
    have hs : (T.xRow r).getD 1 0 = 1 := by linear_combination e1
    rw [hs, one_mul] at e2
    exact ⟨1, le_refl _, le_refl _, by rw [Nat.cast_one]; linear_combination e2⟩
  | succ d ih =>
    intro r hr
    have a := h.extAir (r := r) (by omega)
    have hn : nx T.hx r = r + 1 := by rw [nx, ite_eq_left (by omega)]
    obtain ⟨L, hL1, hL2, hL⟩ := ih (r + 1) (by omega)
    have e1 := a.len_next
    have e2 := a.len_end
    rw [T.xNext_getD (by norm_num), hn] at e1 e2
    rw [T.xNext_getD (by norm_num), hn, hL] at e1
    rcases mul_eq_zero.mp (h.extAir (r := r + 1) (by omega)).start_bool with h0 | h1
    · rw [h0, sub_zero, one_mul] at e1
      exact ⟨L + 1, by omega, by omega, by push_cast; linear_combination e1⟩
    · have hs : (T.xRow (r + 1)).getD 1 0 = 1 := by linear_combination -h1
      rw [hs, one_mul] at e2
      exact ⟨1, by omega, by omega, by rw [Nat.cast_one]; linear_combination e2⟩

/-- On every row, `len` is a natural number between 1 and `2^22`. -/
theorem Trace.Ok.ext_len' (h : T.Ok bytecode) {r : ℕ} (hr : r < 2 ^ T.hx) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ 2 ^ 22 ∧ (T.xRow r).getD 2 0 = (L : EF) := by
  obtain ⟨L, h1, h2, h3⟩ := h.ext_len (2 ^ T.hx - 1 - r) r (by omega)
  exact ⟨L, h1, le_trans h2 (le_trans (by omega)
    (Nat.pow_le_pow_right (by norm_num) h.hx_le)), h3⟩

end ZkLeanVM.Vm
