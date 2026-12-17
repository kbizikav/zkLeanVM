module

public import ZkEvm.Alloc

@[expose] public section

/-! Array allocation and common operations for the section fractions. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- One element of an array written. -/
theorem Arr.set {p : Word} {ws : List Word} (hA : Arr m p ws) {j : ℕ} (hj : j < ws.length)
    (v : Word) : Arr (m.store (p + BitVec.ofNat 256 j <<< 5 + 32#256) v) p (ws.set j v) := by
  obtain ⟨hl, hb, he⟩ := hA
  have hq := elem_toNat (p := p) (j := j) (by omega)
  refine ⟨?_, by rw [List.length_set]; exact hb, fun i hi => ?_⟩
  · rw [Machine.load_store_ne _ _ (by omega), List.length_set]
    exact hl
  · rw [List.length_set] at hi
    have hqi := elem_toNat (p := p) (j := i) (by omega)
    by_cases hij : i = j
    · subst hij
      rw [Machine.load_store, List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hi),
        List.getElem_set_self]
    · rw [Machine.load_store_ne _ _ (by omega), he i hi, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hij)]

def fractionCount (kind : Word) : ℕ :=
  if kind < 2#256 then 8 else if kind = 2#256 then 5 else if kind = 3#256 then 16 else 33

theorem fractionCount_le (kind : Word) : fractionCount kind ≤ 33 := by
  unfold fractionCount
  split_ifs <;> decide

set_option maxHeartbeats 1000000 in
theorem fractions_pre (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {l : List Word} (hl : 71 ≤ l.length)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m₁ m₂, 71 ≤ l'.length → (∀ i, i < 6 → l'.getD i 0 = l.getD i 0) →
      l'.getD 6 0 = m.load 64#256 → l'.getD 7 0 = m₁.load 64#256 →
      l'.getD 8 0 = Evm.bool (l.getD 0 0 < 2#256) →
      l'.getD 15 0 = BitVec.ofNat 256 (fractionCount (l.getD 0 0)) →
      Fresh m m₁ (l'.getD 15 0) → Fresh m₁ m₂ (l'.getD 15 0) →
      free m₂ < 2 ^ 64 → K .next l' m₂) :
    SExecs R env (fun_fractions.body.take 7) l m K := by
  yul_run using henv
  all_goals yul_locals
  all_goals (
    refine allocate_zero_c_spec henv hcd hf fun m₁ first _ => ?_
    rw [one_one]
    intro x hx
    subst x
    yul_run using henv
    have hf1 : 128 ≤ free m₁ := by rw [first.free]; omega
    refine allocate_zero_c_spec henv hcd hf1 fun m₂ second limit => ?_
    rw [one_one]
    intro y hy
    subst y
    yul_run using henv
    yul_locals
    subst_vars
    refine h _ m₁ m₂ (by simpa only [List.length_set] using hl) (fun i hi => ?_) ?_ ?_ ?_ ?_ ?_ ?_ limit)
  all_goals yul_locals
  all_goals try assumption
  all_goals
    simp only [bool_ne_zero, bool_eq_zero, bool_eq_zero', decide_eq_true_iff,
      decide_eq_false_iff_not, not_not] at *
    unfold fractionCount
    simp (disch := assumption) only [ite_eq_left, ite_eq_right]
    rfl

/-- A new array holds zeros. -/
theorem Fresh.arr {m m' : Machine} {n : Word} (hF : Fresh m m' n)
    (hlt : ZkEvm.free m + 32 + 32 * n.toNat < 2 ^ 64) :
    Arr m' (m.load 64#256) (List.replicate n.toNat 0) := by
  have hfm : ZkEvm.free m = (m.load 64#256).toNat := rfl
  refine ⟨by rw [hF.len, List.length_replicate], by rw [List.length_replicate]; omega,
    fun j hj => ?_⟩
  rw [List.length_replicate] at hj
  rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
  have tj := elem_toNat (p := m.load 64#256) (j := j) (by omega)
  exact load_zero fun i hi => hF.zero _ (by omega) (by omega)

/-- An element of a list given by its index. -/
theorem getD_range_map (g : ℕ → EF) {n k : ℕ} (hk : k < n) :
    (((List.range n).map g).map packed).getD k 0 = packed (g k) := by
  rw [getD_map_packed (by rw [List.length_map, List.length_range]; exact hk),
    List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hk),
    List.getElem_map, List.getElem_range]

/-- A memory or bytecode section's numerator `i`: less the multiplicity. -/
def lowNum (fs : List EF) (i : ℕ) : EF := 0 - fs.getD (2 * i + 1) 0

/-- A memory or bytecode section's denominator `i`, as the Lean verifier's `Section.fractions`
writes it. -/
def lowDen (kind : Word) (height : ℕ) (pt fs bs : List EF) (gamma : EF) (i : ℕ) : EF :=
  if kind = 0 then
    gamma - (bs.getD 0 0 * (mleOfIndex pt + const (i * 2 ^ height)) +
      bs.getD 1 0 * fs.getD (2 * i) 0 + bs.getD 15 0 * const 1)
  else
    gamma - (bs.getD 12 0 * (mleOfIndex pt + const (i * 2 ^ height)) + bs.getD 15 0 * const 2 +
      fs.getD (2 * i) 0)

/-- The address a table's lookup `i` (from 1) reads at, as the contract writes it. -/
def lookupAddr (kind : Word) (fs : List EF) (i : ℕ) : EF :=
  if kind = 2#256 then fs.getD (i) 0
  else if kind = 3#256 then
    fs.getD (if (i - 1) / 5 = 0 then 6 else if (i - 1) / 5 = 1 then 7 else 13) 0 + const ((i - 1) % 5)
  else if i ≤ 4 then fs.getD (7) 0 + const (i - 1)
  else if i ≤ 8 then fs.getD (8) 0 + const (i - 5)
  else if i ≤ 16 then fs.getD (1) 0 + const (i - 9)
  else fs.getD (2) 0 + const (i - 17)

/-- The value a table's lookup `i` (from 1) reads, as the contract writes it. -/
def lookupVal (kind : Word) (fs : List EF) (i : ℕ) : EF :=
  if kind = 2#256 then fs.getD (i + 3) 0
  else if kind = 3#256 then fs.getD (14 + (i - 1) / 5 * 5 + (i - 1) % 5) 0
  else if i ≤ 16 then fs.getD (9 + i) 0
  else fs.getD (77 + i) 0

/-- The fingerprint of a table's lookup `i` (from 1): the execution table's first is its
instruction in the bytecode, the others are memory reads. -/
def lookupFp (kind : Word) (fs bs : List EF) (i : ℕ) : EF :=
  if kind = 2#256 ∧ i = 1 then
    bs.getD (12) 0 * fs.getD (0) 0 + const 2 * bs.getD (15) 0 + sum ((List.range 12).map fun k => bs.getD (k) 0 * fs.getD (8 + k) 0)
  else bs.getD (0) 0 * lookupAddr kind fs i + bs.getD (1) 0 * lookupVal kind fs i + bs.getD (15) 0

end ZkEvm
