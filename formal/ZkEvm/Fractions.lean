module

public import ZkEvm.Alloc

@[expose] public section

/-!
# The fractions of a section

`fractions` gives the numerators and the denominators of a section's LogUp fractions at a row,
from the evaluations the proof gives. Its start (`fractions_pre`) makes the two arrays. For the
memory and the bytecode (`fun_fractions_low_spec`) they are the 8 cells of the row, each looked up
at the row's index (`mleOfIndex`) shifted by the cell's slice, as the Lean verifier's
`Section.fractions` writes them.

For a table (`fun_fractions_high_spec`) they are its bus fraction and a fraction of numerator 1
for each lookup, written here as the contract computes them (`busNum`, `busFp`, `lookupFp`): that
these are the table's constraints and buses of `Section.fractions` is not proved here. The proof
is in parts: the bus (`fractions_bus`), and the loop over the lookups (`fractions_tail`), a turn
of which (`lookup_turn`) is the address and the value read (`lookup_tree`), their fingerprint
(`lookup_mem`), or the instruction's (`lookup_instr`), and the store (`lookup_store`).

The contract's `i << height` is taken with `height ≤ 252`: above that the shift wraps and the
contract's check that it is a field element says nothing.
-/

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

set_option maxHeartbeats 2000000 in
/-- The start of `fractions`: the number of fractions of the section's kind, and two new arrays
of that length. -/
theorem fractions_pre (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {kind height point f c : Word}
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (n : Word) (m1 m2 : Machine) (x8 x9 x10 x11 x12 x13 : Word),
      n = (if kind < 2#256 then 8#256 else if kind = 2#256 then 5#256
        else if kind = 3#256 then 16#256 else 33#256) →
      Fresh m m1 n → Fresh m1 m2 n → free m1 < 2 ^ 64 → free m2 < 2 ^ 64 →
      K .next [kind, height, point, f, c, m.load 64#256, m1.load 64#256,
        Evm.bool (decide (kind < 2#256)), x8, x9, x10, x11, x12, x13, n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] m2) :
    SExecs R env (fun_fractions.body.take 7)
      ([kind, height, point, f, c] ++ List.replicate 129 0) m K := by
  simp only [fun_fractions, List.take_succ_cons, List.take_zero,
    List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  all_goals yul_vars
  all_goals (
    refine allocate_zero_b_spec henv hcd hf fun m1 hF1 hlt1 => ?_
    rw [one_one]
    intro w5 h5
    subst h5
    yul_run using henv
    have hf1 : 128 ≤ free m1 := by rw [hF1.free]; omega
    refine allocate_zero_b_spec henv hcd hf1 fun m2 hF2 hlt2 => ?_
    rw [one_one]
    intro w6 h6
    subst h6
    yul_run using henv
    yul_vars)
  · subst_vars
    rename_i x2 x1 x0
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at x2 x1 x0
    exact h _ m1 m2 _ _ _ _ _ _
      (by rw [ite_eq_right x2, ite_eq_right x1, ite_eq_right x0]; rfl) hF1 hF2 hlt1 hlt2
  · subst_vars
    rename_i x2 x1 x0
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at x2 x1
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not]
      at x0
    exact h _ m1 m2 _ _ _ _ _ _
      (by rw [ite_eq_right x2, ite_eq_right x1, ite_eq_left x0]; rfl) hF1 hF2 hlt1 hlt2
  · subst_vars
    rename_i x2 x1
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at x2
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not]
      at x1
    exact h _ m1 m2 _ _ _ _ _ _
      (by rw [ite_eq_right x2, ite_eq_left x1]; rfl) hF1 hF2 hlt1 hlt2
  · subst_vars
    rename_i x2
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not]
      at x2
    exact h _ m1 m2 _ _ _ _ _ _ (by rw [ite_eq_left x2]; rfl) hF1 hF2 hlt1 hlt2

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

set_option maxHeartbeats 4000000 in
/-- `fractions` of the memory and of the bytecode, after the arrays are made. -/
theorem fractions_low (henv : env.self.funs = funs) {kind height point f c nums dens B : Word}
    {pt fs bs : List EF} {gamma : EF} {lo : ℕ} {x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 : Word}
    {Q : Flow → List Word → Machine → Prop} (hx7 : x7 ≠ 0) (hh : height.toNat ≤ 252)
    (hP : Arr m point (pt.map packed)) (hF : Arr m f (fs.map packed))
    (hg : m.load c = packed gamma) (hB : m.load (c + 32#256) = B)
    (hBA : Arr m B (bs.map packed))
    (hN : Arr m nums (List.replicate 8 0)) (hD : Arr m dens (List.replicate 8 0))
    (hfb : f.toNat + 32 + 32 * fs.length ≤ lo)
    (hcb : c.toNat + 64 ≤ lo) (hbb : B.toNat + 32 + 32 * bs.length ≤ lo)
    (hnb : lo ≤ nums.toNat) (hdb : nums.toNat + 288 ≤ dens.toNat)
    (h : ∀ l' m', l'.getD 5 0 = nums → l'.getD 6 0 = dens →
      Arr m' nums (((List.range 8).map (lowNum fs)).map packed) →
      Arr m' dens (((List.range 8).map (lowDen kind height.toNat pt fs bs gamma)).map packed) →
      (∀ b, ¬(nums.toNat + 32 ≤ b ∧ b < nums.toNat + 288) →
        ¬(dens.toNat + 32 ≤ b ∧ b < dens.toNat + 288) → m'.byte b = m.byte b) → Q .leave l' m') :
    SExecs R env (fun_fractions.body.drop 7) [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] m Q := by
  have hpl : (m.load point).toNat = pt.length := by rw [hP.1, List.length_map]
  have hpt := hP.2.1
  rw [List.length_map] at hpt
  rw [show fun_fractions.body.drop 7 =
    (fun_fractions.body.drop 7).take 1 ++ fun_fractions.body.drop 8 from rfl]
  refine SExecs.append _ ?_
  generalize hK : andThen R env (List.drop 8 fun_fractions.body) Q = K
  have hKl : ∀ l' m', Q .leave l' m' → K .leave l' m' := fun l' m' hq => by
    subst hK
    exact hq
  simp only [fun_fractions, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero]
  yul_run using henv
  all_goals yul_vars
  rotate_left
  · rename_i hz
    exact absurd hz hx7
  rename_i w15 _ w15' h15 w16 _ w16' h16 _
  subst h15 h16
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (j : ℕ) (a : EF) (y17 y18 y19 y20 y21 : Word),
    l = [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, packed a, BitVec.ofNat 256 j, y17, y18, y19, y20, y21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] ∧ j ≤ pt.length ∧ (pt.length - j ≤ 31 → a = sum ((List.range j).map fun i =>
      pt.getD i 0 * EF.ofBase (natToF (2 ^ (pt.length - 1 - i))))) ∧ m' = m) ?_ ?_
  · exact ⟨0, 0, x17, x18, x19, x20, x21, by rw [packed_zero], Nat.zero_le _, fun _ => rfl, rfl⟩
  rintro l m1 ⟨j, a, y17, y18, y19, y20, y21, rfl, hj, ha, rfl⟩
  have tj : (BitVec.ofNat 256 j : Word).toNat = j := ofNat_toNat_lt (by omega)
  yul_run using henv
  all_goals yul_vars
  · rename_i hc _ _ _ _ _ _
    exact absurd hc (by decide)
  · rename_i w22z _ w22 h22 w23 _ hbr h23
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      tj, hpl] at hbr
    have hje : j = pt.length := by omega
    subst hje h22 h23
    have ea : a = mleOfIndex pt := ha (by omega)
    subst ea
    clear ha
    have hNl : (m1.load nums).toNat = 8 := hN.1
    have hDl : (m1.load dens).toNat = 8 := hD.1
    have hNb := hN.2.1
    have hDb := hD.2.1
    rw [List.length_replicate] at hNb hDb
    refine SExecs.loop ?_
    refine STurns.inv (fun l m' => ∃ (i : ℕ) (z24 z25 z26 z27 z28 z29 z30 z31 z32 z33 z34 z35 : Word),
      l = [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, packed (mleOfIndex pt), BitVec.ofNat 256 pt.length, y17, y18, y19, y20, y21, BitVec.ofNat 256 i, Evm.bool (decide (kind = 0)), z24, z25, z26, z27, z28, z29, z30, z31, z32, z33, z34, z35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] ∧ i ≤ 8 ∧
      (∀ b, ¬(nums.toNat + 32 ≤ b ∧ b < nums.toNat + 288) →
        ¬(dens.toNat + 32 ≤ b ∧ b < dens.toNat + 288) → m'.byte b = m1.byte b) ∧
      ∀ k, k < i → m'.load (nums + BitVec.ofNat 256 k <<< 5 + 32#256) = packed (lowNum fs k) ∧
        m'.load (dens + BitVec.ofNat 256 k <<< 5 + 32#256) =
          packed (lowDen kind height.toNat pt fs bs gamma k)) ?_ ?_
    · exact ⟨0, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, rfl, Nat.zero_le _, fun _ _ _ => rfl, fun k hk => absurd hk (by omega)⟩
    rintro l m2 ⟨i, z24, z25, z26, z27, z28, z29, z30, z31, z32, z33, z34, z35, rfl, hi, hfr, hdone⟩
    have ti : (BitVec.ofNat 256 i : Word).toNat = i := ofNat_toNat_lt (by omega)
    have hF2 : Arr m2 f (fs.map packed) := Arr.same hF fun b b1 b2 =>
      hfr b (by rw [List.length_map] at b2; omega) (by rw [List.length_map] at b2; omega)
    have hBA2 : Arr m2 B (bs.map packed) := Arr.same hBA fun b b1 b2 =>
      hfr b (by rw [List.length_map] at b2; omega) (by rw [List.length_map] at b2; omega)
    have c32 := toNat_addLit (a := c) (k := 32) (by omega)
    have hg2 : m2.load c = packed gamma := by
      rw [load_kept fun b b1 b2 => hfr b (by omega) (by omega)]
      exact hg
    have hB2 : m2.load (c + 32#256) = B := by
      rw [load_kept fun b b1 b2 => hfr b (by omega) (by omega)]
      exact hB
    have hNl2 : (m2.load nums).toNat = 8 := by
      rw [load_kept fun b b1 b2 => hfr b (by omega) (by omega)]
      exact hNl
    have hDl2 : (m2.load dens).toNat = 8 := by
      rw [load_kept fun b b1 b2 => hfr b (by omega) (by omega)]
      exact hDl
    yul_run using henv
    all_goals yul_vars
    · rename_i w5 w6 hex h5 h6
      subst h5 h6
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ti,
        show (8#256 : Word).toNat = 8 from rfl] at hex
      have hi8 : i = 8 := by omega
      subst hi8
      refine hKl _ _ (h _ m2 rfl rfl ⟨?_, ?_, fun k hk => ?_⟩ ⟨?_, ?_, fun k hk => ?_⟩ hfr)
      · rw [List.length_map, List.length_map, List.length_range]
        exact hNl2
      · rw [List.length_map, List.length_map, List.length_range]
        omega
      · rw [List.length_map, List.length_map, List.length_range] at hk
        rw [getD_range_map _ hk]
        exact (hdone k hk).1
      · rw [List.length_map, List.length_map, List.length_range]
        exact hDl2
      · rw [List.length_map, List.length_map, List.length_range]
        omega
      · rw [List.length_map, List.length_map, List.length_range] at hk
        rw [getD_range_map _ hk]
        exact (hdone k hk).2
    rename_i hlt8
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ti,
      show (8#256 : Word).toNat = 8 from rfl] at hlt8
    refine fun_fromBase_spec fun hxp => ?_
    have hX : i * 2 ^ height.toNat < 2 ^ 256 :=
      calc i * 2 ^ height.toNat ≤ 8 * 2 ^ 252 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hh)
        _ < 2 ^ 256 := by norm_num
    have ex : (BitVec.ofNat 256 i <<< height.toNat : Word) =
        BitVec.ofNat 256 (i * 2 ^ height.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, ti, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [ex] at hxp ⊢
    rw [BitVec.lt_def, ofNat_toNat_lt hX,
      show (2130706433#256 : Word).toNat = 2130706433 from rfl] at hxp
    have efb : (BitVec.ofNat 256 (i * 2 ^ height.toNat) <<< 224 : Word) =
        packed (const (i * 2 ^ height.toNat)) := by
      have e := fromBase_packed (natToF (i * 2 ^ height.toNat))
      rw [show (natToF (i * 2 ^ height.toNat)).val = i * 2 ^ height.toNat from
        Nat.mod_eq_of_lt hxp] at e
      exact e
    rw [efb]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w24 h24
    subst h24
    have hbl : (m2.load B).toNat = bs.length := by rw [hBA2.1, List.length_map]
    have hfl : (m2.load f).toNat = fs.length := by rw [hF2.1, List.length_map]
    yul_run using henv
    all_goals yul_vars
    · rename_i w25z _ w26 h26 hk0 _
      rw [h26, bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hk0
      rw [shl1]
      refine index_dyn_spec fun h2i => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at h2i
      rw [one_one, elemAddr, hF2.at h2i]
      intro _ w27 h27
      subst h27
      yul_run using henv
      yul_vars
      rename_i w28 h28 _
      subst h28
      rw [hB2]
      refine memory_array_index_access_uint256_dyn_54312_spec fun hb12 => ?_
      rw [hbl] at hb12
      rw [one_one]
      intro _
      rw [show (416#256 : Word) = BitVec.ofNat 256 (32 * 12 + 32) from rfl, hBA2.at hb12]
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      intro w29 h29
      subst h29
      yul_run using henv
      yul_vars
      rw [hB2]
      refine memory_array_index_access_uint256_dyn_54313_spec fun hb15 => ?_
      rw [hbl] at hb15
      rw [one_one]
      intro _
      rw [show (512#256 : Word) = BitVec.ofNat 256 (32 * 15 + 32) from rfl, hBA2.at hb15]
      refine fun_mulBase_53359_spec ?_
      rw [one_one, show scalarW 2 (packed (bs.getD 15 0)) =
        scalarW (natToF 2).val (packed (bs.getD 15 0)) from rfl, scalarW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      intro w25 h25
      subst h25
      yul_run using henv
      yul_vars
      rename_i w34 w35 h34 _ h35 _
      rw [shl1] at h34
      subst h34
      rw [← BitVec.ofNat_add] at h35
      subst h35
      refine index_dyn_spec fun h2i1 => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at h2i1
      rw [one_one, elemAddr, hF2.at h2i1]
      intro _
      refine usr_subLanes_54318_spec ?_
      rw [one_one, ← packed_zero, subW_packed]
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      yul_run using henv
      yul_vars
      have tn := elem_toNat (p := nums) (j := i) (by omega)
      have td := elem_toNat (p := dens) (j := i) (by omega)
      rw [Machine.load_store_ne _ _ (by omega), hg2]
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      yul_run using henv
      yul_vars
      rename_i wk hwk
      rw [← BitVec.ofNat_add] at hwk
      subst hwk
      refine fun _ => ⟨i + 1, _, _, _, _, _, _, _, _, _, _, _, _, rfl, by omega,
        fun b b1 b2 => ?_, fun k hk => ?_⟩
      · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
        exact hfr b b1 b2
      · have tnk := elem_toNat (p := nums) (j := k) (by omega)
        have tdk := elem_toNat (p := dens) (j := k) (by omega)
        by_cases hki : k = i
        · subst hki
          refine ⟨?_, ?_⟩
          · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
            rfl
          · rw [Machine.load_store, lowDen, ite_eq_right hk0,
              show (const 2 : EF) = EF.ofBase (natToF 2) from rfl]
            refine congrArg packed ?_
            generalize EF.ofBase (natToF 2) = two
            ring
        · obtain ⟨d1, d2⟩ := hdone k (by omega)
          refine ⟨?_, ?_⟩
          · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
            exact d1
          · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
            exact d2
    · rename_i w25z _ w26 w30 h26 hk0 h30 _
      rw [h26, bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not,
        not_not] at hk0
      subst h30
      rw [hB2]
      refine memory_array_index_access_uint256_dyn_47812_spec fun hb0 => ?_
      rw [hbl] at hb0
      rw [one_one]
      intro _
      rw [show m2.load (B + 32#256) = packed (bs.getD 0 0) from hBA2.at (j := 0) hb0]
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      intro w31 h31
      subst h31
      yul_run using henv
      yul_vars
      rw [hB2]
      refine memory_array_index_access_uint256_dyn_47813_spec fun hb1 => ?_
      rw [hbl] at hb1
      rw [one_one]
      intro _ w32 h32
      rw [show m2.load (B + 64#256) = packed (bs.getD 1 0) from hBA2.at (j := 1) hb1] at h32
      subst h32
      yul_run using henv
      yul_vars
      rw [shl1]
      refine index_dyn_spec fun h2i => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at h2i
      rw [one_one, elemAddr, hF2.at h2i]
      intro _
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      intro w33 h33
      subst h33
      yul_run using henv
      yul_vars
      rw [hB2]
      refine memory_array_index_access_uint256_dyn_54313_spec fun hb15 => ?_
      rw [hbl] at hb15
      rw [one_one]
      intro _
      rw [show (512#256 : Word) = BitVec.ofNat 256 (32 * 15 + 32) from rfl, hBA2.at hb15]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      intro w25 h25
      subst h25
      yul_run using henv
      yul_vars
      rename_i w34 w35 h34 _ h35 _
      rw [shl1] at h34
      subst h34
      rw [← BitVec.ofNat_add] at h35
      subst h35
      refine index_dyn_spec fun h2i1 => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at h2i1
      rw [one_one, elemAddr, hF2.at h2i1]
      intro _
      refine usr_subLanes_54318_spec ?_
      rw [one_one, ← packed_zero, subW_packed]
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      yul_run using henv
      yul_vars
      have tn := elem_toNat (p := nums) (j := i) (by omega)
      have td := elem_toNat (p := dens) (j := i) (by omega)
      rw [Machine.load_store_ne _ _ (by omega), hg2]
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      yul_run using henv
      yul_vars
      rename_i wk hwk
      rw [← BitVec.ofNat_add] at hwk
      subst hwk
      refine fun _ => ⟨i + 1, _, _, _, _, _, _, _, _, _, _, _, _, rfl, by omega,
        fun b b1 b2 => ?_, fun k hk => ?_⟩
      · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
        exact hfr b b1 b2
      · have tnk := elem_toNat (p := nums) (j := k) (by omega)
        have tdk := elem_toNat (p := dens) (j := k) (by omega)
        by_cases hki : k = i
        · subst hki
          refine ⟨?_, ?_⟩
          · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
            rfl
          · rw [Machine.load_store, lowDen, ite_eq_left hk0, show (const 1 : EF) = 1 from rfl,
              mul_one]
        · obtain ⟨d1, d2⟩ := hdone k (by omega)
          refine ⟨?_, ?_⟩
          · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
            exact d1
          · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
            exact d2
  · rename_i _ _ hlt
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def, tj, hpl] at hlt
    refine index_dyn_spec fun _ => ?_
    rw [one_one, elemAddr, hP.at hlt]
    intro _ w17 h17
    subst h17
    yul_run using henv
    yul_vars
    refine checked_sub_spec fun _ => ?_
    rw [one_one]
    intro w18 h18
    have t18 : w18.toNat = pt.length - j := by
      rw [h18, BitVec.toNat_sub, hpl, tj]
      omega
    clear h18
    yul_run using henv
    yul_vars
    rename_i w19 w20 w21z _ w21 h19 hgt h20 hltp h21
    have z0 : (0 : Word).toNat = 0 := rfl
    have hw18 : w18 ≠ 0 := fun e => by
      rw [e] at t18
      omega
    have t19 : w19.toNat = pt.length - j - 1 := by rw [h19, pred_toNat hw18, t18]
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def, show (2130706433#256 : Word).toNat = 2130706433 from rfl] at hltp
    have hv : (natToF w20.toNat).val = w20.toNat := Nat.mod_eq_of_lt hltp
    have e21 : w21 = packed (EF.ofBase (natToF w20.toNat) * pt.getD j 0) := by
      rw [← scalarW_packed, hv]
      exact h21
    clear h21
    subst e21
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w15 h15
    subst h15
    yul_run using henv
    yul_vars
    rename_i wk hwk
    rw [← BitVec.ofNat_add] at hwk
    subst hwk
    refine fun _ => ⟨j + 1, _, _, _, _, _, _, rfl, by omega, fun h31 => ?_, trivial⟩
    have t20 : w20.toNat = 2 ^ (pt.length - j - 1) := by
      rw [h20, BitVec.toNat_shiftLeft, t19, Nat.shiftLeft_eq,
        show (1#256 : Word).toNat = 1 from rfl, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
    have h30 : pt.length - j - 1 ≤ 30 := by
      by_contra hge
      have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 31 ≤ pt.length - j - 1)
      omega
    rw [List.range_succ, List.map_append, List.map_singleton, sum_snoc, ← ha (by omega), t20,
      show pt.length - j - 1 = pt.length - 1 - j by omega]
    ring

set_option maxHeartbeats 2000000 in
/-- `fractions` of the memory (`kind = 0`) and of the bytecode (`kind = 1`): the numerators and
the denominators of the 8 cells of a row, as the Lean verifier's `Section.fractions` has them,
in two new arrays. -/
theorem fun_fractions_low_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {kind height point f c B : Word} {pt fs bs : List EF} {gamma : EF}
    {Q : List Word → Machine → Prop} (hk : kind < 2#256) (hh : height.toNat ≤ 252)
    (hP : Arr m point (pt.map packed)) (hF : Arr m f (fs.map packed))
    (hg : m.load c = packed gamma) (hB : m.load (c + 32#256) = B)
    (hBA : Arr m B (bs.map packed))
    (hpb : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * pt.length ≤ free m)
    (hfb : 96 ≤ f.toNat ∧ f.toNat + 32 + 32 * fs.length ≤ free m)
    (hcb : 96 ≤ c.toNat ∧ c.toNat + 64 ≤ free m)
    (hbb : 96 ≤ B.toNat ∧ B.toNat + 32 + 32 * bs.length ≤ free m)
    (h : ∀ m' nums dens, Arr m' nums (((List.range 8).map (lowNum fs)).map packed) →
      Arr m' dens (((List.range 8).map (lowDen kind height.toNat pt fs bs gamma)).map packed) →
      nums.toNat = free m → dens.toNat = free m + 288 → free m' = free m + 576 →
      (∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → m'.byte b = m.byte b) → Q [nums, dens] m') :
    SCall R env fun_fractions [kind, height, point, f, c] m Q := by
  refine SCall.intro ?_
  rw [← List.take_append_drop 7 fun_fractions.body]
  refine SExecs.append _ ?_
  refine fractions_pre henv hcd hf fun n m1 m2 x8 x9 x10 x11 x12 x13 hn hF1 hF2 hlt1 hlt2 => ?_
  rw [ite_eq_left hk] at hn
  subst hn
  rw [andThen_next]
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hfm1 : free m1 = (m1.load 64#256).toNat := rfl
  have f1 := hF1.free
  have f2 := hF2.free
  have t8 : (8#256 : Word).toNat = 8 := rfl
  have k12 : ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → m2.byte b = m.byte b := fun b b1 b2 =>
    (hF2.kept b (by omega) b2).trans (hF1.kept b b1 b2)
  have c32 := toNat_addLit (a := c) (k := 32) (by omega)
  have n64 : (64#256 : Word).toNat = 64 := rfl
  refine fractions_low henv (lo := free m) (B := B) (gamma := gamma) (pt := pt) (fs := fs)
    (bs := bs) (by rw [bool_ne_zero, decide_eq_true_iff]; exact hk) hh
    (Arr.same hP fun b b1 b2 => k12 b (by rw [List.length_map] at b2; omega) (by omega))
    (Arr.same hF fun b b1 b2 => k12 b (by rw [List.length_map] at b2; omega) (by omega))
    (by rw [load_kept fun b b1 b2 => k12 b (by omega) (by omega)]; exact hg)
    (by rw [load_kept fun b b1 b2 => k12 b (by omega) (by omega)]; exact hB)
    (Arr.same hBA fun b b1 b2 => k12 b (by rw [List.length_map] at b2; omega) (by omega))
    (Arr.same (hF1.arr (by omega)) fun b b1 b2 =>
      hF2.kept b (by rw [List.length_replicate] at b2; omega) (by omega))
    (hF2.arr (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
    fun l' m' e5 e6 hN' hD' hfr => ?_
  show Q [l'.getD 5 0, l'.getD 6 0] m'
  rw [e5, e6]
  refine h m' _ _ hN' hD' rfl (by omega) ?_ fun b b1 b2 => ?_
  · have : free m' = free m2 := congrArg BitVec.toNat (load_kept fun b b1 b2 =>
      hfr b (by omega) (by omega))
    omega
  · rw [hfr b (by omega) (by omega)]
    exact k12 b b1 b2

/-- An element of an array of field elements, its index checked against the stored length. -/
theorem Arr.atc {p : Word} {bs : List EF} (h : Arr m p (bs.map packed)) (j : ℕ)
    (hj : j < (m.load p).toNat) : m.load (p + BitVec.ofNat 256 (32 * j + 32)) = packed (bs.getD j 0) :=
  h.at (by rw [h.1, List.length_map] at hj; exact hj)

/-- The execution table's bus data `i`: the value an operand has, by its flags. -/
def nu (fs : List EF) (i : ℕ) : EF :=
  fs.getD (11 + i) 0 * fs.getD (8 + i) 0 +
    (1 - fs.getD (11 + i) 0 - fs.getD (if i = 2 then 14 else 15) 0) * fs.getD (5 + i) 0 +
    fs.getD (if i = 2 then 14 else 15) 0 * (fs.getD (1) 0 + fs.getD (8 + i) 0)

/-- A table's bus numerator, as the contract writes it: of the execution table (`kind = 2`), of
the extension operations (`3`), of Poseidon (the others). -/
def busNum (kind : Word) (fs : List EF) : EF :=
  if kind = 2#256 then 1 - (const 2 * fs.getD (18) 0 - fs.getD (18) 0 * fs.getD (18) 0) - fs.getD (16) 0 - const 1065353217 * (fs.getD (18) 0 * (fs.getD (18) 0 - 1)) - fs.getD (17) 0
  else if kind = 3#256 then 0 - fs.getD (1) 0 * (fs.getD (3) 0 + fs.getD (4) 0 + fs.getD (5) 0)
  else 0 - fs.getD (0) 0

/-- A table's bus fingerprint, as the contract writes it. -/
def busFp (kind : Word) (fs bs : List EF) : EF :=
  if kind = 2#256 then bs.getD (0) 0 * (nu fs 0) + bs.getD (1) 0 * (nu fs 1) + bs.getD (2) 0 * (nu fs 2) + bs.getD (15) 0 * (fs.getD (19) 0)
  else if kind = 3#256 then bs.getD (0) 0 * (fs.getD (6) 0) + bs.getD (1) 0 * (fs.getD (7) 0) + bs.getD (2) 0 * (fs.getD (13) 0) + bs.getD (15) 0 * (const 4 * fs.getD (0) 0 + const 8 * fs.getD (3) 0 + const 16 * fs.getD (4) 0 + const 32 * fs.getD (5) 0 + const 64 * fs.getD (2) 0)
  else bs.getD (0) 0 * (fs.getD (8) 0 - const 4 * (1 - fs.getD (5) 0)) + bs.getD (1) 0 * (fs.getD (1) 0) + bs.getD (2) 0 * (fs.getD (2) 0) + bs.getD (15) 0 * (const 3 + const 2 * fs.getD (9) 0 + const 4 * fs.getD (4) 0 + const 8 * fs.getD (5) 0 + const 16 * (fs.getD (5) 0 * fs.getD (6) 0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The middle of `fractions`, for a table: its bus numerator and fingerprint. The execution
table's three bus values are put in a new array, past the free pointer's old place. -/
theorem fractions_bus (henv : env.self.funs = funs)
    {kind height point f c nums dens B : Word} {fs bs : List EF} {x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 : Word}
    {K : Flow → List Word → Machine → Prop}
    (hF : Arr m f (fs.map packed)) (hB : m.load (c + 32#256) = B) (hBA : Arr m B (bs.map packed))
    (hbl : 16 ≤ bs.length) (hf : 128 ≤ free m) (hf96 : 96 ≤ f.toNat) (hc96 : 96 ≤ c.toNat)
    (hb96 : 96 ≤ B.toNat)
    (hfb : f.toNat + 32 + 32 * fs.length ≤ free m) (hcb : c.toNat + 64 ≤ free m)
    (hbb : B.toNat + 32 + 32 * bs.length ≤ free m)
    (h : ∀ (m' : Machine) (y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 y56 y57 y58 y59 y60 y61 y62 y63 y64 y65 y66 y67 y68 y69 y70 y71 y72 y73 y74 y75 y76 y77 y78 y79 y80 y81 y82 y83 y84 y85 y86 y87 y88 y89 y90 : Word),
      (∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → m'.byte b = m.byte b) → free m ≤ free m' →
      free m' ≤ free m + 96 →
      K .next [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, c + 32#256, B, packed (busNum kind fs), packed (busFp kind fs bs), Evm.bool (decide (kind = 2#256)), Evm.bool (decide (kind = 2#256)), y42, y43, y44, y45, y46, y47, y48, y49, y50, y51, y52, y53, y54, y55, y56, y57, y58, y59, y60, y61, y62, y63, y64, y65, y66, y67, y68, y69, y70, y71, y72, y73, y74, y75, y76, y77, y78, y79, y80, y81, y82, y83, y84, y85, y86, y87, y88, y89, y90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] m') :
    SExecs R env ((fun_fractions.body.drop 8).take 7) [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] m K := by
  have c3 : (80879840001451919384001045261058892020911433267621717443310830747648#256 : Word) =
      packed (const 3) := by decide
  have c1 := packed_one
  simp only [fun_fractions, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  yul_run using henv
  all_goals yul_vars
  · subst_vars
    rename_i _ hk2 hk3
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hk2 hk3
    refine memory_array_index_access_uint256_dyn_47812_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 32#256) = _ from hF.atc 0 hb]
    refine usr_subLanes_54318_spec ?_
    rw [one_one, ← packed_zero, subW_packed]
    intro w38 hw38
    subst w38
    yul_run using henv
    yul_vars
    subst_vars
    rw [c3]
    refine memory_array_index_access_uint256_dyn_53358_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 320#256) = _ from hF.atc 9 hb]
    refine fun_mulBase_53359_spec ?_
    rw [one_one, show ∀ x : Word, scalarW 2 x = scalarW (natToF 2).val x from fun _ => rfl, scalarW_packed]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w45 hw45
    subst w45
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53360_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 160#256) = _ from hF.atc 4 hb]
    refine fun_mulBase_spec ?_
    rw [one_one, show ∀ x : Word, scalarW 4 x = scalarW (natToF 4).val x from fun _ => rfl, scalarW_packed]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w46 hw46
    subst w46
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53362_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 192#256) = _ from hF.atc 5 hb]
    refine fun_mulBase_53363_spec ?_
    rw [one_one, show ∀ x : Word, scalarW 8 x = scalarW (natToF 8).val x from fun _ => rfl, scalarW_packed]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w47 hw47
    subst w47
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53362_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 192#256) = _ from hF.atc 5 hb]
    intro w48 hw48
    subst w48
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53365_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 224#256) = _ from hF.atc 6 hb]
    yul_run using henv
    yul_vars
    refine fun_mulPacked_spec ?_
    rw [one_one, mulW_packed]
    refine fun_mulBase_53366_spec ?_
    rw [one_one, show ∀ x : Word, scalarW 16 x = scalarW (natToF 16).val x from fun _ => rfl, scalarW_packed]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w49 hw49
    subst w49
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53369_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 288#256) = _ from hF.atc 8 hb]
    intro w50 hw50
    subst w50
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53362_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 192#256) = _ from hF.atc 5 hb]
    refine usr_subLanes_48210_spec ?_
    rw [one_one, ← c1, subW_packed]
    refine fun_mulBase_spec ?_
    rw [one_one, show ∀ x : Word, scalarW 4 x = scalarW (natToF 4).val x from fun _ => rfl, scalarW_packed]
    yul_run using henv
    yul_vars
    refine usr_subLanes_spec ?_
    rw [one_one, subW_packed]
    intro w51 hw51
    subst w51
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_47813_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 64#256) = _ from hF.atc 1 hb]
    intro w52 hw52
    subst w52
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_47839_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 96#256) = _ from hF.atc 2 hb]
    yul_run using henv
    yul_vars
    refine fun_fingerprint_spec henv hBA hbl rfl rfl rfl rfl ?_
    rw [one_one]
    intro w39 hw39
    subst w39
    yul_run using henv
    rw [busNum, busFp, ite_eq_right hk2, ite_eq_right hk3, ite_eq_right hk2, ite_eq_right hk3] at h
    exact h m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => rfl) (Nat.le_refl _) (Nat.le_add_right _ _)
  · subst_vars
    rename_i _ hk2 hk3
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hk2
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not] at hk3
    refine memory_array_index_access_uint256_dyn_47813_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 64#256) = _ from hF.atc 1 hb]
    intro w53 hw53
    subst w53
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53375_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 128#256) = _ from hF.atc 3 hb]
    intro w54 hw54
    subst w54
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53360_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 160#256) = _ from hF.atc 4 hb]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w55 hw55
    subst w55
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53362_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 192#256) = _ from hF.atc 5 hb]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    yul_run using henv
    yul_vars
    refine fun_mulPacked_spec ?_
    rw [one_one, mulW_packed]
    refine usr_subLanes_54318_spec ?_
    rw [one_one, ← packed_zero, subW_packed]
    intro w38 hw38
    subst w38
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_47812_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 32#256) = _ from hF.atc 0 hb]
    refine fun_mulBase_spec ?_
    rw [one_one, show ∀ x : Word, scalarW 4 x = scalarW (natToF 4).val x from fun _ => rfl, scalarW_packed]
    intro w56 hw56
    subst w56
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53375_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 128#256) = _ from hF.atc 3 hb]
    refine fun_mulBase_53363_spec ?_
    rw [one_one, show ∀ x : Word, scalarW 8 x = scalarW (natToF 8).val x from fun _ => rfl, scalarW_packed]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w57 hw57
    subst w57
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53360_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 160#256) = _ from hF.atc 4 hb]
    refine fun_mulBase_53366_spec ?_
    rw [one_one, show ∀ x : Word, scalarW 16 x = scalarW (natToF 16).val x from fun _ => rfl, scalarW_packed]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w58 hw58
    subst w58
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53362_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 192#256) = _ from hF.atc 5 hb]
    refine fun_mulBase_53419_spec ?_
    rw [one_one, show ∀ x : Word, scalarW 32 x = scalarW (natToF 32).val x from fun _ => rfl, scalarW_packed]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w59 hw59
    subst w59
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_47839_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 96#256) = _ from hF.atc 2 hb]
    refine fun_mulBase_53421_spec ?_
    rw [one_one, show ∀ x : Word, scalarW 64 x = scalarW (natToF 64).val x from fun _ => rfl, scalarW_packed]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w60 hw60
    subst w60
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53365_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 224#256) = _ from hF.atc 6 hb]
    intro w61 hw61
    subst w61
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53391_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 256#256) = _ from hF.atc 7 hb]
    intro w62 hw62
    subst w62
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_53428_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 448#256) = _ from hF.atc 13 hb]
    yul_run using henv
    yul_vars
    refine fun_fingerprint_spec henv hBA hbl rfl rfl rfl rfl ?_
    rw [one_one]
    intro w39 hw39
    subst w39
    yul_run using henv
    rw [busNum, busFp, ite_eq_right hk2, ite_eq_left hk3, ite_eq_right hk2, ite_eq_left hk3] at h
    exact h m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => rfl) (Nat.le_refl _) (Nat.le_add_right _ _)
  · subst_vars
    rename_i _ hk2r
    refine allocate_memory_spec fun ha1 ha2 => ?_
    rw [one_one, show ((96#256 : Word) + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256 = 96#256 from rfl] at *
    intro w65 hw65
    subst w65
    yul_run using henv
    yul_vars
    subst_vars
    have hfm : free m = (m.load 64#256).toNat := rfl
    have n64 : (64#256 : Word).toNat = 64 := rfl
    have t96 : (m.load 64#256 + 96#256).toNat = free m + 96 := by
      rw [BitVec.toNat_add] at ha2 ⊢
      rw [show (96#256 : Word).toNat = 96 from rfl] at ha2 ⊢
      omega
    have hfl : (m.load f).toNat = fs.length := by rw [hF.1, List.length_map]
    refine SExecs.loop ?_
    refine STurns.inv (fun l m' => ∃ (i : ℕ) (y69 y70 y71 y72 y73 y74 y75 y76 y77 y78 y79 y80 y81 : Word),
      l = [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, c + 32#256, m.load (c + 32#256), 0#256, 0#256, Evm.bool (decide (kind = 2#256)), Evm.bool (decide (kind = 2#256)), x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, 96#256, 0#256, m.load 64#256, 96#256, 0#256, BitVec.ofNat 256 i, y69, y70, y71, y72, y73, y74, y75, y76, y77, y78, y79, y80, y81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] ∧ i ≤ 3 ∧
      (∀ b, ¬(free m ≤ b ∧ b < free m + 96) → ¬(64 ≤ b ∧ b < 96) → m'.byte b = m.byte b) ∧
      free m' = free m + 96 ∧
      ∀ k, k < i → m'.load (m.load 64#256 + BitVec.ofNat 256 k <<< 5) = packed (nu fs k)) ?_ ?_
    · refine ⟨0, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, rfl, Nat.zero_le _, fun b b1 b2 => ?_, ?_, fun k hk => absurd hk (by omega)⟩
      · rw [Machine.byte_write_ne _ _ (by rw [readBytes_length]; rw [show (96#256 : Word).toNat = 96 from rfl]; omega),
          Machine.byte_store_ne _ _ (by omega)]
      · have e : ((m.store 64#256 (m.load 64#256 + 96#256)).write (m.load 64#256).toNat
            (readBytes env.calldata (BitVec.ofNat 256 env.calldata.size).toNat (96#256).toNat)).load 64#256 =
            m.load 64#256 + 96#256 := by
          rw [Machine.load_write_ne _ _ (by omega), Machine.load_store]
        exact (congrArg BitVec.toNat e).trans t96
    rintro l m1 ⟨i, y69, y70, y71, y72, y73, y74, y75, y76, y77, y78, y79, y80, y81, rfl, hi, hfr, hfree, hdone⟩
    have ti : (BitVec.ofNat 256 i : Word).toNat = i := ofNat_toNat_lt (by omega)
    have hF1 : Arr m1 f (fs.map packed) := Arr.same hF fun b b1 b2 =>
      hfr b (by rw [List.length_map] at b2; omega) (by omega)
    have hfl1 : (m1.load f).toNat = fs.length := by rw [hF1.1, List.length_map]
    have hfl := hfl1
    yul_run using henv
    all_goals yul_vars
    · rename_i hex
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ti,
        show (3#256 : Word).toNat = 3 from rfl] at hex
      have hi3 : i = 3 := by omega
      subst hi3
      have l0 : m1.load (m.load 64#256) = packed (nu fs 0) := by
        have := hdone 0 (by omega)
        rw [show (BitVec.ofNat 256 0 <<< 5 : Word) = 0#256 from by decide, BitVec.add_zero] at this
        exact this
      have l1 : m1.load (m.load 64#256 + 32#256) = packed (nu fs 1) := by
        have := hdone 1 (by omega)
        rw [show (BitVec.ofNat 256 1 <<< 5 : Word) = 32#256 from by decide] at this
        exact this
      have l2 : m1.load (m.load 64#256 + 64#256) = packed (nu fs 2) := by
        have := hdone 2 (by omega)
        rw [show (BitVec.ofNat 256 2 <<< 5 : Word) = 64#256 from by decide] at this
        exact this
      have hBA1 : Arr m1 (m.load (c + 32#256)) (bs.map packed) := Arr.same hBA fun b b1 b2 =>
        hfr b (by rw [List.length_map] at b2; omega) (by omega)
      refine memory_array_index_access_uint256_dyn_53483_spec fun hb => ?_
      rw [one_one]
      intro _
      rw [show m1.load (f + 608#256) = _ from hF1.atc 18 hb]
      refine fun_mulBase_53359_spec ?_
      rw [one_one, show ∀ x : Word, scalarW 2 x = scalarW (natToF 2).val x from fun _ => rfl, scalarW_packed]
      intro w82 hw82
      subst w82
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_53483_spec fun hb => ?_
      rw [one_one]
      intro _
      rw [show m1.load (f + 608#256) = _ from hF1.atc 18 hb]
      refine fun_squarePacked_spec ?_
      rw [one_one, squareW_packed]
      yul_run using henv
      yul_vars
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      intro w83 hw83
      subst w83
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_53483_spec fun hb => ?_
      rw [one_one]
      intro _
      rw [show m1.load (f + 608#256) = _ from hF1.atc 18 hb]
      intro w84 hw84
      subst w84
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_53483_spec fun hb => ?_
      rw [one_one]
      intro _
      rw [show m1.load (f + 608#256) = _ from hF1.atc 18 hb]
      refine usr_subLanes_47875_spec ?_
      rw [one_one, ← c1, subW_packed]
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      refine fun_mulBase_53489_spec ?_
      rw [one_one, show ∀ x : Word, scalarW 1065353217 x = scalarW (natToF 1065353217).val x from fun _ => rfl, scalarW_packed]
      intro w85 hw85
      subst w85
      yul_run using henv
      yul_vars
      refine usr_subLanes_48210_spec ?_
      rw [one_one, ← c1, subW_packed]
      intro w86 hw86
      subst w86
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_53491_spec fun hb => ?_
      rw [one_one]
      intro _
      rw [show m1.load (f + 544#256) = _ from hF1.atc 16 hb]
      yul_run using henv
      yul_vars
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      intro w87 hw87
      subst w87
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_53492_spec fun hb => ?_
      rw [one_one]
      intro _
      rw [show m1.load (f + 576#256) = _ from hF1.atc 17 hb]
      yul_run using henv
      yul_vars
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      intro w38 hw38
      subst w38
      yul_run using henv
      yul_vars
      subst_vars
      rw [l0, l1, l2]
      refine memory_array_index_access_uint256_dyn_53493_spec fun hb => ?_
      rw [one_one]
      intro _
      rw [show m1.load (f + 640#256) = _ from hF1.atc 19 hb]
      yul_run using henv
      yul_vars
      refine fun_fingerprint_spec henv hBA1 hbl rfl rfl rfl rfl ?_
      rw [one_one]
      intro w39 hw39
      subst w39
      yul_run using henv
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not,
        not_not] at hk2r
      rw [busNum, busFp, ite_eq_left hk2r, ite_eq_left hk2r] at h
      exact h m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun b b1 b2 => hfr b (by omega) b2) (by omega) (by omega)
    · subst_vars
      rename_i _ hi2
      rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hi2
      rw [show (15#256 &&& 255#256 : Word) = BitVec.ofNat 256 15 from by decide]
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _ w71 hw71
      subst w71
      yul_run using henv
      yul_vars
      subst_vars
      rw [← BitVec.ofNat_add]
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _
      refine usr_subLanes_48210_spec ?_
      rw [one_one, ← c1, subW_packed]
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      intro w74 hw74
      subst w74
      yul_run using henv
      yul_vars
      subst_vars
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _ w75 hw75
      subst w75
      yul_run using henv
      yul_vars
      subst_vars
      rw [← BitVec.ofNat_add]
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      intro w78 hw78
      subst w78
      yul_run using henv
      yul_vars
      subst_vars
      rw [← BitVec.ofNat_add]
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      intro w80 hw80
      subst w80
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_47813_spec fun hb => ?_
      rw [one_one]
      intro _
      rw [show m1.load (f + 64#256) = _ from hF1.atc 1 hb]
      intro w81 hw81
      subst w81
      yul_run using henv
      yul_vars
      subst_vars
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      yul_run using henv
      yul_vars
      refine memory_array_index_access_array_uint256_spec fun _ => ?_
      rw [one_one]
      yul_run using henv
      yul_vars
      rename_i wk hwk
      rw [← BitVec.ofNat_add] at hwk
      subst hwk
      have e5 : (BitVec.ofNat 256 i <<< 5 : Word).toNat = 32 * i := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ti]
        omega
      have ta : (m.load 64#256 + BitVec.ofNat 256 i <<< 5).toNat = free m + 32 * i := by
        rw [BitVec.toNat_add, e5]
        omega
      have hi2 : ¬i = 2 := fun e => hi2 (by rw [e])
      refine fun _ => ⟨i + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, by omega, fun b b1 b2 => ?_, ?_, fun k hk => ?_⟩
      · rw [Machine.byte_store_ne _ _ (by omega)]
        exact hfr b b1 b2
      · exact (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans hfree
      · by_cases hki : k = i
        · subst hki
          rw [Machine.load_store, nu, ite_eq_right hi2]
        · have e5k : (BitVec.ofNat 256 k <<< 5 : Word).toNat = 32 * k := by
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ofNat_toNat_lt (by omega)]
            omega
          have tak : (m.load 64#256 + BitVec.ofNat 256 k <<< 5).toNat = free m + 32 * k := by
            rw [BitVec.toNat_add, e5k]
            omega
          rw [Machine.load_store_ne _ _ (by omega)]
          exact hdone k (by omega)
    · subst_vars
      rename_i _ hi2
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not] at hi2
      rw [show (14#256 &&& 255#256 : Word) = BitVec.ofNat 256 14 from by decide]
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _ w71 hw71
      subst w71
      yul_run using henv
      yul_vars
      subst_vars
      rw [← BitVec.ofNat_add]
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _
      refine usr_subLanes_48210_spec ?_
      rw [one_one, ← c1, subW_packed]
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      intro w74 hw74
      subst w74
      yul_run using henv
      yul_vars
      subst_vars
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _ w75 hw75
      subst w75
      yul_run using henv
      yul_vars
      subst_vars
      rw [← BitVec.ofNat_add]
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      intro w78 hw78
      subst w78
      yul_run using henv
      yul_vars
      subst_vars
      rw [← BitVec.ofNat_add]
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      intro w80 hw80
      subst w80
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_47813_spec fun hb => ?_
      rw [one_one]
      intro _
      rw [show m1.load (f + 64#256) = _ from hF1.atc 1 hb]
      intro w81 hw81
      subst w81
      yul_run using henv
      yul_vars
      subst_vars
      refine index_dyn_spec fun hb => ?_
      rw [ofNat_toNat_lt (by omega), hfl] at hb
      rw [one_one, elemAddr, hF1.at hb]
      intro _
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      yul_run using henv
      yul_vars
      refine memory_array_index_access_array_uint256_spec fun _ => ?_
      rw [one_one]
      yul_run using henv
      yul_vars
      rename_i wk hwk
      rw [← BitVec.ofNat_add] at hwk
      subst hwk
      have e5 : (BitVec.ofNat 256 i <<< 5 : Word).toNat = 32 * i := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ti]
        omega
      have ta : (m.load 64#256 + BitVec.ofNat 256 i <<< 5).toNat = free m + 32 * i := by
        rw [BitVec.toNat_add, e5]
        omega
      have hi2 : i = 2 := by
        have := congrArg BitVec.toNat hi2
        rw [ti] at this
        exact this
      refine fun _ => ⟨i + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, by omega, fun b b1 b2 => ?_, ?_, fun k hk => ?_⟩
      · rw [Machine.byte_store_ne _ _ (by omega)]
        exact hfr b b1 b2
      · exact (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans hfree
      · by_cases hki : k = i
        · subst hki
          rw [Machine.load_store, nu, ite_eq_left hi2]
        · have e5k : (BitVec.ofNat 256 k <<< 5 : Word).toNat = 32 * k := by
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ofNat_toNat_lt (by omega)]
            omega
          have tak : (m.load 64#256 + BitVec.ofNat 256 k <<< 5).toNat = free m + 32 * k := by
            rw [BitVec.toNat_add, e5k]
            omega
          rw [Machine.load_store_ne _ _ (by omega)]
          exact hdone k (by omega)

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

/-- A word that is 1 or 0 for a proposition. -/
theorem of_bool_one {p : Prop} [Decidable p] (h : Evm.bool (decide p) = 1#256) : p := by
  by_contra hn
  rw [decide_eq_false hn] at h
  exact absurd h (by decide)

/-- A small number as a field element in a word. -/
theorem fromBase_const {x : Word} {n : ℕ} (hx : x.toNat = n) (hn : n < 2130706433) :
    x <<< 224 = packed (const n) := by
  have e := fromBase_packed (natToF n)
  rw [show (natToF n).val = n from Nat.mod_eq_of_lt hn] at e
  have hx' : x = BitVec.ofNat 256 n := by
    apply BitVec.eq_of_toNat_eq
    rw [hx, BitVec.toNat_ofNat]
    omega
  rw [hx']
  exact e

/-- The body of the loop that is statement `k`. -/
def loopAt (ss : List Stmt) (k : ℕ) : List Stmt :=
  match ss[k]? with
  | some (.loop _ _ b) => b
  | _ => []

/-- The first branch of the choice that is statement `k`. -/
def yesAt (ss : List Stmt) (k : ℕ) : List Stmt :=
  match ss[k]? with
  | some (.ite _ y _) => y
  | _ => []

/-- The second branch of the choice that is statement `k`. -/
def noAt (ss : List Stmt) (k : ℕ) : List Stmt :=
  match ss[k]? with
  | some (.ite _ _ n) => n
  | _ => []

/-- One turn of the loop over a table's lookups in `fractions`; a memory lookup's part of it;
the instruction lookup's. -/
def lkBody : List Stmt := loopAt fun_fractions.body 19
def lkA : List Stmt := yesAt lkBody 4
def lkB : List Stmt := noAt lkBody 4

/-- Statements in two parts. -/
theorem SExecs.split (k : ℕ) {ss : List Stmt} {l : List Word}
    {Q : Flow → List Word → Machine → Prop}
    (h : SExecs R env (ss.take k) l m (andThen R env (ss.drop k) Q)) : SExecs R env ss l m Q := by
  have e := SExecs.append (ss.take k) h
  rwa [List.take_append_drop] at e

/-- A condition's value, with no step into the statements after it. -/
macro "yul_cond" : tactic => `(tactic| repeat' (first
  | refine SEval1.lit ?_ | refine SEval1.var ?_ | refine SEval1.imm ?_
  | refine SEval1.pure2 (fun _ _ => rfl) ?_ | refine SEval1.pure1 (fun _ => rfl) ?_
  | refine SArgs.nil ?_ | refine SArgs.cons ?_))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- What a memory lookup reads: its address and its value, by the table and the lookup. -/
theorem lookup_tree (henv : env.self.funs = funs)
    {kind height point f c nums dens : Word} {fs : List EF} {i : ℕ}
    {x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x93 x94 x95 x96 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 : Word}
    {K : Flow → List Word → Machine → Prop}
    (hF : Arr m f (fs.map packed)) (hi1 : 1 ≤ i) (hi : i < 64)
    (h : ∀ (y98 y99 y100 y101 y102 y103 y104 y105 y106 y107 y108 y109 y110 y111 y112 y113 y114 y115 y116 y117 y118 y119 y120 y121 y122 y123 y124 y125 y126 : Word), K .next [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, BitVec.ofNat 256 i, x93, x94, packed (lookupAddr kind fs i), packed (lookupVal kind fs i), Evm.bool (decide (kind = 2#256)), y98, y99, y100, y101, y102, y103, y104, y105, y106, y107, y108, y109, y110, y111, y112, y113, y114, y115, y116, y117, y118, y119, y120, y121, y122, y123, y124, y125, y126, x127, x128, x129, x130, x131, x132, x133] m) :
    SExecs R env ((lkA.drop 3).take 1) [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, BitVec.ofNat 256 i, x93, x94, x95, x96, Evm.bool (decide (kind = 2#256)), x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] m K := by
  have hfl : (m.load f).toNat = fs.length := by rw [hF.1, List.length_map]
  have ti : (BitVec.ofNat 256 i : Word).toNat = i := ofNat_toNat_lt (by omega)
  simp only [lkA, lkBody, yesAt, loopAt, fun_fractions, List.getElem?_cons_succ, List.getElem?_cons_zero, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  yul_run using henv
  all_goals yul_vars
  · subst_vars
    rename_i hk2 hk3 h4 h8 h16
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not, BitVec.lt_def, ti, show (4#256 : Word).toNat = 4 from rfl] at h4
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not, BitVec.lt_def, ti, show (8#256 : Word).toNat = 8 from rfl] at h8
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not, BitVec.lt_def, ti, show (16#256 : Word).toNat = 16 from rfl] at h16
    refine memory_array_index_access_uint256_dyn_47839_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 96#256) = _ from hF.atc 2 hb]
    intro w102 hw102
    subst w102
    yul_run using henv
    yul_vars
    rename_i wq hwq _
    subst hwq
    have t : (BitVec.ofNat 256 i + 115792089237316195423570985008687907853269984665640564039457584007913129639919#256 : Word).toNat = i - 17 := by
      rw [BitVec.toNat_add, ti, show (115792089237316195423570985008687907853269984665640564039457584007913129639919#256 : Word).toNat = 115792089237316195423570985008687907853269984665640564039457584007913129639919 from rfl]
      omega
    refine fun_fromBase_spec fun _ => ?_
    rw [one_one, fromBase_const t (by omega)]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w95 hw95
    subst w95
    yul_run using henv
    yul_vars
    rename_i wq hwq _
    subst hwq
    rw [← BitVec.ofNat_add]
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w96 hw96
    subst w96
    yul_run using henv
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hk2 hk3
    have ea : lookupAddr kind fs i = fs.getD 2 0 + const (i - 17) := by
      rw [lookupAddr, ite_eq_right hk2, ite_eq_right hk3, ite_eq_right (show ¬i ≤ 4 by omega), ite_eq_right (show ¬i ≤ 8 by omega), ite_eq_right (show ¬i ≤ 16 by omega)]
    have ev : lookupVal kind fs i = fs.getD (77 + i) 0 := by
      rw [lookupVal, ite_eq_right hk2, ite_eq_right hk3, ite_eq_right (show ¬i ≤ 16 by omega)]
    rw [ea, ev] at h
    exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · subst_vars
    rename_i hk2 hk3 h4 h8 h16
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not, BitVec.lt_def, ti, show (4#256 : Word).toNat = 4 from rfl] at h4
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not, BitVec.lt_def, ti, show (8#256 : Word).toNat = 8 from rfl] at h8
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ti, show (16#256 : Word).toNat = 16 from rfl] at h16
    refine memory_array_index_access_uint256_dyn_47813_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 64#256) = _ from hF.atc 1 hb]
    intro w105 hw105
    subst w105
    yul_run using henv
    yul_vars
    rename_i wq hwq _
    subst hwq
    have t : (BitVec.ofNat 256 i + 115792089237316195423570985008687907853269984665640564039457584007913129639927#256 : Word).toNat = i - 9 := by
      rw [BitVec.toNat_add, ti, show (115792089237316195423570985008687907853269984665640564039457584007913129639927#256 : Word).toNat = 115792089237316195423570985008687907853269984665640564039457584007913129639927 from rfl]
      omega
    refine fun_fromBase_spec fun _ => ?_
    rw [one_one, fromBase_const t (by omega)]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w95 hw95
    subst w95
    yul_run using henv
    yul_vars
    rename_i wq hwq _
    subst hwq
    rw [← BitVec.ofNat_add]
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w96 hw96
    subst w96
    yul_run using henv
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hk2 hk3
    have ea : lookupAddr kind fs i = fs.getD 1 0 + const (i - 9) := by
      rw [lookupAddr, ite_eq_right hk2, ite_eq_right hk3, ite_eq_right (show ¬i ≤ 4 by omega), ite_eq_right (show ¬i ≤ 8 by omega), ite_eq_left (show i ≤ 16 by omega)]
    have ev : lookupVal kind fs i = fs.getD (9 + i) 0 := by
      rw [lookupVal, ite_eq_right hk2, ite_eq_right hk3, ite_eq_left (show i ≤ 16 by omega)]
    rw [ea, ev] at h
    exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · subst_vars
    rename_i hk2 hk3 h4 h8
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not, BitVec.lt_def, ti, show (4#256 : Word).toNat = 4 from rfl] at h4
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ti, show (8#256 : Word).toNat = 8 from rfl] at h8
    refine memory_array_index_access_uint256_dyn_53369_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 288#256) = _ from hF.atc 8 hb]
    intro w108 hw108
    subst w108
    yul_run using henv
    yul_vars
    rename_i wq hwq _
    subst hwq
    have t : (BitVec.ofNat 256 i + 115792089237316195423570985008687907853269984665640564039457584007913129639931#256 : Word).toNat = i - 5 := by
      rw [BitVec.toNat_add, ti, show (115792089237316195423570985008687907853269984665640564039457584007913129639931#256 : Word).toNat = 115792089237316195423570985008687907853269984665640564039457584007913129639931 from rfl]
      omega
    refine fun_fromBase_spec fun _ => ?_
    rw [one_one, fromBase_const t (by omega)]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w95 hw95
    subst w95
    yul_run using henv
    yul_vars
    rename_i wq hwq _
    subst hwq
    rw [← BitVec.ofNat_add]
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w96 hw96
    subst w96
    yul_run using henv
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hk2 hk3
    have ea : lookupAddr kind fs i = fs.getD 8 0 + const (i - 5) := by
      rw [lookupAddr, ite_eq_right hk2, ite_eq_right hk3, ite_eq_right (show ¬i ≤ 4 by omega), ite_eq_left (show i ≤ 8 by omega)]
    have ev : lookupVal kind fs i = fs.getD (9 + i) 0 := by
      rw [lookupVal, ite_eq_right hk2, ite_eq_right hk3, ite_eq_left (show i ≤ 16 by omega)]
    rw [ea, ev] at h
    exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · subst_vars
    rename_i hk2 hk3 h4
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ti, show (4#256 : Word).toNat = 4 from rfl] at h4
    refine memory_array_index_access_uint256_dyn_53391_spec fun hb => ?_
    rw [one_one]
    intro _
    rw [show m.load (f + 256#256) = _ from hF.atc 7 hb]
    intro w111 hw111
    subst w111
    yul_run using henv
    yul_vars
    rename_i wq hwq _
    subst hwq
    have t : (BitVec.ofNat 256 i + ~~~0#256 : Word).toNat = i - 1 := by
      rw [BitVec.toNat_add, ti, show (~~~0#256 : Word).toNat = 115792089237316195423570985008687907853269984665640564039457584007913129639935 from rfl]
      omega
    refine fun_fromBase_spec fun _ => ?_
    rw [one_one, fromBase_const t (by omega)]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w95 hw95
    subst w95
    yul_run using henv
    yul_vars
    rename_i wq hwq _
    subst hwq
    rw [← BitVec.ofNat_add]
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w96 hw96
    subst w96
    yul_run using henv
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hk2 hk3
    have ea : lookupAddr kind fs i = fs.getD 7 0 + const (i - 1) := by
      rw [lookupAddr, ite_eq_right hk2, ite_eq_right hk3, ite_eq_left (show i ≤ 4 by omega)]
    have ev : lookupVal kind fs i = fs.getD (9 + i) 0 := by
      rw [lookupVal, ite_eq_right hk2, ite_eq_right hk3, ite_eq_left (show i ≤ 16 by omega)]
    rw [ea, ev] at h
    exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rename_i hc _ _ _ _ _ _ _ _
    clear hc
    subst_vars
    rename_i hk2 hk3 hs0 hs1
    have t114 : ((BitVec.ofNat 256 i + ~~~0#256) : Word).toNat = i - 1 := by
      rw [BitVec.toNat_add, ti, show (~~~0#256 : Word).toNat = 115792089237316195423570985008687907853269984665640564039457584007913129639935 from rfl]
      omega
    have n5 : (5#256 : Word).toNat = 5 := rfl
    have n14 : (14#256 : Word).toNat = 14 := rfl
    have t116 : ((BitVec.ofNat 256 i + ~~~0#256) / 5#256 : Word).toNat = (i - 1) / 5 := by
      rw [BitVec.toNat_udiv, t114, n5]
    have t117 : ((BitVec.ofNat 256 i + ~~~0#256) % 5#256 : Word).toNat = (i - 1) % 5 := by
      rw [BitVec.toNat_umod, t114, n5]
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hs0
    have s0 : ¬(i - 1) / 5 = 0 := fun e => hs0 (BitVec.eq_of_toNat_eq (by rw [t116, e]; rfl))
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hs1
    have s1 : ¬(i - 1) / 5 = 1 := fun e => hs1 (BitVec.eq_of_toNat_eq (by rw [t116, e]; rfl))
    rw [show (13#256 &&& 255#256 : Word) = BitVec.ofNat 256 13 from by decide]
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w123 hw123
    subst w123
    yul_run using henv
    yul_vars
    refine fun_fromBase_spec fun _ => ?_
    rw [one_one, fromBase_const t117 (by omega)]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w95 hw95
    subst w95
    yul_run using henv
    yul_vars
    rename_i w124 w125 hw124 _ hw125 _
    subst hw125 hw124
    refine checked_add_spec fun _ => ?_
    rw [one_one]
    have e : (14#256 + (BitVec.ofNat 256 i + ~~~0#256) / 5#256 * 5#256 + (BitVec.ofNat 256 i + ~~~0#256) % 5#256 : Word) =
        BitVec.ofNat 256 (14 + (i - 1) / 5 * 5 + (i - 1) % 5) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, t116, t117, n5, n14,
        BitVec.toNat_ofNat]
      omega
    rw [e]
    yul_run using henv
    yul_vars
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w96 hw96
    subst w96
    yul_run using henv
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hk2
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not] at hk3
    have ea : lookupAddr kind fs i = fs.getD 13 0 + const ((i - 1) % 5) := by
      rw [lookupAddr, ite_eq_right hk2, ite_eq_left hk3, ite_eq_right s0, ite_eq_right s1]
    have ev : lookupVal kind fs i = fs.getD (14 + (i - 1) / 5 * 5 + (i - 1) % 5) 0 := by
      rw [lookupVal, ite_eq_right hk2, ite_eq_left hk3]
    rw [ea, ev] at h
    exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rename_i hc _ _ _ _ _ _ _ _
    clear hc
    subst_vars
    rename_i hk2 hk3 hs0 hs1
    have t114 : ((BitVec.ofNat 256 i + ~~~0#256) : Word).toNat = i - 1 := by
      rw [BitVec.toNat_add, ti, show (~~~0#256 : Word).toNat = 115792089237316195423570985008687907853269984665640564039457584007913129639935 from rfl]
      omega
    have n5 : (5#256 : Word).toNat = 5 := rfl
    have n14 : (14#256 : Word).toNat = 14 := rfl
    have t116 : ((BitVec.ofNat 256 i + ~~~0#256) / 5#256 : Word).toNat = (i - 1) / 5 := by
      rw [BitVec.toNat_udiv, t114, n5]
    have t117 : ((BitVec.ofNat 256 i + ~~~0#256) % 5#256 : Word).toNat = (i - 1) % 5 := by
      rw [BitVec.toNat_umod, t114, n5]
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hs0
    have s0 : ¬(i - 1) / 5 = 0 := fun e => hs0 (BitVec.eq_of_toNat_eq (by rw [t116, e]; rfl))
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not] at hs1
    have s1 : (i - 1) / 5 = 1 := by
      have e := congrArg BitVec.toNat hs1
      rw [t116] at e
      exact e
    rw [show (7#256 &&& 255#256 : Word) = BitVec.ofNat 256 7 from by decide]
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w123 hw123
    subst w123
    yul_run using henv
    yul_vars
    refine fun_fromBase_spec fun _ => ?_
    rw [one_one, fromBase_const t117 (by omega)]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w95 hw95
    subst w95
    yul_run using henv
    yul_vars
    rename_i w124 w125 hw124 _ hw125 _
    subst hw125 hw124
    refine checked_add_spec fun _ => ?_
    rw [one_one]
    have e : (14#256 + (BitVec.ofNat 256 i + ~~~0#256) / 5#256 * 5#256 + (BitVec.ofNat 256 i + ~~~0#256) % 5#256 : Word) =
        BitVec.ofNat 256 (14 + (i - 1) / 5 * 5 + (i - 1) % 5) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, t116, t117, n5, n14,
        BitVec.toNat_ofNat]
      omega
    rw [e]
    yul_run using henv
    yul_vars
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w96 hw96
    subst w96
    yul_run using henv
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hk2
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not] at hk3
    have ea : lookupAddr kind fs i = fs.getD 7 0 + const ((i - 1) % 5) := by
      rw [lookupAddr, ite_eq_right hk2, ite_eq_left hk3, ite_eq_right s0, ite_eq_left s1]
    have ev : lookupVal kind fs i = fs.getD (14 + (i - 1) / 5 * 5 + (i - 1) % 5) 0 := by
      rw [lookupVal, ite_eq_right hk2, ite_eq_left hk3]
    rw [ea, ev] at h
    exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rename_i hc _ _ _ _ _
    clear hc
    subst_vars
    rename_i hk2 hk3 hs0
    have t114 : ((BitVec.ofNat 256 i + ~~~0#256) : Word).toNat = i - 1 := by
      rw [BitVec.toNat_add, ti, show (~~~0#256 : Word).toNat = 115792089237316195423570985008687907853269984665640564039457584007913129639935 from rfl]
      omega
    have n5 : (5#256 : Word).toNat = 5 := rfl
    have n14 : (14#256 : Word).toNat = 14 := rfl
    have t116 : ((BitVec.ofNat 256 i + ~~~0#256) / 5#256 : Word).toNat = (i - 1) / 5 := by
      rw [BitVec.toNat_udiv, t114, n5]
    have t117 : ((BitVec.ofNat 256 i + ~~~0#256) % 5#256 : Word).toNat = (i - 1) % 5 := by
      rw [BitVec.toNat_umod, t114, n5]
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not] at hs0
    have s0 : (i - 1) / 5 = 0 := by
      have e := congrArg BitVec.toNat hs0
      rw [t116] at e
      exact e
    rw [show (6#256 &&& 255#256 : Word) = BitVec.ofNat 256 6 from by decide]
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w123 hw123
    subst w123
    yul_run using henv
    yul_vars
    refine fun_fromBase_spec fun _ => ?_
    rw [one_one, fromBase_const t117 (by omega)]
    yul_run using henv
    yul_vars
    refine usr_addLanes_spec ?_
    rw [one_one, addW_packed]
    intro w95 hw95
    subst w95
    yul_run using henv
    yul_vars
    rename_i w124 w125 hw124 _ hw125 _
    subst hw125 hw124
    refine checked_add_spec fun _ => ?_
    rw [one_one]
    have e : (14#256 + (BitVec.ofNat 256 i + ~~~0#256) / 5#256 * 5#256 + (BitVec.ofNat 256 i + ~~~0#256) % 5#256 : Word) =
        BitVec.ofNat 256 (14 + (i - 1) / 5 * 5 + (i - 1) % 5) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, t116, t117, n5, n14,
        BitVec.toNat_ofNat]
      omega
    rw [e]
    yul_run using henv
    yul_vars
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w96 hw96
    subst w96
    yul_run using henv
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hk2
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not] at hk3
    have ea : lookupAddr kind fs i = fs.getD 6 0 + const ((i - 1) % 5) := by
      rw [lookupAddr, ite_eq_right hk2, ite_eq_left hk3, ite_eq_left s0]
    have ev : lookupVal kind fs i = fs.getD (14 + (i - 1) / 5 * 5 + (i - 1) % 5) 0 := by
      rw [lookupVal, ite_eq_right hk2, ite_eq_left hk3]
    rw [ea, ev] at h
    exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rename_i hk2
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w95 hw95
    subst w95
    yul_run using henv
    yul_vars
    rename_i wq hwq _
    subst hwq
    rw [← BitVec.ofNat_add]
    refine index_dyn_spec fun hb => ?_
    rw [ofNat_toNat_lt (by omega), hfl] at hb
    rw [one_one, elemAddr, hF.at hb]
    intro _ w96 hw96
    subst w96
    yul_run using henv
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not] at hk2
    have ea : lookupAddr kind fs i = fs.getD i 0 := by rw [lookupAddr, ite_eq_left hk2]
    have ev : lookupVal kind fs i = fs.getD (i + 3) 0 := by rw [lookupVal, ite_eq_left hk2]
    rw [ea, ev] at h
    exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The fingerprint of the execution table's instruction lookup. -/
theorem lookup_instr (henv : env.self.funs = funs)
    {kind height point f c nums dens B p36 : Word} {fs bs : List EF}
    {x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 : Word}
    {K : Flow → List Word → Machine → Prop}
    (hF : Arr m f (fs.map packed)) (hB : m.load p36 = B) (hBA : Arr m B (bs.map packed))
    (h : ∀ (y129 y130 y131 y132 y133 : Word), K .next [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, p36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, packed (bs.getD 12 0 * fs.getD 0 0 + const 2 * bs.getD 15 0 + sum ((List.range 12).map fun k => bs.getD k 0 * fs.getD (8 + k) 0)), x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, y129, y130, y131, y132, y133] m) :
    SExecs R env lkB [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, p36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] m K := by
  have hfl : (m.load f).toNat = fs.length := by rw [hF.1, List.length_map]
  have hbl : (m.load B).toNat = bs.length := by rw [hBA.1, List.length_map]
  simp only [lkB, lkBody, noAt, loopAt, fun_fractions, List.getElem?_cons_succ, List.getElem?_cons_zero]
  yul_run using henv
  yul_vars
  rw [hB]
  refine memory_array_index_access_uint256_dyn_54312_spec fun hb => ?_
  rw [one_one]
  intro _
  rw [show m.load (B + 416#256) = _ from hBA.atc 12 hb]
  intro w129 hw129
  subst w129
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_47812_spec fun hb => ?_
  rw [one_one]
  intro _
  rw [show m.load (f + 32#256) = _ from hF.atc 0 hb]
  yul_run using henv
  yul_vars
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  intro w130 hw130
  subst w130
  yul_run using henv
  yul_vars
  rw [hB]
  refine memory_array_index_access_uint256_dyn_54313_spec fun hb => ?_
  rw [one_one]
  intro _
  rw [show m.load (B + 512#256) = _ from hBA.atc 15 hb]
  refine fun_mulBase_53359_spec ?_
  rw [one_one, show ∀ x : Word, scalarW 2 x = scalarW (natToF 2).val x from fun _ => rfl, scalarW_packed]
  yul_run using henv
  yul_vars
  refine usr_addLanes_spec ?_
  rw [one_one, addW_packed]
  intro w91 hw91
  subst w91
  yul_run using henv
  yul_vars
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (k : ℕ) (a : EF) (z132 z133 : Word),
    l = [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, p36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, packed a, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, packed (bs.getD 12 0), packed (bs.getD 12 0 * fs.getD 0 0), BitVec.ofNat 256 k, z132, z133] ∧ k ≤ 12 ∧
    a = bs.getD 12 0 * fs.getD 0 0 + const 2 * bs.getD 15 0 + sum ((List.range k).map fun k => bs.getD k 0 * fs.getD (8 + k) 0) ∧ m' = m) ?_ ?_
  · exact ⟨0, _, x132, x133, rfl, Nat.zero_le _, (add_zero _).symm, rfl⟩
  rintro l m1 ⟨k, a, z132, z133, rfl, hk, ha, rfl⟩
  have tk : (BitVec.ofNat 256 k : Word).toNat = k := ofNat_toNat_lt (by omega)
  yul_run using henv
  all_goals yul_vars
  · rename_i hex
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, tk,
      show (12#256 : Word).toNat = 12 from rfl] at hex
    have hk12 : k = 12 := by omega
    subst hk12 ha
    exact h _ _ _ _ _
  rename_i hlt _
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, tk,
    show (12#256 : Word).toNat = 12 from rfl] at hlt
  refine index_dyn_spec fun hb => ?_
  rw [tk, hbl] at hb
  rw [one_one, elemAddr, hBA.at hb]
  intro _ w132 hw132
  subst w132
  yul_run using henv
  yul_vars
  subst_vars
  rw [← BitVec.ofNat_add]
  refine index_dyn_spec fun hb2 => ?_
  rw [ofNat_toNat_lt (by omega), hfl] at hb2
  rw [one_one, elemAddr, hF.at hb2]
  intro _
  yul_run using henv
  yul_vars
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  yul_run using henv
  yul_vars
  refine usr_addLanes_spec ?_
  rw [one_one, addW_packed]
  intro w91 hw91
  subst w91
  yul_run using henv
  yul_vars
  rename_i wk hwk
  rw [← BitVec.ofNat_add] at hwk
  subst hwk
  refine fun _ => ⟨k + 1, _, _, _, rfl, by omega, ?_, trivial⟩
  rw [List.range_succ, List.map_append, List.map_singleton, sum_snoc, ← add_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- A memory lookup's fingerprint: `β₀ address + β₁ value + β₁₅`. -/
theorem lookup_mem (henv : env.self.funs = funs)
    {kind height point f c nums dens B p36 : Word} {fs bs : List EF} {i : ℕ}
    {x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x37 x38 x39 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 : Word}
    {K : Flow → List Word → Machine → Prop}
    (hF : Arr m f (fs.map packed)) (hB : m.load p36 = B) (hBA : Arr m B (bs.map packed))
    (hi1 : 1 ≤ i) (hi : i < 64)
    (h : ∀ (y95 y96 y97 y98 y99 y100 y101 y102 y103 y104 y105 y106 y107 y108 y109 y110 y111 y112 y113 y114 y115 y116 y117 y118 y119 y120 y121 y122 y123 y124 y125 y126 y127 y128 : Word), K .next [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, p36, x37, x38, x39, Evm.bool (decide (kind = 2#256)), x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, packed (bs.getD 0 0 * lookupAddr kind fs i + bs.getD 1 0 * lookupVal kind fs i + bs.getD 15 0), BitVec.ofNat 256 i, x93, x94, y95, y96, y97, y98, y99, y100, y101, y102, y103, y104, y105, y106, y107, y108, y109, y110, y111, y112, y113, y114, y115, y116, y117, y118, y119, y120, y121, y122, y123, y124, y125, y126, y127, y128, x129, x130, x131, x132, x133] m) :
    SExecs R env lkA [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, p36, x37, x38, x39, Evm.bool (decide (kind = 2#256)), x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, BitVec.ofNat 256 i, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] m K := by
  refine SExecs.split 3 ?_
  generalize hK1 : andThen R env (List.drop 3 lkA) K = K1
  simp only [lkA, lkBody, yesAt, loopAt, fun_fractions, List.getElem?_cons_succ, List.getElem?_cons_zero, List.take_succ_cons, List.take_zero]
  yul_run using henv
  yul_vars
  rename_i w95 h95 w96 h96 w97 h97
  subst h95 h96 h97 hK1
  rw [andThen_next]
  refine SExecs.split 1 ?_
  refine lookup_tree henv hF hi1 hi fun y98 y99 y100 y101 y102 y103 y104 y105 y106 y107 y108 y109 y110 y111 y112 y113 y114 y115 y116 y117 y118 y119 y120 y121 y122 y123 y124 y125 y126 => ?_
  rw [andThen_next]
  simp only [lkA, lkBody, yesAt, loopAt, fun_fractions, List.getElem?_cons_succ, List.getElem?_cons_zero, List.drop_succ_cons, List.drop_zero]
  yul_run using henv
  yul_vars
  rw [hB]
  refine memory_array_index_access_uint256_dyn_47812_spec fun hb => ?_
  rw [one_one]
  intro _
  rw [show m.load (B + 32#256) = _ from hBA.atc 0 hb]
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  intro w127 hw127
  subst w127
  yul_run using henv
  yul_vars
  rw [hB]
  refine memory_array_index_access_uint256_dyn_47813_spec fun hb => ?_
  rw [one_one]
  intro _
  rw [show m.load (B + 64#256) = _ from hBA.atc 1 hb]
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  yul_run using henv
  yul_vars
  refine usr_addLanes_spec ?_
  rw [one_one, addW_packed]
  intro w128 hw128
  subst w128
  yul_run using henv
  yul_vars
  rw [hB]
  refine memory_array_index_access_uint256_dyn_54313_spec fun hb => ?_
  rw [one_one]
  intro _
  rw [show m.load (B + 512#256) = _ from hBA.atc 15 hb]
  yul_run using henv
  yul_vars
  refine usr_addLanes_spec ?_
  rw [one_one, addW_packed]
  intro w91 hw91
  subst w91
  yul_run using henv
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

set_option maxRecDepth 8000 in
/-- The end of a turn: the lookup's denominator stored. -/
theorem lookup_store (henv : env.self.funs = funs)
    {kind height point f c nums dens : Word} {gamma fp : EF} {i : ℕ}
    {x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 : Word}
    {Q : Flow → List Word → Machine → Prop}
    (hg : m.load c = packed gamma)
    (h : Q .next [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, packed fp, BitVec.ofNat 256 i, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133]
      (m.store (dens + BitVec.ofNat 256 i <<< 5 + 32#256) (packed (gamma - fp)))) :
    SExecs R env (lkBody.drop 5) [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, packed fp, BitVec.ofNat 256 i, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] m Q := by
  simp only [lkBody, loopAt, fun_fractions, List.getElem?_cons_succ, List.getElem?_cons_zero, List.drop_succ_cons, List.drop_zero]
  yul_run using henv
  yul_vars
  rw [hg]
  refine usr_subLanes_spec ?_
  rw [one_one, subW_packed]
  yul_run using henv
  yul_vars
  refine index_dyn_spec fun _ => ?_
  rw [one_one]
  intro _
  yul_run using henv
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- A turn of the loop over a table's lookups: the numerator 1 and the denominator
`γ - lookupFp`, stored at the lookup's index. -/
theorem lookup_turn (henv : env.self.funs = funs)
    {kind height point f c nums dens B : Word} {fs bs : List EF} {gamma : EF} {i : ℕ}
    {x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x37 x38 x39 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 : Word}
    {Q : Flow → List Word → Machine → Prop}
    (hF2 : Arr (m.store (nums + BitVec.ofNat 256 i <<< 5 + 32#256) 26959946667150639794667015087019630673637144422540572481103610249216#256) f (fs.map packed))
    (hg2 : (m.store (nums + BitVec.ofNat 256 i <<< 5 + 32#256) 26959946667150639794667015087019630673637144422540572481103610249216#256).load c = packed gamma)
    (hB2 : (m.store (nums + BitVec.ofNat 256 i <<< 5 + 32#256) 26959946667150639794667015087019630673637144422540572481103610249216#256).load (c + 32#256) = B)
    (hBA2 : Arr (m.store (nums + BitVec.ofNat 256 i <<< 5 + 32#256) 26959946667150639794667015087019630673637144422540572481103610249216#256) B (bs.map packed)) (hi1 : 1 ≤ i) (hi : i < 64)
    (h : ∀ (y91 y93 y94 y95 y96 y97 y98 y99 y100 y101 y102 y103 y104 y105 y106 y107 y108 y109 y110 y111 y112 y113 y114 y115 y116 y117 y118 y119 y120 y121 y122 y123 y124 y125 y126 y127 y128 y129 y130 y131 y132 y133 : Word), Q .next [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, c + 32#256, x37, x38, x39, Evm.bool (decide (kind = 2#256)), x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, y91, BitVec.ofNat 256 i, y93, y94, y95, y96, y97, y98, y99, y100, y101, y102, y103, y104, y105, y106, y107, y108, y109, y110, y111, y112, y113, y114, y115, y116, y117, y118, y119, y120, y121, y122, y123, y124, y125, y126, y127, y128, y129, y130, y131, y132, y133]
      ((m.store (nums + BitVec.ofNat 256 i <<< 5 + 32#256) 26959946667150639794667015087019630673637144422540572481103610249216#256).store (dens + BitVec.ofNat 256 i <<< 5 + 32#256)
        (packed (gamma - lookupFp kind fs bs i)))) :
    SExecs R env lkBody [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, c + 32#256, x37, x38, x39, Evm.bool (decide (kind = 2#256)), x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, BitVec.ofNat 256 i, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] m Q := by
  refine SExecs.split 4 ?_
  generalize hK : andThen R env (List.drop 4 lkBody) Q = K
  simp only [lkBody, loopAt, fun_fractions, List.getElem?_cons_succ, List.getElem?_cons_zero, List.take_succ_cons, List.take_zero]
  yul_run using henv
  yul_vars
  refine index_dyn_spec fun _ => ?_
  rw [one_one]
  intro _
  yul_run using henv
  all_goals yul_vars
  · rename_i w93a w93 w94 h93a hk2 h93 h94
    subst h94 h93 h93a hK
    rw [andThen_next]
    refine SExecs.split 1 ?_
    refine SExecs.ite ?_
    yul_cond
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hc
      refine lookup_mem henv hF2 hB2 hBA2 hi1 hi fun y95 y96 y97 y98 y99 y100 y101 y102 y103 y104 y105 y106 y107 y108 y109 y110 y111 y112 y113 y114 y115 y116 y117 y118 y119 y120 y121 y122 y123 y124 y125 y126 y127 y128 => ?_
      rw [andThen_next]
      refine SExecs.nil ?_
      rw [andThen_next]
      refine lookup_store henv hg2 ?_
      have e : lookupFp kind fs bs i = bs.getD 0 0 * lookupAddr kind fs i + bs.getD 1 0 * lookupVal kind fs i + bs.getD 15 0 := by
        rw [lookupFp, ite_eq_right fun hh => hc (by rw [hh.2])]
      rw [← e]
      exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not,
        not_not] at hc
      rw [bool_ne_zero, decide_eq_true_iff] at hk2
      have hi1' : i = 1 := by
        have e := congrArg BitVec.toNat hc
        rw [ofNat_toNat_lt (by omega)] at e
        exact e
      refine lookup_instr henv hF2 hB2 hBA2 fun y129 y130 y131 y132 y133 => ?_
      rw [andThen_next]
      refine SExecs.nil ?_
      rw [andThen_next]
      refine lookup_store henv hg2 ?_
      have e : lookupFp kind fs bs i = bs.getD 12 0 * fs.getD 0 0 + const 2 * bs.getD 15 0 + sum ((List.range 12).map fun k => bs.getD k 0 * fs.getD (8 + k) 0) := by
        rw [lookupFp, ite_eq_left ⟨hk2, hi1'⟩]
      rw [← e]
      exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rename_i w93 w94 h93 hk2 h94
    subst h94 h93 hK
    rw [andThen_next]
    refine SExecs.split 1 ?_
    refine SExecs.ite ?_
    yul_cond
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rw [bool_eq_zero, decide_eq_false_iff_not] at hk2
      refine lookup_mem henv hF2 hB2 hBA2 hi1 hi fun y95 y96 y97 y98 y99 y100 y101 y102 y103 y104 y105 y106 y107 y108 y109 y110 y111 y112 y113 y114 y115 y116 y117 y118 y119 y120 y121 y122 y123 y124 y125 y126 y127 y128 => ?_
      rw [andThen_next]
      refine SExecs.nil ?_
      rw [andThen_next]
      refine lookup_store henv hg2 ?_
      have e : lookupFp kind fs bs i = bs.getD 0 0 * lookupAddr kind fs i + bs.getD 1 0 * lookupVal kind fs i + bs.getD 15 0 := by
        rw [lookupFp, ite_eq_right fun hh => hk2 hh.1]
      rw [← e]
      exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · rw [bool_eq_zero, decide_eq_false_iff_not] at hc
      exact absurd hk2 hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The end of `fractions`, for a table: the bus fraction, then a fraction for each lookup. -/
theorem fractions_tail (henv : env.self.funs = funs)
    {kind height point f c nums dens B n : Word} {fs bs : List EF} {gamma num0 fp0 : EF} {lo : ℕ}
    {x7 x8 x9 x10 x11 x12 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 y56 y57 y58 y59 y60 y61 y62 y63 y64 y65 y66 y67 y68 y69 y70 y71 y72 y73 y74 y75 y76 y77 y78 y79 y80 y81 y82 y83 y84 y85 y86 y87 y88 y89 y90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 : Word}
    {Q : Flow → List Word → Machine → Prop}
    (hn : n = if kind = 2#256 then 5#256 else if kind = 3#256 then 16#256 else 33#256)
    (hF : Arr m f (fs.map packed)) (hg : m.load c = packed gamma) (hB : m.load (c + 32#256) = B)
    (hBA : Arr m B (bs.map packed))
    (hN : Arr m nums (List.replicate n.toNat 0)) (hD : Arr m dens (List.replicate n.toNat 0))
    (hfb : f.toNat + 32 + 32 * fs.length ≤ lo) (hcb : c.toNat + 64 ≤ lo)
    (hbb : B.toNat + 32 + 32 * bs.length ≤ lo) (hnb : lo ≤ nums.toNat)
    (hdb : nums.toNat + 32 + 32 * n.toNat ≤ dens.toNat)
    (h : ∀ l' m', l'.getD 5 0 = nums → l'.getD 6 0 = dens →
      Arr m' nums (((List.range n.toNat).map fun i => if i = 0 then num0 else 1).map packed) →
      Arr m' dens (((List.range n.toNat).map fun i =>
        gamma - (if i = 0 then fp0 else lookupFp kind fs bs i)).map packed) →
      (∀ b, ¬(nums.toNat + 32 ≤ b ∧ b < nums.toNat + 32 + 32 * n.toNat) →
      ¬(dens.toNat + 32 ≤ b ∧ b < dens.toNat + 32 + 32 * n.toNat) → m'.byte b = m.byte b) →
      Q .next l' m') :
    SExecs R env (fun_fractions.body.drop 15) [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, n, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, c + 32#256, B, packed num0, packed fp0, Evm.bool (decide (kind = 2#256)), Evm.bool (decide (kind = 2#256)), y42, y43, y44, y45, y46, y47, y48, y49, y50, y51, y52, y53, y54, y55, y56, y57, y58, y59, y60, y61, y62, y63, y64, y65, y66, y67, y68, y69, y70, y71, y72, y73, y74, y75, y76, y77, y78, y79, y80, y81, y82, y83, y84, y85, y86, y87, y88, y89, y90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133] m Q := by
  have hnc : n.toNat = 5 ∨ n.toNat = 16 ∨ n.toNat = 33 := by
    rw [hn]
    by_cases h2 : kind = 2#256
    · rw [ite_eq_left h2]
      exact Or.inl rfl
    · rw [ite_eq_right h2]
      by_cases h3 : kind = 3#256
      · rw [ite_eq_left h3]
        exact Or.inr (Or.inl rfl)
      · rw [ite_eq_right h3]
        exact Or.inr (Or.inr rfl)
  have hNl : (m.load nums).toNat = n.toNat := by rw [hN.1, List.length_replicate]
  have hDl : (m.load dens).toNat = n.toNat := by rw [hD.1, List.length_replicate]
  have hNb := hN.2.1
  have hDb := hD.2.1
  rw [List.length_replicate] at hNb hDb
  have c32 := toNat_addLit (a := c) (k := 32) (by omega)
  refine SExecs.split 4 ?_
  generalize hK : andThen R env (List.drop 4 (List.drop 15 fun_fractions.body)) Q = K
  simp only [fun_fractions, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  yul_run using henv
  yul_vars
  rename_i w91 hw91
  subst hw91
  refine memory_array_index_access_uint256_dyn_47812_spec fun hb0 => ?_
  rw [one_one]
  intro _
  yul_run using henv
  yul_vars
  have tn0 := toNat_addLit (a := nums) (k := 32) (by omega)
  have td0 := toNat_addLit (a := dens) (k := 32) (by omega)
  rw [Machine.load_store_ne _ _ (by omega), hg]
  refine usr_subLanes_spec ?_
  rw [one_one, subW_packed]
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_47812_spec fun hd0 => ?_
  rw [one_one]
  intro _
  yul_run using henv
  yul_vars
  rename_i w92 hw92
  subst hw92 hK
  rw [andThen_next]
  have e0 : ∀ p : Word, p + BitVec.ofNat 256 0 <<< 5 + 32#256 = p + 32#256 := fun p => by
    rw [elemAddr]
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (i : ℕ) (z91 z93 z94 z95 z96 z97 z98 z99 z100 z101 z102 z103 z104 z105 z106 z107 z108 z109 z110 z111 z112 z113 z114 z115 z116 z117 z118 z119 z120 z121 z122 z123 z124 z125 z126 z127 z128 z129 z130 z131 z132 z133 : Word),
    l = [kind, height, point, f, c, nums, dens, x7, x8, x9, x10, x11, x12, x13, n, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, c + 32#256, B, packed num0, packed fp0, Evm.bool (decide (kind = 2#256)), Evm.bool (decide (kind = 2#256)), y42, y43, y44, y45, y46, y47, y48, y49, y50, y51, y52, y53, y54, y55, y56, y57, y58, y59, y60, y61, y62, y63, y64, y65, y66, y67, y68, y69, y70, y71, y72, y73, y74, y75, y76, y77, y78, y79, y80, y81, y82, y83, y84, y85, y86, y87, y88, y89, y90, z91, BitVec.ofNat 256 i, z93, z94, z95, z96, z97, z98, z99, z100, z101, z102, z103, z104, z105, z106, z107, z108, z109, z110, z111, z112, z113, z114, z115, z116, z117, z118, z119, z120, z121, z122, z123, z124, z125, z126, z127, z128, z129, z130, z131, z132, z133] ∧ 1 ≤ i ∧ i ≤ n.toNat ∧
    (∀ b, ¬(nums.toNat + 32 ≤ b ∧ b < nums.toNat + 32 + 32 * n.toNat) →
      ¬(dens.toNat + 32 ≤ b ∧ b < dens.toNat + 32 + 32 * n.toNat) → m'.byte b = m.byte b) ∧
    ∀ k, k < i →
      m'.load (nums + BitVec.ofNat 256 k <<< 5 + 32#256) = packed (if k = 0 then num0 else 1) ∧
      m'.load (dens + BitVec.ofNat 256 k <<< 5 + 32#256) =
        packed (gamma - (if k = 0 then fp0 else lookupFp kind fs bs k))) ?_ ?_
  · refine ⟨1, _, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133, rfl, Nat.le_refl _, by omega, fun b b1 b2 => ?_, fun k hk => ?_⟩
    · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [e0, e0]
      refine ⟨?_, ?_⟩
      · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
        rfl
      · rw [Machine.load_store]
        rfl
  rintro l m1 ⟨i, z91, z93, z94, z95, z96, z97, z98, z99, z100, z101, z102, z103, z104, z105, z106, z107, z108, z109, z110, z111, z112, z113, z114, z115, z116, z117, z118, z119, z120, z121, z122, z123, z124, z125, z126, z127, z128, z129, z130, z131, z132, z133, rfl, hi1, hin, hfr, hdone⟩
  have ti : (BitVec.ofNat 256 i : Word).toNat = i := ofNat_toNat_lt (by omega)
  yul_cond
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ti] at hc
    have hie : i = n.toNat := by omega
    have hNl1 : (m1.load nums).toNat = n.toNat := by
      rw [load_kept fun b b1 b2 => hfr b (by omega) (by omega)]
      exact hNl
    have hDl1 : (m1.load dens).toNat = n.toNat := by
      rw [load_kept fun b b1 b2 => hfr b (by omega) (by omega)]
      exact hDl
    rw [andThen_next]
    refine SExecs.nil ?_
    refine h _ m1 rfl rfl ⟨?_, ?_, fun k hk => ?_⟩ ⟨?_, ?_, fun k hk => ?_⟩ hfr
    · rw [List.length_map, List.length_map, List.length_range]
      exact hNl1
    · rw [List.length_map, List.length_map, List.length_range]
      exact hNb
    · rw [List.length_map, List.length_map, List.length_range] at hk
      rw [getD_range_map _ hk]
      exact (hdone k (by omega)).1
    · rw [List.length_map, List.length_map, List.length_range]
      exact hDl1
    · rw [List.length_map, List.length_map, List.length_range]
      exact hDb
    · rw [List.length_map, List.length_map, List.length_range] at hk
      rw [getD_range_map _ hk]
      exact (hdone k (by omega)).2
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ti] at hc
  have tn := elem_toNat (p := nums) (j := i) (by omega)
  have td := elem_toNat (p := dens) (j := i) (by omega)
  have k2 : ∀ b, ¬(nums.toNat + 32 ≤ b ∧ b < nums.toNat + 32 + 32 * n.toNat) →
      ¬(dens.toNat + 32 ≤ b ∧ b < dens.toNat + 32 + 32 * n.toNat) →
      (m1.store (nums + BitVec.ofNat 256 i <<< 5 + 32#256) 26959946667150639794667015087019630673637144422540572481103610249216#256).byte b = m.byte b :=
    fun b b1 b2 => by
      rw [Machine.byte_store_ne _ _ (by omega)]
      exact hfr b b1 b2
  have hF2 := Arr.same hF fun b b1 b2 =>
    (k2 b (by rw [List.length_map] at b2; omega) (by rw [List.length_map] at b2; omega))
  have hBA2 := Arr.same hBA fun b b1 b2 =>
    (k2 b (by rw [List.length_map] at b2; omega) (by rw [List.length_map] at b2; omega))
  have hg2 := (load_kept fun b b1 b2 => k2 b (by omega) (by omega)).trans hg
  have hB2 := (load_kept fun b b1 b2 => k2 b (by omega) (by omega)).trans hB
  refine lookup_turn henv hF2 hg2 hB2 hBA2 hi1 (by omega) fun y91 y93 y94 y95 y96 y97 y98 y99 y100 y101 y102 y103 y104 y105 y106 y107 y108 y109 y110 y111 y112 y113 y114 y115 y116 y117 y118 y119 y120 y121 y122 y123 y124 y125 y126 y127 y128 y129 y130 y131 y132 y133 => ?_
  rw [turnEnd_next]
  yul_run using henv
  yul_vars
  rename_i wk hwk
  rw [← BitVec.ofNat_add] at hwk
  subst hwk
  refine fun _ => ⟨i + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, by omega, by omega, fun b b1 b2 => ?_,
    fun k hk => ?_⟩
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact k2 b b1 b2
  · by_cases hki : k = i
    · subst hki
      refine ⟨?_, ?_⟩
      · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store,
          ite_eq_right (show ¬k = 0 by omega)]
        exact packed_one.symm
      · rw [Machine.load_store, ite_eq_right (show ¬k = 0 by omega)]
    · have tnk := elem_toNat (p := nums) (j := k) (by omega)
      have tdk := elem_toNat (p := dens) (j := k) (by omega)
      obtain ⟨d1, d2⟩ := hdone k (by omega)
      refine ⟨?_, ?_⟩
      · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
        exact d1
      · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
        exact d2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- `fractions` of a table: the bus fraction, as the contract writes it (`busNum`, `busFp`), then
a fraction of numerator 1 for each lookup (`lookupFp`), in two new arrays. -/
theorem fun_fractions_high_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {kind height point f c B : Word} {fs bs : List EF} {gamma : EF}
    {Q : List Word → Machine → Prop} (hk : ¬kind < 2#256)
    (hF : Arr m f (fs.map packed)) (hg : m.load c = packed gamma) (hB : m.load (c + 32#256) = B)
    (hBA : Arr m B (bs.map packed)) (hbl : 16 ≤ bs.length)
    (hfb : 96 ≤ f.toNat ∧ f.toNat + 32 + 32 * fs.length ≤ free m)
    (hcb : 96 ≤ c.toNat ∧ c.toNat + 64 ≤ free m)
    (hbb : 96 ≤ B.toNat ∧ B.toNat + 32 + 32 * bs.length ≤ free m)
    (h : ∀ (m' : Machine) (nums dens n : Word),
      n = (if kind = 2#256 then 5#256 else if kind = 3#256 then 16#256 else 33#256) →
      Arr m' nums (((List.range n.toNat).map fun i =>
        if i = 0 then busNum kind fs else 1).map packed) →
      Arr m' dens (((List.range n.toNat).map fun i =>
        gamma - (if i = 0 then busFp kind fs bs else lookupFp kind fs bs i)).map packed) →
      nums.toNat = free m → dens.toNat = free m + 32 + 32 * n.toNat →
      free m + 64 + 64 * n.toNat ≤ free m' → free m' ≤ free m + 160 + 64 * n.toNat →
      (∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → m'.byte b = m.byte b) → Q [nums, dens] m') :
    SCall R env fun_fractions [kind, height, point, f, c] m Q := by
  refine SCall.intro ?_
  rw [← List.take_append_drop 7 fun_fractions.body]
  refine SExecs.append _ ?_
  refine fractions_pre henv hcd hf fun n m1 m2 x8 x9 x10 x11 x12 x13 hn hF1 hF2 hlt1 hlt2 => ?_
  rw [ite_eq_right hk] at hn
  rw [andThen_next]
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hfm1 : free m1 = (m1.load 64#256).toNat := rfl
  have f1 := hF1.free
  have f2 := hF2.free
  have k12 : ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → m2.byte b = m.byte b := fun b b1 b2 =>
    (hF2.kept b (by omega) b2).trans (hF1.kept b b1 b2)
  have c32 := toNat_addLit (a := c) (k := 32) (by omega)
  have n64 : (64#256 : Word).toNat = 64 := rfl
  refine SExecs.split 1 ?_
  refine SExecs.ite ?_
  yul_cond
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · rw [bool_ne_zero, decide_eq_true_iff] at hc
    exact absurd hc hk
  refine SExecs.nil ?_
  rw [andThen_next]
  refine SExecs.nil ?_
  rw [andThen_next]
  refine SExecs.split 7 ?_
  have hF' : Arr m2 f (fs.map packed) :=
    Arr.same hF fun b b1 b2 => k12 b (by rw [List.length_map] at b2; omega) (by omega)
  have hBA' : Arr m2 B (bs.map packed) :=
    Arr.same hBA fun b b1 b2 => k12 b (by rw [List.length_map] at b2; omega) (by omega)
  have hg' : m2.load c = packed gamma :=
    (load_kept fun b b1 b2 => k12 b (by omega) (by omega)).trans hg
  have hB' : m2.load (c + 32#256) = B :=
    (load_kept fun b b1 b2 => k12 b (by omega) (by omega)).trans hB
  have hN' : Arr m2 (m.load 64#256) (List.replicate n.toNat 0) :=
    Arr.same (hF1.arr (by omega)) fun b b1 b2 =>
      hF2.kept b (by rw [List.length_replicate] at b2; omega) (by omega)
  have hD' : Arr m2 (m1.load 64#256) (List.replicate n.toNat 0) := hF2.arr (by omega)
  refine fractions_bus henv hF' hB' hBA' hbl (by omega) hfb.1 hcb.1 hbb.1 (by omega) (by omega)
    (by omega) fun m3 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 y56 y57 y58 y59 y60 y61 y62 y63 y64 y65 y66 y67 y68 y69 y70 y71 y72 y73 y74 y75 y76 y77 y78 y79 y80 y81 y82 y83 y84 y85 y86 y87 y88 y89 y90 k3 f3 f3' => ?_
  rw [andThen_next]
  have k23 : ∀ b, b < free m2 → ¬(64 ≤ b ∧ b < 96) → m3.byte b = m2.byte b := k3
  refine fractions_tail henv (lo := free m) hn
    (Arr.same hF' fun b b1 b2 => k23 b (by rw [List.length_map] at b2; omega) (by omega))
    ((load_kept fun b b1 b2 => k23 b (by omega) (by omega)).trans hg')
    ((load_kept fun b b1 b2 => k23 b (by omega) (by omega)).trans hB')
    (Arr.same hBA' fun b b1 b2 => k23 b (by rw [List.length_map] at b2; omega) (by omega))
    (Arr.same hN' fun b b1 b2 => k23 b (by rw [List.length_replicate] at b2; omega) (by omega))
    (Arr.same hD' fun b b1 b2 => k23 b (by rw [List.length_replicate] at b2; omega) (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) fun l' m' e5 e6 hNf hDf hfr => ?_
  show Q [l'.getD 5 0, l'.getD 6 0] m'
  rw [e5, e6]
  have ff : free m' = free m3 := congrArg BitVec.toNat (load_kept fun b b1 b2 =>
    hfr b (by omega) (by omega))
  refine h m' _ _ n hn hNf hDf rfl (by omega) (by omega) (by omega) fun b b1 b2 => ?_
  rw [hfr b (by omega) (by omega), k23 b (by omega) b2]
  exact k12 b b1 b2

end ZkEvm
