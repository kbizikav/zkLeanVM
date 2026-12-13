module

public import ZkEvm.Alloc

@[expose] public section

/-!
# The fractions of a section

`fractions` gives the numerators and the denominators of a section's LogUp fractions at a row,
from the evaluations the proof gives. Its start (`fractions_pre`) makes the two arrays. For the
memory and the bytecode (`fun_fractions_low_spec`) they are the 8 cells of the row, each looked up
at the row's index (`mleOfIndex`) shifted by the cell's slice, as the Lean verifier's
`Section.fractions` writes them. The tables' kinds are not here yet.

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

end ZkEvm
