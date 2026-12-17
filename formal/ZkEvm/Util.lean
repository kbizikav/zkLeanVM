module

public import ZkEvm.Array

@[expose] public section

/-!
# The contracts' small helpers

The numbered names identify compiler specializations of allocation and array
access. The arithmetic rules relate the overflow checks to operations on natural
numbers. The inlined checks in the constraint verifier are covered in `Air`.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The free memory pointer moved 160 bytes past a place. -/
theorem finalize_allocation_44529_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 160#256).toNat = p.toNat + 160 → p.toNat + 160 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 160#256))) :
    SCall R env finalize_allocation_44529 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_44529, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  have e : (p + 160#256).toNat = p.toNat + 160 := by
    have := p.isLt
    rw [BitVec.toNat_add, show (160#256 : Word).toNat = 160 from rfl] at z2 ⊢
    omega
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  exact h e (by omega)

/-- The free memory pointer moved 288 bytes past a place. -/
theorem finalize_allocation_44530_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 288#256).toNat = p.toNat + 288 → p.toNat + 288 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 288#256))) :
    SCall R env finalize_allocation_44530 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_44530, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  have e : (p + 288#256).toNat = p.toNat + 288 := by
    have := p.isLt
    rw [BitVec.toNat_add, show (288#256 : Word).toNat = 288 from rfl] at z2 ⊢
    omega
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  exact h e (by omega)

/-- The free memory pointer moved 128 bytes past a place. -/
theorem finalize_allocation_44535_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 128#256).toNat = p.toNat + 128 → p.toNat + 128 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 128#256))) :
    SCall R env finalize_allocation_44535 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_44535, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  have e : (p + 128#256).toNat = p.toNat + 128 := by
    have := p.isLt
    rw [BitVec.toNat_add, show (128#256 : Word).toNat = 128 from rfl] at z2 ⊢
    omega
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  exact h e (by omega)

/-- The free memory pointer moved 256 bytes past a place. -/
theorem finalize_allocation_44538_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 256#256).toNat = p.toNat + 256 → p.toNat + 256 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 256#256))) :
    SCall R env finalize_allocation_44538 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_44538, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  have e : (p + 256#256).toNat = p.toNat + 256 := by
    have := p.isLt
    rw [BitVec.toNat_add, show (256#256 : Word).toNat = 256 from rfl] at z2 ⊢
    omega
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  exact h e (by omega)

/-- 288 bytes taken at the free memory pointer. -/
theorem allocate_memory_37063_spec {Q : List Word → Machine → Prop}
    (h : (m.load 64#256 + 288#256).toNat = free m + 288 → free m + 288 < 2 ^ 64 →
      Q [m.load 64#256] (m.store 64#256 (m.load 64#256 + 288#256))) :
    SCall R env allocate_memory_37063 [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_memory_37063, Nat.reduceSub, List.reduceReplicate, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  have e : (m.load 64#256 + 288#256).toNat = free m + 288 := by
    have := (m.load 64#256).isLt
    rw [BitVec.toNat_add, show (288#256 : Word).toNat = 288 from rfl] at z2 ⊢
    rw [free]
    omega
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  exact h e (by omega)

/-- Sixty-four bytes taken at the free memory pointer. -/
theorem allocate_memory_37153_spec {Q : List Word → Machine → Prop}
    (h : (m.load 64#256 + 64#256).toNat = free m + 64 → free m + 64 < 2 ^ 64 →
      Q [m.load 64#256] (m.store 64#256 (m.load 64#256 + 64#256))) :
    SCall R env allocate_memory_37153 [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_memory_37153, Nat.reduceSub, List.reduceReplicate, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  have e : (m.load 64#256 + 64#256).toNat = free m + 64 := by
    have := (m.load 64#256).isLt
    rw [BitVec.toNat_add, show (64#256 : Word).toNat = 64 from rfl] at z2 ⊢
    rw [free]
    omega
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  exact h e (by omega)

/-! ## Array indices and bounds -/

/-- The place of an element of an array of 3, its index below 3. -/
theorem memory_array_index_access_array_struct_Statement_dyn_spec {p i : Word} {Q : List Word → Machine → Prop}
    (h : i.toNat < 3 → Q [p + i <<< 5] m) :
    SCall R env memory_array_index_access_array_struct_Statement_dyn [p, i] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_array_struct_Statement_dyn, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of an element of an array of 5, its index below 5. -/
theorem memory_array_index_access_uint256_spec {p i : Word} {Q : List Word → Machine → Prop}
    (h : i.toNat < 5 → Q [p + i <<< 5] m) :
    SCall R env memory_array_index_access_uint256 [p, i] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of the first element of a dynamic array that is not empty. -/
theorem memory_array_index_access_struct_Statement_dyn_44558_spec {p : Word}
    {Q : List Word → Machine → Prop} (h : 0 < (m.load p).toNat → Q [p + 32#256] m) :
    SCall R env memory_array_index_access_struct_Statement_dyn_44558 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_struct_Statement_dyn_44558, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not] at hz
  exact h (Nat.pos_of_ne_zero fun e => hz (BitVec.eq_of_toNat_eq e))

/-- The place of element 1 of a dynamic array that has it. -/
theorem memory_array_index_access_struct_Statement_dyn_44560_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 1 < (m.load p).toNat → Q [p + 64#256] m) :
    SCall R env memory_array_index_access_struct_Statement_dyn_44560 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_struct_Statement_dyn_44560, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 2 of a dynamic array that has it. -/
theorem memory_array_index_access_struct_Statement_dyn_44570_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 2 < (m.load p).toNat → Q [p + 96#256] m) :
    SCall R env memory_array_index_access_struct_Statement_dyn_44570 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_struct_Statement_dyn_44570, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 3 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_dyn_40836_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 3 < (m.load p).toNat → Q [p + 128#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_dyn_40836 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_dyn_40836, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 4 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_dyn_40837_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 4 < (m.load p).toNat → Q [p + 160#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_dyn_40837 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_dyn_40837, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- A fixed index passed to the compiler's generic dynamic-array accessor, including those
for which solc no longer emits a separate specialization. -/
theorem index_const_spec {p : Word} {i : ℕ} {Q : List Word → Machine → Prop} (hi : i < 2 ^ 256)
    (h : i < (m.load p).toNat → Q [p + BitVec.ofNat 256 (32 * (i + 1))] m) :
    SCall R env memory_array_index_access_struct_Statement_dyn [p, BitVec.ofNat 256 i] m Q := by
  refine index_dyn_spec fun hlt => ?_
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at hlt
  rw [show p + BitVec.ofNat 256 i <<< 5 + 32#256 = p + BitVec.ofNat 256 (32 * (i + 1)) from by
    bv_omega]
  exact h hlt

/-- A run past a hoisted bounds check has met that check. -/
theorem fun_inBounds_spec {ok : Word} {Q : List Word → Machine → Prop}
    (h : ok ≠ 0 → Q [] m) : SCall R env fun_inBounds [ok] m Q := by
  refine SCall.intro ?_
  simp only [fun_inBounds, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not] at hz
  exact h hz

/-! ## Checked arithmetic -/

theorem toNat_add_of_noOverflow {a b : Word} (h : Evm.bool (decide (a + b < a)) = 0) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt, BitVec.toNat_add] at h
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_add]
  omega

/-- A sum that does not overflow. -/
theorem checked_add_spec {a b : Word} {Q : List Word → Machine → Prop}
    (h : (a + b).toNat = a.toNat + b.toNat → Q [a + b] m) :
    SCall R env checked_add_uint256 [a, b] m Q := by
  refine SCall.intro ?_
  simp only [checked_add_uint256, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  exact h (toNat_add_of_noOverflow hz)

/-- A difference that does not go below zero. -/
theorem checked_sub_spec {a b : Word} {Q : List Word → Machine → Prop}
    (h : b.toNat ≤ a.toNat → Q [a - b] m) : SCall R env checked_sub_uint256 [a, b] m Q := by
  refine SCall.intro ?_
  simp only [checked_sub_uint256, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt, BitVec.toNat_sub] at hz
  have ha := a.isLt
  have hb := b.isLt
  refine h ?_
  by_contra hlt
  rw [Nat.mod_eq_of_lt (by omega)] at hz
  omega

/-- A number raised by one, not past the last word. -/
theorem increment_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : (x + 1#256).toNat = x.toNat + 1 → Q [x + 1#256] m) :
    SCall R env increment_uint256 [x] m Q := by
  refine SCall.intro ?_
  simp only [increment_uint256, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not] at hz
  have hx := x.isLt
  have e : (~~~0#256 : Word).toNat = 2 ^ 256 - 1 := by decide
  have hne : x.toNat ≠ 2 ^ 256 - 1 := fun c => hz (BitVec.eq_of_toNat_eq (by rw [c, e]))
  exact h (by rw [BitVec.toNat_add, show (1#256 : Word).toNat = 1 from rfl]; omega)

/-- A number that is not zero, lowered by one. -/
theorem decrement_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : x ≠ 0 → Q [x + ~~~0#256] m) : SCall R env decrement_uint256 [x] m Q := by
  refine SCall.intro ?_
  simp only [decrement_uint256, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not] at hz
  exact h hz

/-- A product that does not overflow. -/
theorem checked_mul_spec {a b : Word} {Q : List Word → Machine → Prop}
    (h : (a * b).toNat = a.toNat * b.toNat → Q [a * b] m) :
    SCall R env checked_mul_uint256 [a, b] m Q := by
  refine SCall.intro ?_
  simp only [checked_mul_uint256, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not] at hz
  have hor : a = 0 ∨ b = (if a = 0 then 0 else a * b / a) := by
    by_contra hn
    rw [not_or] at hn
    exact hz (BitVec.or_eq_zero_iff.mpr ⟨bool_eq_zero.mpr (decide_eq_false hn.1),
      bool_eq_zero.mpr (decide_eq_false hn.2)⟩)
  refine h ?_
  by_cases ha : a = 0
  · subst ha
    simp
  rcases hor with h0 | hb
  · exact absurd h0 ha
  simp only [ha, ↓reduceIte] at hb
  have ha0 : 0 < a.toNat := Nat.pos_of_ne_zero fun e => ha (BitVec.eq_of_toNat_eq e)
  have hb' := congrArg BitVec.toNat hb
  rw [BitVec.toNat_udiv, BitVec.toNat_mul] at hb'
  rw [BitVec.toNat_mul]
  by_contra hne
  have hge : 2 ^ 256 ≤ a.toNat * b.toNat := by
    by_contra hlt
    exact hne (Nat.mod_eq_of_lt (by omega))
  have h1 : a.toNat * b.toNat % 2 ^ 256 ≤ a.toNat * b.toNat - 2 ^ 256 := by
    rw [Nat.mod_eq_sub_mod hge]
    exact Nat.mod_le _ _
  have h2 : (a.toNat * b.toNat - 2 ^ 256) / a.toNat < b.toNat := by
    rw [Nat.div_lt_iff_lt_mul ha0, Nat.mul_comm b.toNat]
    omega
  have h3 := Nat.div_le_div_right (c := a.toNat) h1
  omega

/-! ## Word offsets and loop counters -/

theorem ptr_succ (a : Word) (j : ℕ) :
    a + BitVec.ofNat 256 (32 * j) + 32#256 = a + BitVec.ofNat 256 (32 * (j + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

theorem pred_toNat {r : Word} (h : r ≠ 0) : (r + ~~~0#256).toNat = r.toNat - 1 := by
  have h0 : r.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  have e : (~~~0#256 : Word).toNat = 2 ^ 256 - 1 := by decide
  have := r.isLt
  rw [BitVec.toNat_add, e]
  omega

theorem ofNat_succ (i : ℕ) : BitVec.ofNat 256 i + 1#256 = BitVec.ofNat 256 (i + 1) :=
  (BitVec.ofNat_add _ _).symm

/-- The entire 16-word input must fit before using natural addresses for its lanes. -/
theorem wordIndex16_toNat {src : Word} {i : ℕ} (h : src.toNat + 512 < 2 ^ 256) (hi : i < 16) :
    (src + BitVec.ofNat 256 i <<< 5).toNat = src.toNat + 32 * i := by
  have e : (BitVec.ofNat 256 i <<< 5).toNat = 32 * i := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_add, e]
  omega

end ZkEvm
