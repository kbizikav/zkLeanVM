module

public import ZkEvm.Reader

@[expose] public section

/-!
# The contracts' small helpers

What the compiler writes around every array and every sum: the place of an element with its bound
checked, the checked difference, product, successor and predecessor, and the free memory pointer
moved past what is taken. Each either reverts or does what its name says.

The numbered names are the compiler's: one copy of a helper per constant it was specialised to.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The free memory pointer moved 96 bytes past a place. -/
theorem finalize_allocation_47807_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 96#256).toNat = p.toNat + 96 → p.toNat + 96 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 96#256))) :
    SCall R env finalize_allocation_47807 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_47807, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  have e : (p + 96#256).toNat = p.toNat + 96 := by
    have := p.isLt
    rw [BitVec.toNat_add, show (96#256 : Word).toNat = 96 from rfl] at z2 ⊢
    omega
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  exact h e (by omega)

/-- The free memory pointer moved 160 bytes past a place. -/
theorem finalize_allocation_47808_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 160#256).toNat = p.toNat + 160 → p.toNat + 160 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 160#256))) :
    SCall R env finalize_allocation_47808 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_47808, Nat.reduceSub, List.reduceReplicate,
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
theorem finalize_allocation_47809_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 288#256).toNat = p.toNat + 288 → p.toNat + 288 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 288#256))) :
    SCall R env finalize_allocation_47809 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_47809, Nat.reduceSub, List.reduceReplicate,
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
theorem finalize_allocation_47814_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 128#256).toNat = p.toNat + 128 → p.toNat + 128 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 128#256))) :
    SCall R env finalize_allocation_47814 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_47814, Nat.reduceSub, List.reduceReplicate,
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

/-- The free memory pointer moved 64 bytes past a place. -/
theorem finalize_allocation_47816_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 64#256).toNat = p.toNat + 64 → p.toNat + 64 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 64#256))) :
    SCall R env finalize_allocation_47816 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_47816, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  have e : (p + 64#256).toNat = p.toNat + 64 := by
    have := p.isLt
    rw [BitVec.toNat_add, show (64#256 : Word).toNat = 64 from rfl] at z2 ⊢
    omega
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  exact h e (by omega)

/-- The free memory pointer moved 256 bytes past a place. -/
theorem finalize_allocation_47819_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 256#256).toNat = p.toNat + 256 → p.toNat + 256 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 256#256))) :
    SCall R env finalize_allocation_47819 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_47819, Nat.reduceSub, List.reduceReplicate,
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

/-- The place of an element of an array of 3, its index below 3. -/
theorem memory_array_index_access_array_uint256_spec {p i : Word} {Q : List Word → Machine → Prop}
    (h : i.toNat < 3 → Q [p + i <<< 5] m) :
    SCall R env memory_array_index_access_array_uint256 [p, i] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_array_uint256, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 1 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_47813_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 1 < (m.load p).toNat → Q [p + 64#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_47813 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_47813, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 2 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_47839_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 2 < (m.load p).toNat → Q [p + 96#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_47839 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_47839, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of an element of an array of 5, its index below 5. -/
theorem memory_array_index_access_array_uint256_memory_ptr_spec {p i : Word} {Q : List Word → Machine → Prop}
    (h : i.toNat < 5 → Q [p + i <<< 5] m) :
    SCall R env memory_array_index_access_array_uint256_memory_ptr [p, i] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_array_uint256_memory_ptr, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 9 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53358_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 9 < (m.load p).toNat → Q [p + 320#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53358 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53358, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 4 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53360_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 4 < (m.load p).toNat → Q [p + 160#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53360 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53360, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 5 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53362_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 5 < (m.load p).toNat → Q [p + 192#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53362 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53362, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 6 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53365_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 6 < (m.load p).toNat → Q [p + 224#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53365 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53365, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 8 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53369_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 8 < (m.load p).toNat → Q [p + 288#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53369 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53369, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 3 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53375_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 3 < (m.load p).toNat → Q [p + 128#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53375 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53375, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 7 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53391_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 7 < (m.load p).toNat → Q [p + 256#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53391 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53391, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 13 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53428_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 13 < (m.load p).toNat → Q [p + 448#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53428 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53428, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 18 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53483_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 18 < (m.load p).toNat → Q [p + 608#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53483 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53483, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 16 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53491_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 16 < (m.load p).toNat → Q [p + 544#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53491 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53491, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 17 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53492_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 17 < (m.load p).toNat → Q [p + 576#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53492 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53492, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 19 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_53493_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 19 < (m.load p).toNat → Q [p + 640#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_53493 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_53493, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 12 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_54312_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 12 < (m.load p).toNat → Q [p + 416#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_54312 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_54312, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of element 15 of a dynamic array that has it. -/
theorem memory_array_index_access_uint256_dyn_54313_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : 15 < (m.load p).toNat → Q [p + 512#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_54313 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_54313, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of an element of an array of 16, its index below 16. -/
theorem memory_array_index_access_uint256_memory_ptr_spec {p i : Word} {Q : List Word → Machine → Prop}
    (h : i.toNat < 16 → Q [p + i <<< 5] m) :
    SCall R env memory_array_index_access_uint256_memory_ptr [p, i] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_memory_ptr, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of an element of an array of 9, its index below 9. -/
theorem memory_array_index_access_array_uint256_b_spec {p i : Word} {Q : List Word → Machine → Prop}
    (h : i.toNat < 9 → Q [p + i <<< 5] m) :
    SCall R env memory_array_index_access_array_uint256_b [p, i] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_array_uint256_b, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The place of the first element of a dynamic array that is not empty. -/
theorem memory_array_index_access_uint256_dyn_47812_spec {p : Word}
    {Q : List Word → Machine → Prop} (h : 0 < (m.load p).toNat → Q [p + 32#256] m) :
    SCall R env memory_array_index_access_uint256_dyn_47812 [p] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256_dyn_47812, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not] at hz
  exact h (Nat.pos_of_ne_zero fun e => hz (BitVec.eq_of_toNat_eq e))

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

/-- Sixty-four bytes taken at the free memory pointer. -/
theorem allocate_memory_53352_spec {Q : List Word → Machine → Prop}
    (h : (m.load 64#256 + 64#256).toNat = free m + 64 → free m + 64 < 2 ^ 64 →
      Q [m.load 64#256] (m.store 64#256 (m.load 64#256 + 64#256))) :
    SCall R env allocate_memory_53352 [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_memory_53352, Nat.reduceSub, List.reduceReplicate, List.nil_append]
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

/-- Memory taken at the free memory pointer, its size rounded up to whole words. -/
theorem allocate_memory_spec {size : Word} {Q : List Word → Machine → Prop}
    (h : (m.load 64#256 + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat ≤ 18446744073709551615 →
      free m ≤ (m.load 64#256 + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat →
      Q [m.load 64#256] (m.store 64#256 (m.load 64#256 + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)))) :
    SCall R env allocate_memory [size] m Q := by
  refine SCall.intro ?_
  simp only [allocate_memory, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  exact h z1 z2

end ZkEvm
