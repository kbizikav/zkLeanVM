module

public import ZkEvm.Parts

@[expose] public section

/-!
# New structs

Solidity's `T memory x;` takes the struct's words at the free memory pointer and writes each
field's zero: `0` for a number, the empty array at 96 for a dynamic array. One lemma for each
struct whose fields are all of these two kinds.
-/

namespace ZkEvm

open ZkLeanVM.Evm

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- A new `Cache`: its fields as Solidity zeroes them. -/
theorem allocate_Cache_spec (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', m'.load (m.load 64#256) = 0#256 →
      m'.load (m.load 64#256 + 32#256) = 96#256 →
      free m' = free m + 64 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_struct_struct_Cache [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_struct_struct_Cache, Nat.reduceSub,
    List.reduceReplicate, List.nil_append]
  yul_run using henv
  yul_vars
  refine finalize_allocation_44534_spec fun h1 h2 => ?_
  yul_run
  yul_vars
  rename_i _ p hp w hw _ _
  subst hw hp
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have hfree : free (((m.store (64#256) (m.load 64#256 + 64#256)).store (m.load 64#256) 0#256).store (m.load 64#256 + 32#256) 96#256) = free m + 64 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store, h1, hfm]
  refine h _ ?_ (Machine.load_store _ _ _) hfree (by rw [hfree]; omega)
    fun i hi hn => ?_
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

/-- A new `Constraints`: its fields as Solidity zeroes them. -/
theorem allocate_Constraints_spec (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', m'.load (m.load 64#256) = 0#256 →
      m'.load (m.load 64#256 + 32#256) = 96#256 →
      m'.load (m.load 64#256 + 64#256) = 96#256 →
      free m' = free m + 96 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_struct_struct_Constraints [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_struct_struct_Constraints, Nat.reduceSub,
    List.reduceReplicate, List.nil_append]
  yul_run using henv
  yul_vars
  refine finalize_allocation_44528_spec fun h1 h2 => ?_
  yul_run
  yul_vars
  rename_i _ p hp w hw _ _ _
  subst hw hp
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have e64 := toNat_addLit (a := m.load 64#256) (k := 64) (by omega)
  have hfree : free ((((m.store (64#256) (m.load 64#256 + 96#256)).store (m.load 64#256) 0#256).store (m.load 64#256 + 32#256) 96#256).store (m.load 64#256 + 64#256) 96#256) = free m + 96 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store, h1, hfm]
  refine h _ ?_ ?_ (Machine.load_store _ _ _) hfree (by rw [hfree]; omega)
    fun i hi hn => ?_
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

/-- A new `Commitment`: its fields as Solidity zeroes them. -/
theorem allocate_Commitment_spec (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', m'.load (m.load 64#256) = 0#256 →
      m'.load (m.load 64#256 + 32#256) = 0#256 →
      m'.load (m.load 64#256 + 64#256) = 96#256 →
      free m' = free m + 96 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_struct_struct_Commitment [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_struct_struct_Commitment, Nat.reduceSub,
    List.reduceReplicate, List.nil_append]
  yul_run using henv
  yul_vars
  refine finalize_allocation_44528_spec fun h1 h2 => ?_
  yul_run
  yul_vars
  rename_i _ p hp w hw _ _ _
  subst hw hp
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have e64 := toNat_addLit (a := m.load 64#256) (k := 64) (by omega)
  have hfree : free ((((m.store (64#256) (m.load 64#256 + 96#256)).store (m.load 64#256) 0#256).store (m.load 64#256 + 32#256) 0#256).store (m.load 64#256 + 64#256) 96#256) = free m + 96 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store, h1, hfm]
  refine h _ ?_ ?_ (Machine.load_store _ _ _) hfree (by rw [hfree]; omega)
    fun i hi hn => ?_
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

/-- A new `Reduced`: its fields as Solidity zeroes them. -/
theorem allocate_Reduced_spec (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', m'.load (m.load 64#256) = 96#256 →
      m'.load (m.load 64#256 + 32#256) = 0#256 →
      m'.load (m.load 64#256 + 64#256) = 0#256 →
      m'.load (m.load 64#256 + 96#256) = 0#256 →
      free m' = free m + 128 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_struct_struct_Reduced [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_struct_struct_Reduced, Nat.reduceSub,
    List.reduceReplicate, List.nil_append]
  yul_run using henv
  yul_vars
  refine finalize_allocation_44535_spec fun h1 h2 => ?_
  yul_run
  yul_vars
  rename_i _ p hp w hw _ _ _ _
  subst hw hp
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have e64 := toNat_addLit (a := m.load 64#256) (k := 64) (by omega)
  have e96 := toNat_addLit (a := m.load 64#256) (k := 96) (by omega)
  have hfree : free (((((m.store (64#256) (m.load 64#256 + 128#256)).store (m.load 64#256) 96#256).store (m.load 64#256 + 32#256) 0#256).store (m.load 64#256 + 64#256) 0#256).store (m.load 64#256 + 96#256) 0#256) = free m + 128 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store, h1, hfm]
  refine h _ ?_ ?_ ?_ (Machine.load_store _ _ _) hfree (by rw [hfree]; omega)
    fun i hi hn => ?_
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

/-- A new `TwoCommitmentInitial`: its fields as Solidity zeroes them. -/
theorem allocate_TwoCommitmentInitial_spec (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', m'.load (m.load 64#256) = 0#256 →
      m'.load (m.load 64#256 + 32#256) = 0#256 →
      m'.load (m.load 64#256 + 64#256) = 0#256 →
      m'.load (m.load 64#256 + 96#256) = 0#256 →
      m'.load (m.load 64#256 + 128#256) = 96#256 →
      free m' = free m + 160 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_struct_struct_TwoCommitmentInitial [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_struct_struct_TwoCommitmentInitial, Nat.reduceSub,
    List.reduceReplicate, List.nil_append]
  yul_run using henv
  yul_vars
  refine finalize_allocation_44529_spec fun h1 h2 => ?_
  yul_run
  yul_vars
  rename_i _ p hp w hw _ _ _ _ _
  subst hw hp
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have e64 := toNat_addLit (a := m.load 64#256) (k := 64) (by omega)
  have e96 := toNat_addLit (a := m.load 64#256) (k := 96) (by omega)
  have e128 := toNat_addLit (a := m.load 64#256) (k := 128) (by omega)
  have hfree : free ((((((m.store (64#256) (m.load 64#256 + 160#256)).store (m.load 64#256) 0#256).store (m.load 64#256 + 32#256) 0#256).store (m.load 64#256 + 64#256) 0#256).store (m.load 64#256 + 96#256) 0#256).store (m.load 64#256 + 128#256) 96#256) = free m + 160 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store, h1, hfm]
  refine h _ ?_ ?_ ?_ ?_ (Machine.load_store _ _ _) hfree (by rw [hfree]; omega)
    fun i hi hn => ?_
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

/-- A new `Statement`, where the compiler did not share the allocation. -/
theorem allocate_Statement_c_spec (hf : 128 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', m'.load (m.load 64#256) = 0#256 → m'.load (m.load 64#256 + 32#256) = 96#256 →
      m'.load (m.load 64#256 + 64#256) = 96#256 → m'.load (m.load 64#256 + 96#256) = 96#256 →
      m'.load (m.load 64#256 + 128#256) = 0#256 →
      free m' = free m + 160 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_struct_struct_Statement_c [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_struct_struct_Statement_c, Nat.reduceSub,
    List.reduceReplicate, List.nil_append]
  yul_run
  yul_vars
  rename_i _ p hp w2 _ w h2 hz hw _ _ _ _ _
  subst hw hp h2
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  have h1 : (m.load 64#256 + 160#256).toNat = (m.load 64#256).toNat + 160 := by
    have := (m.load 64#256).isLt
    rw [BitVec.toNat_add, show (160#256 : Word).toNat = 160 from rfl] at z2 ⊢
    omega
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have e64 := toNat_addLit (a := m.load 64#256) (k := 64) (by omega)
  have e96 := toNat_addLit (a := m.load 64#256) (k := 96) (by omega)
  have e128 := toNat_addLit (a := m.load 64#256) (k := 128) (by omega)
  have hfree : free ((((((m.store (64#256) (m.load 64#256 + 160#256)).store (m.load 64#256)
      0#256).store (m.load 64#256 + 32#256) 96#256).store (m.load 64#256 + 64#256) 96#256).store
      (m.load 64#256 + 96#256) 96#256).store (m.load 64#256 + 128#256) 0#256) = free m + 160 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store, h1, hfm]
  refine h _ ?_ ?_ ?_ ?_ (Machine.load_store _ _ _) hfree (by rw [hfree]; omega)
    fun i hi hn => ?_
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

theorem allocationLimit {p : Word} {k : ℕ} (hk : k < 2 ^ 64)
    (hz : (ZkLeanVM.Evm.bool (18446744073709551615#256 < p + BitVec.ofNat 256 k) |||
      ZkLeanVM.Evm.bool (p + BitVec.ofNat 256 k < p)) = 0#256) :
    p.toNat + k < 2 ^ 64 := by
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  have := p.isLt
  rw [toNat_addLit (by omega)] at z1
  omega

theorem allocate_memory_37062_spec {Q : List Word → Machine → Prop}
    (h : free m + 160 < 2 ^ 64 →
      Q [m.load 64#256] (m.store 64#256 (m.load 64#256 + 160#256))) :
    SCall R env allocate_memory_37062 [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_memory_37062, Nat.reduceSub, List.reduceReplicate, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  exact h (allocationLimit (k := 160) (by decide) hz)

theorem allocate_memory_68348_spec {Q : List Word → Machine → Prop}
    (h : free m + 96 < 2 ^ 64 →
      Q [m.load 64#256] (m.store 64#256 (m.load 64#256 + 96#256))) :
    SCall R env allocate_memory_68348 [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_memory_68348, Nat.reduceSub, List.reduceReplicate, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  exact h (allocationLimit (k := 96) (by decide) hz)

theorem allocate_memory_37067_spec {Q : List Word → Machine → Prop}
    (h : free m + 256 < 2 ^ 64 →
      Q [m.load 64#256] (m.store 64#256 (m.load 64#256 + 256#256))) :
    SCall R env allocate_memory_37067 [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_memory_37067, Nat.reduceSub, List.reduceReplicate, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  exact h (allocationLimit (k := 256) (by decide) hz)

/-- The constraints contract inlines the free pointer check for its arrays. -/
theorem allocate_zero_c_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {n : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', Fresh m m' n → free m' < 2 ^ 64 → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_array_array_uint256_dyn_c [n] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_array_array_uint256_dyn_c, Nat.reduceSub,
    List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  refine array_allocation_size_spec fun hn => ?_
  yul_run using henv
  yul_vars
  subst_vars
  refine array_allocation_size_spec fun _ => ?_
  yul_run
  yul_vars
  rename_i hz _ _
  obtain ⟨hA, hB⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at hA hB
  obtain ⟨hF, hlt⟩ := alloc_fresh hcd hf hn (Nat.lt_succ_of_le hA) hB
  exact h _ hF (lt_of_eq_of_lt hF.free hlt)

end ZkEvm
