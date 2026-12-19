module

public import ZkEvm.Parts

@[expose] public section

/-! # Fixed-size allocations and zeroed constraint arrays -/

namespace ZkEvm

open ZkLeanVM.Evm

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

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

theorem allocate_memory_b_spec {Q : List Word → Machine → Prop}
    (h : free m + 160 < 2 ^ 64 →
      Q [m.load 64#256] (m.store 64#256 (m.load 64#256 + 160#256))) :
    SCall R env allocate_memory_b [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_memory_b, Nat.reduceSub, List.reduceReplicate, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  exact h (allocationLimit (k := 160) (by decide) hz)

theorem allocate_memory_f_spec {Q : List Word → Machine → Prop}
    (h : free m + 96 < 2 ^ 64 →
      Q [m.load 64#256] (m.store 64#256 (m.load 64#256 + 96#256))) :
    SCall R env allocate_memory_f [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_memory_f, Nat.reduceSub, List.reduceReplicate, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  exact h (allocationLimit (k := 96) (by decide) hz)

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
