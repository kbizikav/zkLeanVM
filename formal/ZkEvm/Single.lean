module

public import ZkEvm.Dense

@[expose] public section

/-! The single-value arrays in the statement and claims contracts. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


private theorem single_fresh {M : Machine} (alloc : Fresh m M 1#256)
    (fit : free m + 32 + 32 * 1 < 2 ^ 64) (hf : 128 ≤ free m) (v : Word) :
    let N := M.store (m.load 64#256 + 32#256) v
    Arr N (m.load 64#256) [v] ∧ free N = free m + 64 ∧ free N < 2 ^ 64 ∧
      ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → N.byte i = m.byte i := by
  have fm : free m = (m.load 64#256).toNat := rfl
  have a := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have := c64
  have size := alloc.free
  rw [show (1#256 : Word).toNat = 1 by rfl] at size
  intro N
  have fn : free N = free m + 64 := by
    unfold N
    rw [show free (M.store (m.load 64#256 + 32#256) v) = free M from
      congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega)), size]
  refine ⟨⟨?_, by rw [List.length_singleton]; omega, fun j hj => ?_⟩, fn, by omega, ?_⟩
  · unfold N
    rw [Machine.load_store_ne _ _ (by omega), alloc.len]
    rfl
  · rw [List.length_singleton] at hj
    have : j = 0 := by omega
    subst j
    rw [elemAddr]
    exact Machine.load_store _ _ _
  · intro i lo out
    unfold N
    rw [Machine.byte_store_ne _ _ (by omega), alloc.kept _ lo out]

theorem fun_single_array_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {v : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', Arr m' (m.load 64#256) [v] → free m' = free m + 64 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_single [v] m Q := by
  refine fun_single_spec henv hcd hf fun M fresh lim => ?_
  have fit := lt_of_eq_of_lt fresh.free.symm lim
  obtain ⟨arr, free', limit, kept⟩ := single_fresh fresh fit hf v
  exact h _ arr free' limit kept

theorem fun_single_b_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {v : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', Arr m' (m.load 64#256) [v] → free m' = free m + 64 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_single_b [v] m Q := by
  refine SCall.intro ?_
  simp only [fun_single_b, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  refine allocate_memory_37153_spec fun eq lim => ?_
  rw [one_one]
  intro p hp
  subst p
  yul_run using henv
  yul_vars
  refine memory_array_index_access_struct_Statement_dyn_44558_spec fun _ => ?_
  rw [one_one]
  intro _
  yul_run
  yul_vars
  subst_vars
  obtain ⟨fresh, fit⟩ := fresh1 hcd hf eq lim
  obtain ⟨arr, free', limit, kept⟩ := single_fresh fresh fit hf v
  exact h _ arr free' limit kept

end ZkEvm
