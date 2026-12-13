module

public import ZkEvm.Leaf
public import ZkEvm.Observe

@[expose] public section

/-!
# The contracts' queries of a round

What `stirWithCodec` calls that the files before this one do not have: the allocation of its
result and of the buffer the Merkle decoder hashes in.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- A new `Queries`: two words at the free memory pointer, each the place of the empty array. -/
theorem allocate_Queries_spec (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', m'.load (m.load 64#256) = 96#256 → m'.load (m.load 64#256 + 32#256) = 96#256 →
      free m' = free m + 64 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_struct_struct_Queries [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_struct_struct_Queries, Nat.reduceSub, List.reduceReplicate,
    List.nil_append]
  yul_run using henv
  yul_vars
  refine finalize_allocation_47816_spec fun h1 h2 => ?_
  yul_run
  yul_vars
  rename_i _ p hp w hw _ _
  subst hw hp
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 : (m.load 64#256 + 32#256).toNat = (m.load 64#256).toNat + 32 :=
    toNat_addLit (by omega)
  have hfree : free (((m.store (64#256) (m.load 64#256 + 64#256)).store (m.load 64#256)
      96#256).store (m.load 64#256 + 32#256) 96#256) = free m + 64 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store, h1, hfm]
  refine h _ ?_ (Machine.load_store _ _ _) hfree (by rw [hfree]; omega) fun i hi hn => ?_
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]

/-- A new byte array of `n` bytes at the free memory pointer. -/
theorem allocate_bytes_spec (henv : env.self.funs = funs)
    (hf : 128 ≤ free m) {n : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', n.toNat < 2 ^ 64 → free m' = free m + 32 + (n.toNat + 31) / 32 * 32 →
      free m' < 2 ^ 64 → (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_array_bytes [n] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_array_bytes, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run using henv
  refine alloc_size_string_spec fun hn => ?_
  intro w hw
  subst hw
  yul_run using henv
  yul_vars
  refine finalize_allocation_spec fun hA hB => ?_
  yul_run using henv
  yul_vars
  refine alloc_size_string_spec fun _ => ?_
  yul_run using henv
  yul_vars
  rename_i _ p hp w _ hw _ _
  subst hw hp
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hr := round31 (n := n) (by omega)
  have hS : ((n + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) + 32#256).toNat = (n.toNat + 31) / 32 * 32 + 32 := by
    rw [toNat_addLit (by rw [hr]; omega), hr]
  have hr2 := round31 (n := (n + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) + 32#256) (by rw [hS]; omega)
  rw [hS] at hr2
  have hnf : (m.load 64#256 + ((n + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat =
      (m.load 64#256).toNat + (n.toNat + 31) / 32 * 32 + 32 := by
    have e := BitVec.toNat_add (m.load 64#256) ((n + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)
    rw [hr2] at e
    omega
  have e32 : (m.load 64#256 + 32#256).toNat = (m.load 64#256).toNat + 32 :=
    toNat_addLit (by omega)
  generalize (m.load 64#256 + ((n + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)) = nf at *
  have hfree : free (((m.store (64#256) nf).store (m.load 64#256) n).write
      (m.load 64#256 + 32#256).toNat (readBytes env.calldata (BitVec.ofNat 256 env.calldata.size).toNat
        ((n + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) + 32#256 + 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat)) = free m + 32 + (n.toNat + 31) / 32 * 32 := by
    rw [free, Machine.load_write_ne _ _ (Or.inl (by omega)), Machine.load_store_ne _ _ (by omega),
      Machine.load_store, hnf, hfm]
    omega
  refine h _ hn hfree (by rw [hfree]; omega) fun i hi hne => ?_
  rw [Machine.byte_write_ne _ _ (Or.inl (by omega)), Machine.byte_store_ne _ _ (by omega),
    Machine.byte_store_ne _ _ (by omega)]

end ZkEvm
