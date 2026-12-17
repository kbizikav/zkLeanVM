module

public import ZkEvm.Parts

@[expose] public section

/-! Allocation and initialization of statements with a single value. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


/-- A new statement: no variables, the three arrays empty, not about the next row. -/
theorem allocate_Statement_spec (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', m'.load (m.load 64#256) = 0#256 → m'.load (m.load 64#256 + 32#256) = 96#256 →
      m'.load (m.load 64#256 + 64#256) = 96#256 → m'.load (m.load 64#256 + 96#256) = 96#256 →
      m'.load (m.load 64#256 + 128#256) = 0#256 →
      free m' = free m + 160 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_struct_struct_Statement [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_struct_struct_Statement, Nat.reduceSub,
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

/-- `new uint256[](1)`, as the compiler writes it in place. -/
theorem fresh1 {M : Machine} {cd : Array UInt8} (hcd : cd.size < 2 ^ 256) (hf : 128 ≤ free M)
    (hA : (M.load 64#256 + 64#256).toNat = (M.load 64#256).toNat + 64)
    (hB : (M.load 64#256).toNat + 64 < 2 ^ 64) :
    Fresh M (((M.store 64#256 (M.load 64#256 + 64#256)).store (M.load 64#256) 1#256).write
      (M.load 64#256 + 32#256).toNat (readBytes cd (BitVec.ofNat 256 cd.size).toNat (32#256).toNat)) 1#256 ∧
    free M + 32 + 32 * 1 < 2 ^ 64 := by
  have hsum : (1#256 <<< 5 + 32#256 + 31#256 &&&
      115792089237316195423570985008687907853269984665640564039457584007913129639904#256 : Word)
      = 64#256 := by decide
  have hfr := alloc_fresh (m := M) (n := 1#256) hcd hf (by decide)
    (by rw [hsum, hA]; exact hB) (by rw [hsum, hA]; omega)
  rw [hsum, show (1#256 : Word).toNat = 1 from rfl] at hfr
  exact hfr

/-- What a statement holds: its number of variables, its point's place, its point, selectors and
values, and whether it is about the next row. -/
structure StD where
  /-- The number of variables. -/
  n : Word
  /-- Where the point is. -/
  pP : Word
  /-- The point. -/
  pts : List Word
  /-- The selectors. -/
  sels : List Word
  /-- The values. -/
  vals : List Word
  /-- Whether it is about the next row. -/
  nx : Word

/-- A statement in the memory. -/
structure Stat (m : Machine) (st : Word) (d : StD) : Prop where
  vars : m.load st = d.n
  pt : m.load (st + 32#256) = d.pP
  ptA : Arr m d.pP d.pts
  selA : Arr m (m.load (st + 64#256)) d.sels
  valA : Arr m (m.load (st + 96#256)) d.vals
  next : m.load (st + 128#256) = d.nx
  inb : 96 ≤ st.toNat ∧ st.toNat + 160 ≤ free m
  ptb : 96 ≤ d.pP.toNat ∧ d.pP.toNat + 32 + 32 * d.pts.length ≤ free m
  selb : 96 ≤ (m.load (st + 64#256)).toNat ∧
    (m.load (st + 64#256)).toNat + 32 + 32 * d.sels.length ≤ free m
  valb : 96 ≤ (m.load (st + 96#256)).toNat ∧
    (m.load (st + 96#256)).toNat + 32 + 32 * d.vals.length ≤ free m

set_option maxHeartbeats 1200000 in
/-- `dense`: a new statement of one value, with the selector `0`. -/
theorem fun_dense_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {n point value : Word} {pts : List Word}
    {Q : List Word → Machine → Prop} (hP : Arr m point pts)
    (hpb : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * pts.length ≤ free m)
    (h : ∀ m', Stat m' (m.load 64#256) ⟨n, point, pts, [0], [value], 0⟩ → free m' = free m + 288 →
      free m' < 2 ^ 64 → (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [m.load 64#256] m') :
    SCall R env fun_dense [n, point, value] m Q := by
  refine SCall.intro ?_
  simp only [fun_dense, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  refine allocate_Statement_spec henv hf fun ma a0 a32 a64 a96 a128 afr aflt ak => ?_
  rw [one_one]
  intro st hst
  subst hst
  yul_run using henv
  yul_vars
  rename_i w4 _ _ _ h4
  subst h4
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have e64 := toNat_addLit (a := m.load 64#256) (k := 64) (by omega)
  have e96 := toNat_addLit (a := m.load 64#256) (k := 96) (by omega)
  have e128 := toNat_addLit (a := m.load 64#256) (k := 128) (by omega)
  have b0 : ((ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point).load
      (m.load 64#256) = n := by
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  have b32 : ((ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point).load
      (m.load 64#256 + 32#256) = point := Machine.load_store _ _ _
  have b128 : ((ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point).load
      (m.load 64#256 + 128#256) = 0#256 := by
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), a128]
  have bfr : free ((ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point) =
      free m + 160 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
    exact afr
  have bk : ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) →
      ((ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point).byte i = m.byte i :=
    fun i hi hn => by
      rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
      exact ak i hi hn
  clear a0 a32 a64 a96 a128 afr ak
  generalize (ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point = mb at *
  refine finalize_allocation_44534_spec fun hA hB => ?_
  yul_run using henv
  yul_vars
  rename_i w5 _ _ _ _ h5
  subst h5
  obtain ⟨F1, F1lt⟩ := fresh1 hcd (by omega : 128 ≤ free mb) hA hB
  have t1 : (mb.load 64#256).toNat = free m + 160 := bfr
  have F1f := F1.free
  have F1l := F1.len
  have F1z := F1.zero
  have F1k := F1.kept
  rw [show (1#256 : Word).toNat = 1 from rfl] at F1f F1z
  clear F1 hA hB
  generalize ((mb.store (64#256) _).store (mb.load 64#256) 1#256).write _ _ = mc at *
  generalize hp1 : mb.load 64#256 = p1 at *
  have p32 := toNat_addLit (a := p1) (k := 32) (by omega)
  have d0 : (mc.store (m.load 64#256 + 64#256) p1).load (m.load 64#256) = n := by
    rw [Machine.load_store_ne _ _ (by omega),
      load_kept fun i h1 h2 => F1k i (by omega) (by omega)]
    exact b0
  have d32 : (mc.store (m.load 64#256 + 64#256) p1).load (m.load 64#256 + 32#256) = point := by
    rw [Machine.load_store_ne _ _ (by omega),
      load_kept fun i h1 h2 => F1k i (by omega) (by omega)]
    exact b32
  have d64 : (mc.store (m.load 64#256 + 64#256) p1).load (m.load 64#256 + 64#256) = p1 :=
    Machine.load_store _ _ _
  have d128 : (mc.store (m.load 64#256 + 64#256) p1).load (m.load 64#256 + 128#256) = 0#256 := by
    rw [Machine.load_store_ne _ _ (by omega),
      load_kept fun i h1 h2 => F1k i (by omega) (by omega)]
    exact b128
  have dl : (mc.store (m.load 64#256 + 64#256) p1).load p1 = 1#256 := by
    rw [Machine.load_store_ne _ _ (by omega)]
    exact F1l
  have de : (mc.store (m.load 64#256 + 64#256) p1).load (p1 + 32#256) = 0#256 := by
    rw [Machine.load_store_ne _ _ (by omega)]
    exact load_zero fun i hi => F1z _ (by omega) (by omega)
  have dfr : free (mc.store (m.load 64#256 + 64#256) p1) = free m + 224 := by
    rw [free, Machine.load_store_ne _ _ (by omega)]
    show free mc = _
    omega
  have dk : ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) →
      (mc.store (m.load 64#256 + 64#256) p1).byte i = m.byte i := fun i hi hn => by
    rw [Machine.byte_store_ne _ _ (by omega), F1k i (by omega) hn]
    exact bk i hi hn
  clear F1f F1l F1z F1k b0 b32 b128 bfr bk
  generalize mc.store (m.load 64#256 + 64#256) p1 = md at *
  refine finalize_allocation_44534_spec fun hA hB => ?_
  yul_run using henv
  yul_vars
  refine memory_array_index_access_struct_Statement_dyn_44558_spec fun _ => ?_
  rw [one_one]
  intro _
  yul_run using henv
  yul_vars
  obtain ⟨F2, F2lt⟩ := fresh1 hcd (by omega : 128 ≤ free md) hA hB
  have t2 : (md.load 64#256).toNat = free m + 224 := dfr
  have F2f := F2.free
  have F2l := F2.len
  have F2k := F2.kept
  rw [show (1#256 : Word).toNat = 1 from rfl] at F2f
  clear F2 hA hB
  generalize ((md.store (64#256) _).store (md.load 64#256) 1#256).write _ _ = me at *
  generalize hp2 : md.load 64#256 = p2 at *
  have q32 := toNat_addLit (a := p2) (k := 32) (by omega)
  have hfe : free me = free m + 288 := by omega
  have gk : ∀ i, i < free md → ¬(64 ≤ i ∧ i < 96) →
      ¬((m.load 64#256).toNat + 96 ≤ i ∧ i < (m.load 64#256).toNat + 128) →
      ((me.store (m.load 64#256 + 96#256) p2).store (p2 + 32#256) value).byte i = md.byte i :=
    fun i hi hn _ => by
      rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
      exact F2k i hi hn
  have g64 : ((me.store (m.load 64#256 + 96#256) p2).store (p2 + 32#256) value).load
      (m.load 64#256 + 64#256) = p1 := by
    rw [load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega)]
    exact d64
  have g96 : ((me.store (m.load 64#256 + 96#256) p2).store (p2 + 32#256) value).load
      (m.load 64#256 + 96#256) = p2 := by
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  have gfr : free ((me.store (m.load 64#256 + 96#256) p2).store (p2 + 32#256) value) =
      free m + 288 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
    exact hfe
  refine h _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ gfr (by rw [gfr]; omega) fun i hi hn => ?_
  · rw [load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega)]
    exact d0
  · rw [load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega)]
    exact d32
  · show Arr _ point pts
    exact Arr.same hP fun i h1 h2 => by
      rw [gk i (by omega) (by omega) (by omega)]
      exact dk i (by omega) (by omega)
  · rw [g64]
    refine ⟨?_, by rw [List.length_singleton]; omega, fun j hj => ?_⟩
    · rw [load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega), dl]
      rfl
    · rw [List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [elemAddr, show p1 + BitVec.ofNat 256 (32 * 0 + 32) = p1 + 32#256 from rfl,
        load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega)]
      exact de
  · rw [g96]
    refine ⟨?_, by rw [List.length_singleton]; omega, fun j hj => ?_⟩
    · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), F2l]
      rfl
    · rw [List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [elemAddr]
      exact Machine.load_store _ _ _
  · rw [load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega)]
    exact d128
  · rw [gfr]
    omega
  · show 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * pts.length ≤ _
    rw [gfr]
    omega
  · show _ ∧ _ + 32 + 32 * [(0 : Word)].length ≤ _
    rw [g64, gfr, List.length_singleton]
    omega
  · show _ ∧ _ + 32 + 32 * [value].length ≤ _
    rw [g96, gfr, List.length_singleton]
    omega
  · rw [gk i (by omega) hn (by omega)]
    exact dk i hi hn

end ZkEvm
