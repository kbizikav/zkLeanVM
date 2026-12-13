module

public import ZkEvm.Leaf
public import ZkEvm.Observe

@[expose] public section

/-!
# The contracts' queries of a round

What `stirWithCodec` calls that the files before this one do not have: the allocation of its
result and of the buffer the Merkle decoder hashes in. Then the function, part by part
(`SExecs.append`), each part a statement about some of its statements run from any values of the
variables it does not read. The last part (`stir_folds`): every opened row folded at the point,
the folds put in the values.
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
      free m' ≤ 2 ^ 32 → (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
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
  rename_i _ p hp w _ hw _ htf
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
  have hz : ((n + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) + 32#256 + 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = (n.toNat + 31) / 32 * 32 := by
    have e := BitVec.toNat_add ((n + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) + 32#256) 115792089237316195423570985008687907853269984665640564039457584007913129639904#256
    rw [hS, show (115792089237316195423570985008687907853269984665640564039457584007913129639904#256 : Word).toNat = 2 ^ 256 - 32 from rfl] at e
    omega
  rw [tooFar_iff, hz, e32] at htf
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

/-! ## The last part: the leaves folded -/

/-- The weights stay where their bytes stay. -/
theorem RowW.kept {m m' : Machine} {ptr : Word} {p0 p1 p2 p3 : EF} (hw : RowW m ptr p0 p1 p2 p3)
    (hp : ptr.toNat + 1536 < 2 ^ 256)
    (hk : ∀ i, ptr.toNat ≤ i → i < ptr.toNat + 1536 → m'.byte i = m.byte i) :
    RowW m' ptr p0 p1 p2 p3 := by
  have k1 : ∀ a, a + 32 ≤ 1536 →
      m'.load (ptr + BitVec.ofNat 256 a) = m.load (ptr + BitVec.ofNat 256 a) := fun a ha => by
    have e : (ptr + BitVec.ofNat 256 a).toNat = ptr.toNat + a := toNat_addLit (by omega)
    exact load_kept fun i h1 h2 => hk i (by omega) (by omega)
  have k2 : ∀ a b, a + b + 32 ≤ 1536 →
      m'.load (ptr + BitVec.ofNat 256 a + BitVec.ofNat 256 b) =
        m.load (ptr + BitVec.ofNat 256 a + BitVec.ofNat 256 b) := fun a b ha => by
    have e : (ptr + BitVec.ofNat 256 a).toNat = ptr.toNat + a := toNat_addLit (by omega)
    have e' : (ptr + BitVec.ofNat 256 a + BitVec.ofNat 256 b).toNat = ptr.toNat + a + b := by
      rw [toNat_addLit (by omega), e]
    exact load_kept fun i h1 h2 => hk i (by omega) (by omega)
  intro j hj
  have h := hw j hj
  match j, hj, h with
  | 0, _, h => exact ⟨(load_kept fun i h1 h2 => hk i (by omega) (by omega)).trans h.1, (k1 32 (by omega)).trans h.2.1, (k1 64 (by omega)).trans h.2.2⟩
  | 1, _, h => exact ⟨(k1 96 (by omega)).trans h.1, (k2 96 32 (by omega)).trans h.2.1, (k2 96 64 (by omega)).trans h.2.2⟩
  | 2, _, h => exact ⟨(k1 192 (by omega)).trans h.1, (k2 192 32 (by omega)).trans h.2.1, (k2 192 64 (by omega)).trans h.2.2⟩
  | 3, _, h => exact ⟨(k1 288 (by omega)).trans h.1, (k2 288 32 (by omega)).trans h.2.1, (k2 288 64 (by omega)).trans h.2.2⟩
  | 4, _, h => exact ⟨(k1 384 (by omega)).trans h.1, (k2 384 32 (by omega)).trans h.2.1, (k2 384 64 (by omega)).trans h.2.2⟩
  | 5, _, h => exact ⟨(k1 480 (by omega)).trans h.1, (k2 480 32 (by omega)).trans h.2.1, (k2 480 64 (by omega)).trans h.2.2⟩
  | 6, _, h => exact ⟨(k1 576 (by omega)).trans h.1, (k2 576 32 (by omega)).trans h.2.1, (k2 576 64 (by omega)).trans h.2.2⟩
  | 7, _, h => exact ⟨(k1 672 (by omega)).trans h.1, (k2 672 32 (by omega)).trans h.2.1, (k2 672 64 (by omega)).trans h.2.2⟩
  | 8, _, h => exact ⟨(k1 768 (by omega)).trans h.1, (k2 768 32 (by omega)).trans h.2.1, (k2 768 64 (by omega)).trans h.2.2⟩
  | 9, _, h => exact ⟨(k1 864 (by omega)).trans h.1, (k2 864 32 (by omega)).trans h.2.1, (k2 864 64 (by omega)).trans h.2.2⟩
  | 10, _, h => exact ⟨(k1 960 (by omega)).trans h.1, (k2 960 32 (by omega)).trans h.2.1, (k2 960 64 (by omega)).trans h.2.2⟩
  | 11, _, h => exact ⟨(k1 1056 (by omega)).trans h.1, (k2 1056 32 (by omega)).trans h.2.1, (k2 1056 64 (by omega)).trans h.2.2⟩
  | 12, _, h => exact ⟨(k1 1152 (by omega)).trans h.1, (k2 1152 32 (by omega)).trans h.2.1, (k2 1152 64 (by omega)).trans h.2.2⟩
  | 13, _, h => exact ⟨(k1 1248 (by omega)).trans h.1, (k2 1248 32 (by omega)).trans h.2.1, (k2 1248 64 (by omega)).trans h.2.2⟩
  | 14, _, h => exact ⟨(k1 1344 (by omega)).trans h.1, (k2 1344 32 (by omega)).trans h.2.1, (k2 1344 64 (by omega)).trans h.2.2⟩
  | 15, _, h => exact ⟨(k1 1440 (by omega)).trans h.1, (k2 1440 32 (by omega)).trans h.2.1, (k2 1440 64 (by omega)).trans h.2.2⟩
  | j + 16, hj, _ => exact absurd hj (by omega)

/-- The prepared weights stay where their bytes stay. -/
theorem PrepRow.kept {m m' : Machine} {ptr : Word} {ps : List EF} (h : PrepRow m ptr ps)
    (hk : ps.length = 4 ∨ ps.length = 5 → ptr.toNat + 1536 < 2 ^ 256 ∧
      ∀ i, ptr.toNat ≤ i → i < ptr.toNat + 1536 → m'.byte i = m.byte i) : PrepRow m' ptr ps :=
  ⟨fun p0 p1 p2 p3 e => (h.1 p0 p1 p2 p3 e).kept (hk (Or.inl (by rw [e]; rfl))).1
      (hk (Or.inl (by rw [e]; rfl))).2,
    fun p0 p1 p2 p3 p4 e => (h.2 p0 p1 p2 p3 p4 e).kept (hk (Or.inr (by rw [e]; rfl))).1
      (hk (Or.inr (by rw [e]; rfl))).2⟩

set_option maxHeartbeats 3200000 in
/-- The last part of `stirWithCodec`: every leaf folded, and the folds put in the values. -/
theorem stir_folds (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st toff tlen oo ol cur par com point q : Word}
    {v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32
      v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55
      v56 v57 : Word}
    {ps : List EF} {Q : Flow → List Word → Machine → Prop}
    (hf : 128 ≤ free m) (hf64 : free m < 2 ^ 64)
    (hpt : Arr m point (ps.map packed)) (hp96 : 96 ≤ point.toNat)
    (hw : (1#256 <<< v15.toNat).toNat = 2 ^ ps.length) (hprep : PrepRow m v20 ps)
    (hrow : oo.toNat + ol.toNat < 2 ^ 256)
    (hL : ∀ k, k < (m.load v17).toNat →
      (m.load (m.load 1344#256 + BitVec.ofNat 256 k <<< 5 + 32#256)).toNat +
          20 * (1#256 <<< v15.toNat).toNat ≤ ol.toNat ∧
        rowOk env.calldata
          (oo.toNat + (m.load (m.load 1344#256 + BitVec.ofNat 256 k <<< 5 + 32#256)).toNat)
          (5 * (1#256 <<< v15.toNat).toNat))
    (hq : 64 ≤ q.toNat ∧ q.toNat + 64 ≤ (m.load (q + 32#256)).toNat)
    (hI : 96 ≤ v17.toNat ∧ v17.toNat + 32 ≤ (m.load (q + 32#256)).toNat)
    (hP : point.toNat + 32 + 32 * ps.length ≤ (m.load (q + 32#256)).toNat)
    (hV : 1440 ≤ (m.load (q + 32#256)).toNat)
    (hVL : (m.load (q + 32#256)).toNat + 32 + 32 * (m.load v17).toNat ≤ (m.load 1344#256).toNat)
    (hLf : (m.load 1344#256).toNat + 32 + 32 * (m.load v17).toNat ≤ free m)
    (hW : ps.length = 4 ∨ ps.length = 5 →
      (m.load (q + 32#256)).toNat + 32 + 32 * (m.load v17).toNat ≤ v20.toNat ∧
        v20.toNat + 1536 ≤ free m)
    (h : ∀ v58 m', (∀ k, k < (m.load v17).toNat →
        m'.load (m.load (q + 32#256) + BitVec.ofNat 256 k <<< 5 + 32#256) =
          packed (evalMultilinearByEvals (extRow env.calldata
            (oo.toNat + (m.load (m.load 1344#256 + BitVec.ofNat 256 k <<< 5 + 32#256)).toNat)
            (1#256 <<< v15.toNat).toNat) ps)) →
      m'.load 64#256 = m.load 64#256 →
      (∀ j, j < free m → ¬(64 ≤ j ∧ j < 96) →
        ¬((m.load (q + 32#256)).toNat + 32 ≤ j ∧
          j < (m.load (q + 32#256)).toNat + 32 + 32 * (m.load v17).toNat) →
        m'.byte j = m.byte j) →
      Q .next
        [st, toff, tlen, oo, ol, cur, par, com, point, q, v10, v11, v12, v13, v14, v15, v16, v17,
          v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35,
          v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53,
          v54, v55, v56, v57, v58] m') :
    SExecs R env (fun_stirWithCodec.body.drop 64)
      [st, toff, tlen, oo, ol, cur, par, com, point, q, v10, v11, v12, v13, v14, v15, v16, v17,
        v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35,
        v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53,
        v54, v55, v56, v57, 0] m Q := by
  simp only [fun_stirWithCodec, List.drop_succ_cons, List.drop_zero]
  yul_run using henv
  yul_vars
  rename_i w58a h58a w58 h58
  subst h58
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have c := c64
  have eq32 : (q + 32#256).toNat = q.toNat + 32 := toNat_addLit (by omega)
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ i : ℕ,
      l =
        [st, toff, tlen, oo, ol, cur, par, com, point, q, v10, v11, v12, v13, v14, v15, v16, v17,
          v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35,
          v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53,
          v54, v55, v56, v57, BitVec.ofNat 256 i] ∧
      i ≤ (m.load v17).toNat ∧
      (∀ k, k < i → m1.load (m.load (q + 32#256) + BitVec.ofNat 256 k <<< 5 + 32#256) =
        packed (evalMultilinearByEvals (extRow env.calldata
          (oo.toNat + (m.load (m.load 1344#256 + BitVec.ofNat 256 k <<< 5 + 32#256)).toNat)
          (1#256 <<< v15.toNat).toNat) ps)) ∧
      m1.load 64#256 = m.load 64#256 ∧
      (∀ j, j < free m → ¬(64 ≤ j ∧ j < 96) →
        ¬((m.load (q + 32#256)).toNat + 32 ≤ j ∧
          j < (m.load (q + 32#256)).toNat + 32 + 32 * (m.load v17).toNat) →
        m1.byte j = m.byte j)) ?_ ?_
  · exact ⟨0, rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _), rfl, fun _ _ _ _ => rfl⟩
  rintro l m1 ⟨i, rfl, hi, hval, h64, hk1⟩
  have hiN : (BitVec.ofNat 256 i : Word).toNat = i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have eI : m1.load v17 = m.load v17 := load_kept fun j h1 h2 => hk1 j (by omega) (by omega) (by omega)
  have eL : m1.load 1344#256 = m.load 1344#256 :=
    load_kept fun j h1 h2 => by
      rw [show (1344#256 : Word).toNat = 1344 from rfl] at h1 h2
      exact hk1 j (by omega) (by omega) (by omega)
  have eV : m1.load (q + 32#256) = m.load (q + 32#256) :=
    load_kept fun j h1 h2 => hk1 j (by omega) (by omega) (by omega)
  have hfree1 : free m1 = free m := by
    show (m1.load 64#256).toNat = (m.load 64#256).toNat
    rw [h64]
  yul_run using henv
  · exact absurd ‹1#256 = 0› (by decide)
  · yul_vars
    rename_i _ _ hbrk
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      hiN, eI] at hbrk
    have hiI : i = (m.load v17).toNat := by omega
    subst hiI
    exact h _ m1 hval h64 hk1
  · yul_vars
    rename_i _ _ _ hlt
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def, hiN, eI] at hlt
    rw [eL]
    refine index_dyn_spec fun _ => ?_
    rw [one_one]
    intro _
    yul_run using henv
    yul_vars
    have hLi := elem_toNat (p := m.load 1344#256) (j := i) (by omega)
    have eoff : m1.load (m.load 1344#256 + BitVec.ofNat 256 i <<< 5 + 32#256) =
        m.load (m.load 1344#256 + BitVec.ofNat 256 i <<< 5 + 32#256) :=
      load_kept fun j h1 h2 => hk1 j (by omega) (by omega) (by omega)
    rw [eoff]
    obtain ⟨hoff, hok⟩ := hL i hlt
    refine fun_foldLeaf_ext_any henv hcd (by rw [hfree1]; exact hf)
      (arr_kept hpt hp96 (B := (m.load (q + 32#256)).toNat) (by rw [List.length_map]; exact hP)
        fun j hj hn => hk1 j (by omega) hn (by omega)) hp96 (by rw [hfree1]; omega) hw
      (hprep.kept fun hc => ⟨by have := hW hc; omega, fun j h1 h2 =>
        hk1 j (by have := hW hc; omega) (by have := hW hc; omega) (by have := hW hc; omega)⟩)
      hrow hoff hok fun m2 h64' hk2 => ?_
    rw [one_one]
    yul_run using henv
    yul_vars
    have eV2 : m2.load (q + 32#256) = m.load (q + 32#256) :=
      (load_kept fun j h1 h2 => hk2 j (by rw [hfree1]; omega) (by omega)).trans eV
    rw [eV2]
    refine index_dyn_spec fun _ => ?_
    rw [one_one]
    yul_run
    yul_vars
    rename_i w58 h58
    have hqi := elem_toNat (p := m.load (q + 32#256)) (j := i) (by omega)
    refine fun _ => ⟨i + 1, by rw [h58, BitVec.ofNat_add], hlt, fun k hk0 => ?_, ?_,
      fun j hj hn hv => ?_⟩
    · by_cases hki : k = i
      · rw [hki, Machine.load_store]
      · have hqk := elem_toNat (p := m.load (q + 32#256)) (j := k) (by omega)
        rw [Machine.load_store_ne _ _ (by omega),
          load_kept fun j h1 h2 => hk2 j (by rw [hfree1]; omega) (by omega)]
        exact hval k (by omega)
    · rw [Machine.load_store_ne _ _ (by omega)]
      exact h64'.trans h64
    · rw [Machine.byte_store_ne _ _ (by omega), hk2 j (by rw [hfree1]; exact hj) hn]
      exact hk1 j hj hn hv

end ZkEvm
