module

public import ZkEvm.Leaf
public import ZkEvm.Observe

@[expose] public section

/-!
# The contracts' queries of a round

What `stirWithCodec` calls that the files before this one do not have: the allocation of its
result and of the buffer the Merkle decoder hashes in. Then the function, part by part
(`SExecs.append`), each part a statement about some of its statements run from any values of the
variables it does not read. The second part (`stir_points`): the points, the array of the values, the weights
of the fold point. The last part (`stir_folds`): every opened row folded at the point, the folds
put in the values.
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

/-! ## The second part: the points, the values, the weights -/

/-- Where an element is, as one sum. -/
theorem elemAddr (p : Word) (j : ℕ) :
    p + BitVec.ofNat 256 j <<< 5 + 32#256 = p + BitVec.ofNat 256 (32 * j + 32) := by
  rw [shl5, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A list of four. -/
theorem len4 {α : Type} {l : List α} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at h
  all_goals first | omega | exact ⟨_, _, _, _, rfl⟩

/-- A list of five. -/
theorem len5 {α : Type} {l : List α} (h : l.length = 5) : ∃ a b c d e, l = [a, b, c, d, e] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at h
  all_goals first | omega | exact ⟨_, _, _, _, _, rfl⟩

set_option maxHeartbeats 3200000 in
/-- The second part of `stirWithCodec`: the points are the generator to the indices, the values
are a new array, and the weights of the fold point are made ready (for a fold of four or five
variables; no weights otherwise). -/
theorem stir_points (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st toff tlen oo ol cur par com point q : Word}
    {v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32
      v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55
      v56 v57 v58 : Word}
    {ps : List EF} {Q : Flow → List Word → Machine → Prop}
    (hf : 128 ≤ free m)
    (hH : (m.load 1376#256).toNat < 256)
    (hI : v17.toNat + 32 + 32 * (m.load v17).toNat ≤ free m)
    (hq : q.toNat + 64 ≤ v17.toNat)
    (hpar : 1440 ≤ par.toNat ∧ par.toNat + 224 ≤ q.toNat)
    (h11 : v11 = par + 32#256) (h16 : v16 = par + 128#256)
    (hcnt : m.load v16 = m.load v17)
    (hpt : Arr m point (ps.map packed))
    (hp : 1440 ≤ point.toNat ∧ point.toNat + 32 + 32 * ps.length ≤ q.toNat)
    (hfold : (m.load v11).toNat = ps.length)
    (h : ∀ (w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 : Word) (m' : Machine),
      m'.load q = m.load 64#256 → m'.load (m.load 64#256) = m.load v17 →
      (∀ t, t < (m.load v17).toNat →
        (m.load (v17 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat <
            16 ^ (((m.load 1376#256).toNat + 3) / 4) ∧
          (m'.load (m.load 64#256 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat =
            (m.load (par + 96#256)).toNat ^
              (m.load (v17 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat % 2130706433) →
      m'.load (q + 32#256) = w19 → w19.toNat = free m + 32 + 32 * (m.load v17).toNat →
      m'.load w19 = m.load v17 → PrepRow m' w20 ps →
      (ps.length = 4 ∨ ps.length = 5 →
        w19.toNat + 32 + 32 * (m.load v17).toNat ≤ w20.toNat ∧ w20.toNat + 1536 ≤ free m') →
      w19.toNat + 32 + 32 * (m.load v17).toNat ≤ free m' →
      (∀ j, j < free m → ¬(64 ≤ j ∧ j < 96) → ¬(q.toNat ≤ j ∧ j < q.toNat + 64) →
        m'.byte j = m.byte j) →
      Q .next
        [st, toff, tlen, oo, ol, cur, par, com, point, q, v10, v11, v12, v13, v14, v15, v16, v17,
          v18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35,
          w36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53,
          v54, v55, v56, v57, v58] m') :
    SExecs R env ((fun_stirWithCodec.body.drop 15).take 8)
      [st, toff, tlen, oo, ol, cur, par, com, point, q, v10, v11, v12, v13, v14, v15, v16, v17,
        v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35,
        v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53,
        v54, v55, v56, v57, v58] m Q := by
  simp only [fun_stirWithCodec, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero]
  yul_run using henv
  yul_vars
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  subst h11 h16
  have e96 : (par + 96#256).toNat = par.toNat + 96 := toNat_addLit (by omega)
  have e128 : (par + 128#256).toNat = par.toNat + 128 := toNat_addLit (by omega)
  have e32 : (par + 32#256).toNat = par.toNat + 32 := toNat_addLit (by omega)
  have eq32 : (q + 32#256).toNat = q.toNat + 32 := toNat_addLit (by omega)
  refine fun_powBaseMany_spec henv hcd hf hH ⟨by omega, hI⟩ fun m1 hPlen hpts hf1 hk1 => ?_
  rw [one_one]
  yul_run using henv
  yul_vars
  have hk1a : ∀ j, j < free m → ¬(64 ≤ j ∧ j < 96) → ¬(q.toNat ≤ j ∧ j < q.toNat + 32) →
      (m1.store q (m.load 64#256)).byte j = m.byte j := fun j hj h1 h2 => by
    rw [Machine.byte_store_ne _ _ (by omega)]
    exact hk1 j hj h1
  have e1q : (m1.store q (m.load 64#256)).load q = m.load 64#256 := Machine.load_store _ _ _
  have e1f : (m1.store q (m.load 64#256)).load 64#256 = m1.load 64#256 :=
    Machine.load_store_ne _ _ (by omega)
  have e1c : (m1.store q (m.load 64#256)).load (par + 128#256) = m.load v17 :=
    (load_kept fun j h1 h2 => hk1a j (by omega) (by omega) (by omega)).trans hcnt
  have hk1b : ∀ j, ¬(q.toNat ≤ j ∧ j < q.toNat + 32) →
      (m1.store q (m.load 64#256)).byte j = m1.byte j :=
    fun j h => Machine.byte_store_ne _ _ (by omega)
  generalize hm1a : m1.store q (m.load 64#256) = m1a at *
  have hf1a : free m1a = free m + 32 + 32 * (m.load v17).toNat := by
    show (m1a.load 64#256).toNat = _
    rw [e1f]
    exact hf1
  rw [e1c]
  refine allocate_zero_spec henv hcd (by omega) fun m2 hF2 hF2b => ?_
  rw [one_one]
  intro w19 h19
  subst h19
  have hVn : (m1a.load 64#256).toNat = free m + 32 + 32 * (m.load v17).toNat := hf1a
  have hf2 : free m2 = free m + 64 + 64 * (m.load v17).toNat := by
    have := hF2.free
    omega
  have hlenV := hF2.len
  have hk2 := hF2.kept
  generalize hV : m1a.load 64#256 = V at *
  have hkA : ∀ j, j < free m1a → ¬(64 ≤ j ∧ j < 96) → ¬(q.toNat + 32 ≤ j ∧ j < q.toNat + 64) →
      (m2.store (q + 32#256) V).byte j = m1a.byte j := fun j hj h1 h2 => by
    rw [Machine.byte_store_ne _ _ (by omega)]
    exact hk2 j hj h1
  have a1 : (m2.store (q + 32#256) V).load q = m.load 64#256 :=
    (load_kept fun j h1 h2 => hkA j (by omega) (by omega) (by omega)).trans e1q
  have a2 : (m2.store (q + 32#256) V).load (m.load 64#256) = m.load v17 :=
    (load_kept fun j h1 h2 => hkA j (by omega) (by omega) (by omega)).trans
      ((load_kept fun j h1 h2 => hk1b j (by omega)).trans hPlen)
  have hPe : ∀ t, t < (m.load v17).toNat → (m.load 64#256 + BitVec.ofNat 256 t <<< 5 + 32#256).toNat =
      (m.load 64#256).toNat + 32 * t + 32 := fun t ht => elem_toNat (by omega)
  have a3 : ∀ t, t < (m.load v17).toNat →
      (m.load (v17 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat <
          16 ^ (((m.load 1376#256).toNat + 3) / 4) ∧
        ((m2.store (q + 32#256) V).load (m.load 64#256 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat =
          (m.load (par + 96#256)).toNat ^
            (m.load (v17 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat % 2130706433 :=
    fun t ht => by
      have := hPe t ht
      rw [load_kept fun j h1 h2 => hkA j (by omega) (by omega) (by omega),
        load_kept fun j h1 h2 => hk1b j (by omega)]
      exact hpts t ht
  have a4 : (m2.store (q + 32#256) V).load (q + 32#256) = V := Machine.load_store _ _ _
  have a5 : (m2.store (q + 32#256) V).load V = m.load v17 := by
    rw [Machine.load_store_ne _ _ (by omega)]
    exact hlenV
  have a6 : ∀ j, j < free m → ¬(64 ≤ j ∧ j < 96) → ¬(q.toNat ≤ j ∧ j < q.toNat + 64) →
      (m2.store (q + 32#256) V).byte j = m.byte j := fun j hj h1 h2 => by
    rw [hkA j (by omega) h1 (by omega), hk1b j (by omega)]
    exact hk1 j hj h1
  have a7 : free (m2.store (q + 32#256) V) = free m + 64 + 64 * (m.load v17).toNat := by
    show ((m2.store (q + 32#256) V).load 64#256).toNat = _
    rw [Machine.load_store_ne _ _ (by omega)]
    exact hf2
  have a8 : (m2.store (q + 32#256) V).load (par + 32#256) = m.load (par + 32#256) :=
    load_kept fun j h1 h2 => a6 j (by omega) (by omega) (by omega)
  have a9 : ∀ a, a + 32 ≤ 32 + 32 * ps.length → (point + BitVec.ofNat 256 a).toNat = point.toNat + a →
      (m2.store (q + 32#256) V).load (point + BitVec.ofNat 256 a) =
        m.load (point + BitVec.ofNat 256 a) := fun a ha e =>
    load_kept fun j h1 h2 => a6 j (by omega) (by omega) (by omega)
  have fin : ∀ (w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 : Word) (m' : Machine),
      (∀ j, j < free (m2.store (q + 32#256) V) → ¬(64 ≤ j ∧ j < 96) → m'.byte j = (m2.store (q + 32#256) V).byte j) → free (m2.store (q + 32#256) V) ≤ free m' →
      PrepRow m' w20 ps →
      (ps.length = 4 ∨ ps.length = 5 →
        V.toNat + 32 + 32 * (m.load v17).toNat ≤ w20.toNat ∧ w20.toNat + 1536 ≤ free m') →
      Q .next
        [st, toff, tlen, oo, ol, cur, par, com, point, q, v10, par + 32#256, v12, v13, v14, v15, par + 128#256, v17,
          v18, V, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35,
          w36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53,
          v54, v55, v56, v57, v58] m' :=
    fun w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 m' hk hfr hprep hw => by
      refine h V w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 m'
        ((load_kept fun j h1 h2 => hk j (by omega) (by omega)).trans a1)
        ((load_kept fun j h1 h2 => hk j (by omega) (by omega)).trans a2)
        (fun t ht => ?_)
        ((load_kept fun j h1 h2 => hk j (by omega) (by omega)).trans a4) hVn
        ((load_kept fun j h1 h2 => hk j (by omega) (by omega)).trans a5) hprep hw (by omega)
        fun j hj h1 h2 => ?_
      · have := hPe t ht
        rw [load_kept fun j h1 h2 => hk j (by omega) (by omega)]
        exact a3 t ht
      · rw [hk j (by omega) h1]
        exact a6 j hj h1 h2
  yul_run using henv
  all_goals yul_vars
  · rename_i w21 w22 _ _ _ _ h21 h22 _ h5 _ _
    rw [a8] at h21
    rw [bool_ne_zero, decide_eq_true_iff, h21] at h5
    have hl : ps.length = 5 := by rw [← hfold, h5]; rfl
    obtain ⟨p0, p1, p2, p3, p4, rfl⟩ := len5 hl
    have hp' : point.toNat + 32 + 32 * 5 ≤ q.toNat := hp.2
    have hel : ∀ j, j < 5 → m.load (point + BitVec.ofNat 256 (32 * j + 32)) =
        ([p0, p1, p2, p3, p4].map packed).getD j 0 := fun j hj => by
      rw [← elemAddr]
      exact hpt.2.2 j (by rw [List.length_map]; exact hj)
    have e1 := hel 1 (by decide)
    have e2 := hel 2 (by decide)
    have e3 := hel 3 (by decide)
    have e4 := hel 4 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd, List.map_cons, List.map_nil, List.getD_cons_succ,
      List.getD_cons_zero] at e1 e2 e3 e4
    have b1 := a9 64 (by show _ ≤ 32 + 32 * 5; omega) (toNat_addLit (by omega))
    rw [e1] at b1
    have b2 := a9 96 (by show _ ≤ 32 + 32 * 5; omega) (toNat_addLit (by omega))
    rw [e2] at b2
    have b3 := a9 128 (by show _ ≤ 32 + 32 * 5; omega) (toNat_addLit (by omega))
    rw [e3] at b3
    have b4 := a9 160 (by show _ ≤ 32 + 32 * 5; omega) (toNat_addLit (by omega))
    rw [e4] at b4
    refine memory_array_index_access_uint256_dyn_47813_spec fun _ => ?_
    rw [one_one]
    intro _ wc1 hc1
    rw [b1] at hc1
    subst hc1
    yul_run using henv
    refine memory_array_index_access_uint256_dyn_47839_spec fun _ => ?_
    rw [one_one]
    yul_vars
    intro _ wc2 hc2
    rw [b2] at hc2
    subst hc2
    yul_run using henv
    refine memory_array_index_access_uint256_dyn_53375_spec fun _ => ?_
    rw [one_one]
    yul_vars
    intro _ wc3 hc3
    rw [b3] at hc3
    subst hc3
    yul_run using henv
    refine memory_array_index_access_uint256_dyn_53360_spec fun _ => ?_
    rw [one_one]
    yul_vars
    intro _
    yul_run using henv
    rw [b4]
    have hfA : free (m2.store (q + 32#256) V) < 2 ^ 64 := by rw [a7, ← hf2]; exact hF2b
    have hfA' : ((m2.store (q + 32#256) V).load 64#256).toNat < 2 ^ 64 := hfA
    have a7' : ((m2.store (q + 32#256) V).load 64#256).toNat = free m + 64 + 64 * (m.load v17).toNat := a7
    refine fun_computeDim4EqWeights_spec henv (by omega) hfA fun m3 hsrc h64 hmem hk3 => ?_
    rw [one_one]
    have hf3 : free m3 = free (m2.store (q + 32#256) V) + 512 := by
      show (m3.load 64#256).toNat = _
      rw [h64]
      exact toNat_addLit (by omega)
    have hf3' : (m3.load 64#256).toNat = free (m2.store (q + 32#256) V) + 512 := hf3
    yul_run using henv
    all_goals yul_vars
    · rename_i wsrc hsrc' _ _ _ _ _
      subst hsrc'
      refine fun_prepareRowWeights_spec (by omega) (by omega) ⟨by omega, by omega⟩
        fun m4 hrow h64' hk4 => ?_
      rw [one_one]
      intro wptr hptr
      subst hptr
      have hf4 : free m4 = free m3 + 1536 := by
        show (m4.load 64#256).toNat = _
        rw [h64']
        exact toNat_addLit (by omega)
      yul_run
      yul_vars
      rename_i wa wb ha hb
      subst ha hb
      exact fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m4
        (fun j hj hn => by rw [hk4 j hn (by omega), hk3 j hn (by omega)]) (by omega)
        ⟨fun a b c d hh => absurd (congrArg List.length hh) (by simp),
          fun a b c d e hh => by
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : p0 = a ∧ p1 = b ∧ p2 = c ∧ p3 = d ∧ p4 = e := by
              simpa using hh
            exact rowW_of hsrc hrow⟩
        (fun _ => ⟨by omega, by omega⟩)
    · rename_i h0 hx
      rw [h0] at hx
      exact absurd hx (by decide)
  · rename_i _ _ w20 _ w21 w22 _ _ h21 h22 hz22 hn5
    rw [a8] at h21
    rw [bool_ne_zero, decide_eq_true_iff] at hz22
    rw [h22] at hz22
    have hz22' : Evm.bool _ = 0 := hz22
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz22' hn5
    have hl4 : ps.length ≠ 4 := fun e => hz22' (BitVec.eq_of_toNat_eq (by rw [h21, hfold, e]; rfl))
    have hl5 : ps.length ≠ 5 := fun e => hn5 (BitVec.eq_of_toNat_eq (by rw [h21, hfold, e]; rfl))
    exact fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => rfl) (Nat.le_refl _)
      ⟨fun p0 p1 p2 p3 e => absurd (by rw [e]; rfl) hl4,
        fun p0 p1 p2 p3 p4 e => absurd (by rw [e]; rfl) hl5⟩
      (fun hc => absurd hc (by omega))
  · rename_i w21 w22 _ _ _ _ h21 h22 hz22 _ _
    rw [a8] at h21
    have hz' : w22 ≠ 0 := by
      have hz'' : Evm.bool (decide (w22 = 0)) = 0 := hz22
      rw [bool_eq_zero, decide_eq_false_iff_not] at hz''
      exact hz''
    rw [h22, bool_ne_zero, decide_eq_true_iff, h21] at hz'
    have hl : ps.length = 4 := by rw [← hfold, hz']; rfl
    obtain ⟨p0, p1, p2, p3, rfl⟩ := len4 hl
    have hp' : point.toNat + 32 + 32 * 4 ≤ q.toNat := hp.2
    have hel : ∀ j, j < 4 → m.load (point + BitVec.ofNat 256 (32 * j + 32)) =
        ([p0, p1, p2, p3].map packed).getD j 0 := fun j hj => by
      rw [← elemAddr]
      exact hpt.2.2 j (by rw [List.length_map]; exact hj)
    have e0 := hel 0 (by decide)
    have e1 := hel 1 (by decide)
    have e2 := hel 2 (by decide)
    have e3 := hel 3 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd, List.map_cons, List.map_nil, List.getD_cons_succ,
      List.getD_cons_zero] at e0 e1 e2 e3
    have b0 := a9 32 (by show _ ≤ 32 + 32 * 4; omega) (toNat_addLit (by omega))
    rw [e0] at b0
    have b1 := a9 64 (by show _ ≤ 32 + 32 * 4; omega) (toNat_addLit (by omega))
    rw [e1] at b1
    have b2 := a9 96 (by show _ ≤ 32 + 32 * 4; omega) (toNat_addLit (by omega))
    rw [e2] at b2
    have b3 := a9 128 (by show _ ≤ 32 + 32 * 4; omega) (toNat_addLit (by omega))
    rw [e3] at b3
    refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
    rw [one_one]
    intro _ wc0 hc0
    rw [b0] at hc0
    subst hc0
    yul_run using henv
    refine memory_array_index_access_uint256_dyn_47813_spec fun _ => ?_
    rw [one_one]
    yul_vars
    intro _ wc1 hc1
    rw [b1] at hc1
    subst hc1
    yul_run using henv
    refine memory_array_index_access_uint256_dyn_47839_spec fun _ => ?_
    rw [one_one]
    yul_vars
    intro _ wc2 hc2
    rw [b2] at hc2
    subst hc2
    yul_run using henv
    refine memory_array_index_access_uint256_dyn_53375_spec fun _ => ?_
    rw [one_one]
    yul_vars
    intro _
    yul_run using henv
    rw [b3]
    have hfA : free (m2.store (q + 32#256) V) < 2 ^ 64 := by rw [a7, ← hf2]; exact hF2b
    have hfA' : ((m2.store (q + 32#256) V).load 64#256).toNat < 2 ^ 64 := hfA
    have a7' : ((m2.store (q + 32#256) V).load 64#256).toNat = free m + 64 + 64 * (m.load v17).toNat := a7
    refine fun_computeDim4EqWeights_spec henv (by omega) hfA fun m3 hsrc h64 hmem hk3 => ?_
    rw [one_one]
    have hf3 : free m3 = free (m2.store (q + 32#256) V) + 512 := by
      show (m3.load 64#256).toNat = _
      rw [h64]
      exact toNat_addLit (by omega)
    have hf3' : (m3.load 64#256).toNat = free (m2.store (q + 32#256) V) + 512 := hf3
    yul_run using henv
    all_goals yul_vars
    · rename_i wsrc hsrc' _ _ _ _ _
      subst hsrc'
      refine fun_prepareRowWeights_spec (by omega) (by omega) ⟨by omega, by omega⟩
        fun m4 hrow h64' hk4 => ?_
      rw [one_one]
      intro wptr hptr
      subst hptr
      have hf4 : free m4 = free m3 + 1536 := by
        show (m4.load 64#256).toNat = _
        rw [h64']
        exact toNat_addLit (by omega)
      yul_run
      yul_vars
      rename_i wa wb ha hb
      subst ha hb
      exact fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m4
        (fun j hj hn => by rw [hk4 j hn (by omega), hk3 j hn (by omega)]) (by omega)
        ⟨fun a b c d hh => by
            obtain ⟨rfl, rfl, rfl, rfl⟩ : p0 = a ∧ p1 = b ∧ p2 = c ∧ p3 = d := by simpa using hh
            exact rowW_of hsrc hrow,
          fun a b c d e hh => absurd (congrArg List.length hh) (by simp)⟩
        (fun _ => ⟨by omega, by omega⟩)
    · rename_i h0 hx
      rw [h0] at hx
      exact absurd hx (by decide)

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
