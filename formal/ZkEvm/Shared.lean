module

public import ZkEvm.Selector

@[expose] public section

/-!
# The weights' shared context

The contracts compute a statement's factor that does not depend on its selectors, `eq` or the
next-row polynomial of its point and the end of the folding point, once for each point: the
context keeps an entry for each pointer it has seen, with flags that say which of the two values
it holds. `Shared` is what the entries must satisfy for the kept values to be right, and
`fun_sharedCommon_spec` says `sharedCommon` returns the Lean verifier's value and keeps `Shared`.
An entry not yet in use must have its flags zero: `Shared.unused`.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The middle running value is `eq` of the first coordinates. -/
theorem nextAt_eq (xs ys : List EF) : ∀ k, k ≤ xs.length → k ≤ ys.length →
    (nextAt xs ys k).2.1 =
      prod ((List.zipWith (fun x y => x * y + (1 - x) * (1 - y)) xs ys).take k) := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro h1 h2
    rw [eqPoly_take xs ys (by omega) (by omega), ← ih (by omega) (by omega)]
    rfl

/-- The weights' shared context in the memory: `es` are its entries, the first `cnt` of them in
use. An entry in use points at a statement's point, below `lo`, and holds `eq` or the next-row
polynomial of that point and the end of `ys` once its flag says so. -/
structure Shared (m : Machine) (ctx C : Word) (ys : List EF) (es : List Word) (cnt lo : ℕ) :
    Prop where
  ptr : m.load (ctx + 64#256) = C
  arr : Arr m C es
  count : m.load (ctx + 96#256) = BitVec.ofNat 256 cnt
  le : cnt ≤ es.length
  lo96 : 96 ≤ lo
  ctxb : lo ≤ ctx.toNat ∧ ctx.toNat + 128 ≤ free m
  arrb : lo ≤ C.toNat ∧ C.toNat + 32 + 32 * es.length ≤ free m ∧
    (ctx.toNat + 128 ≤ C.toNat ∨ C.toNat + 32 + 32 * es.length ≤ ctx.toNat + 64)
  ent : ∀ i, i < es.length → lo ≤ (es.getD i 0).toNat ∧ (es.getD i 0).toNat + 128 ≤ free m ∧
    ((es.getD i 0).toNat + 128 ≤ ctx.toNat + 64 ∨ ctx.toNat + 128 ≤ (es.getD i 0).toNat) ∧
    ((es.getD i 0).toNat + 128 ≤ C.toNat ∨ C.toNat + 32 + 32 * es.length ≤ (es.getD i 0).toNat)
  disj : ∀ i j, i < j → j < es.length → (es.getD i 0).toNat + 128 ≤ (es.getD j 0).toNat ∨
    (es.getD j 0).toNat + 128 ≤ (es.getD i 0).toNat
  used : ∀ i, i < cnt → ∃ xs : List EF, Arr m (m.load (es.getD i 0)) (xs.map packed) ∧
    96 ≤ (m.load (es.getD i 0)).toNat ∧ (m.load (es.getD i 0)).toNat + 32 + 32 * xs.length ≤ lo ∧
    (m.load (es.getD i 0 + 96#256) &&& 1#256 ≠ 0 → m.load (es.getD i 0 + 32#256) =
      packed (eqPoly xs (ys.drop (ys.length - xs.length)))) ∧
    (m.load (es.getD i 0 + 96#256) &&& 2#256 ≠ 0 → m.load (es.getD i 0 + 64#256) =
      packed (nextMle xs (ys.drop (ys.length - xs.length))))
  unused : ∀ i, cnt ≤ i → i < es.length → m.load (es.getD i 0 + 96#256) = 0

/-- The context after one entry and the count are written, and the memory above the free pointer
with it. -/
theorem Shared.upd {m' : Machine} {ctx C : Word} {ys : List EF} {es : List Word}
    {cnt cnt' lo k : ℕ} (hS : Shared m ctx C ys es cnt lo) (hk : k < es.length)
    (hc : cnt' = cnt ∧ k < cnt ∨ cnt' = cnt + 1 ∧ k = cnt)
    (hf : free m ≤ free m')
    (hm : ∀ i, 96 ≤ i → i < free m →
      ¬((es.getD k 0).toNat ≤ i ∧ i < (es.getD k 0).toNat + 128) →
      ¬(ctx.toNat + 96 ≤ i ∧ i < ctx.toNat + 128) → m'.byte i = m.byte i)
    (hcount : m'.load (ctx + 96#256) = BitVec.ofNat 256 cnt')
    {xs : List EF} (hX : Arr m (m'.load (es.getD k 0)) (xs.map packed))
    (hXb : 96 ≤ (m'.load (es.getD k 0)).toNat ∧
      (m'.load (es.getD k 0)).toNat + 32 + 32 * xs.length ≤ lo)
    (h1 : m'.load (es.getD k 0 + 96#256) &&& 1#256 ≠ 0 → m'.load (es.getD k 0 + 32#256) =
      packed (eqPoly xs (ys.drop (ys.length - xs.length))))
    (h2 : m'.load (es.getD k 0 + 96#256) &&& 2#256 ≠ 0 → m'.load (es.getD k 0 + 64#256) =
      packed (nextMle xs (ys.drop (ys.length - xs.length)))) :
    Shared m' ctx C ys es cnt' lo := by
  obtain ⟨hctx1, hctx2⟩ := hS.ctxb
  obtain ⟨harr1, harr2, harr3⟩ := hS.arrb
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hS.ent k hk
  have hl := hS.lo96
  have ht0 : free m < 2 ^ 256 := (m.load 64#256).isLt
  have hle := hS.le
  have t64 := toNat_addLit (a := ctx) (k := 64) (by omega)
  have t96 := toNat_addLit (a := ctx) (k := 96) (by omega)
  have hother : ∀ i, i < es.length → i ≠ k →
      (es.getD i 0).toNat + 128 ≤ (es.getD k 0).toNat ∨
        (es.getD k 0).toNat + 128 ≤ (es.getD i 0).toNat := fun i hi hik => by
    rcases Nat.lt_or_gt_of_ne hik with h | h
    · exact hS.disj i k h hk
    · exact (hS.disj k i h hi).symm
  have hkeep : ∀ i, i < es.length → i ≠ k → ∀ o, o ≤ 96 →
      m'.load (es.getD i 0 + BitVec.ofNat 256 o) = m.load (es.getD i 0 + BitVec.ofNat 256 o) :=
    fun i hi hik o ho => by
      obtain ⟨hi1, hi2, hi3, hi4⟩ := hS.ent i hi
      have := hother i hi hik
      have tno := toNat_addLit (a := es.getD i 0) (k := o) (by omega)
      exact load_kept fun j j1 j2 => hm j (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, hcount, by omega, hl, ⟨hctx1, by omega⟩, ⟨harr1, by omega, harr3⟩,
    fun i hi => ?_, hS.disj, fun i hi => ?_, fun i h1 h2 => ?_⟩
  · rw [load_kept fun j j1 j2 => hm j (by omega) (by omega) (by omega) (by omega)]
    exact hS.ptr
  · exact Arr.same hS.arr fun j j1 j2 => hm j (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨hi1, hi2, hi3, hi4⟩ := hS.ent i hi
    exact ⟨hi1, by omega, hi3, hi4⟩
  · by_cases hik : i = k
    · subst hik
      exact ⟨xs, Arr.same hX fun j j1 j2 => hm j (by omega)
        (by rw [List.length_map] at j2; omega) (by rw [List.length_map] at j2; omega)
        (by rw [List.length_map] at j2; omega), hXb.1, hXb.2, h1, h2⟩
    · have hic : i < cnt := by omega
      obtain ⟨zs, hz1, hz2, hz3, hz4, hz5⟩ := hS.used i hic
      have e0 := hkeep i (by omega) hik 0 (by omega)
      have e32 := hkeep i (by omega) hik 32 (by omega)
      have e64 := hkeep i (by omega) hik 64 (by omega)
      have e96 := hkeep i (by omega) hik 96 (by omega)
      rw [show es.getD i 0 + BitVec.ofNat 256 0 = es.getD i 0 from BitVec.add_zero _] at e0
      rw [e0]
      refine ⟨zs, Arr.same hz1 fun j j1 j2 => hm j (by omega)
        (by rw [List.length_map] at j2; omega) (by rw [List.length_map] at j2; omega)
        (by rw [List.length_map] at j2; omega), hz2, hz3, ?_, ?_⟩
      · rw [show (96#256 : Word) = BitVec.ofNat 256 96 from rfl,
          show (32#256 : Word) = BitVec.ofNat 256 32 from rfl, e96, e32]
        exact hz4
      · rw [show (96#256 : Word) = BitVec.ofNat 256 96 from rfl,
          show (64#256 : Word) = BitVec.ofNat 256 64 from rfl, e96, e64]
        exact hz5
  · have e96 := hkeep i h2 (by omega) 96 (by omega)
    rw [show (96#256 : Word) = BitVec.ofNat 256 96 from rfl, e96]
    exact hS.unused i (by omega) h2

/-- The first flag's bit leaves the second's. -/
theorem or1_and2 (f : Word) : (f ||| 1#256) &&& 2#256 = f &&& 2#256 := by
  rw [BitVec.and_comm, BitVec.and_or_distrib_left, show (2#256 : Word) &&& 1#256 = 0#256 from rfl,
    BitVec.or_zero, BitVec.and_comm]

/-- The memory holds one list of field elements at a pointer. -/
theorem Arr.inj {p : Word} {xs zs : List EF} (h1 : Arr m p (xs.map packed))
    (h2 : Arr m p (zs.map packed)) : xs = zs := by
  have hl : xs.length = zs.length := by
    have a := h1.1
    have b := h2.1
    rw [List.length_map] at a b
    omega
  refine List.ext_getElem hl fun j j1 j2 => ?_
  have a := h1.at j1
  have b := h2.at j2
  rw [a] at b
  have := packed_inj b
  rwa [List.getD_eq_getElem _ _ j1, List.getD_eq_getElem _ _ j2] at this

set_option maxHeartbeats 2000000 in
/-- The end of `sharedCommon`, from the entry found. -/
theorem shared_tail (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {st point ctx C pP isNext : Word} {xs ys : List EF} {es : List Word}
    {cnt lo k : ℕ} {x3 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 : Word}
    {Q : Flow → List Word → Machine → Prop}
    (hS : Shared m ctx C ys es cnt lo) (hk : k < cnt) (hpe : m.load (es.getD k 0) = pP)
    (hpP : m.load (st + 32#256) = pP) (hnx : m.load (st + 128#256) = isNext)
    (hX : Arr m pP (xs.map packed)) (hY : Arr m point (ys.map packed))
    (hst : 96 ≤ st.toNat ∧ st.toNat + 160 ≤ lo)
    (hxp : 96 ≤ pP.toNat ∧ pP.toNat + 32 + 32 * xs.length ≤ lo)
    (hyp : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * ys.length ≤ lo)
    (h : ∀ f l' m', l'.getD 3 0 = packed (if isNext = 0 then
        eqPoly xs (ys.drop (ys.length - xs.length))
        else nextMle xs (ys.drop (ys.length - xs.length))) →
      Shared m' ctx C ys es cnt lo → free m ≤ free m' →
      (∀ i, 96 ≤ i → i < free m →
        ¬((es.getD k 0).toNat ≤ i ∧ i < (es.getD k 0).toNat + 128) → m'.byte i = m.byte i) →
      Q f l' m') :
    SExecs R env (fun_sharedCommon.body.drop 6)
      [st, point, ctx, x3, pP, BitVec.ofNat 256 k, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25] m Q := by
  obtain ⟨hctx1, hctx2⟩ := hS.ctxb
  obtain ⟨harr1, harr2, harr3⟩ := hS.arrb
  have hle := hS.le
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hS.ent k (by omega)
  have hl := hS.lo96
  have ht0 : free m < 2 ^ 256 := (m.load 64#256).isLt
  obtain ⟨zs, hz1, hz2, hz3, hz4, hz5⟩ := hS.used k hk
  rw [hpe] at hz1 hz2 hz3
  obtain rfl := hX.inj hz1
  have hCl : (m.load C).toNat = es.length := hS.arr.1
  have hCe : m.load (C + BitVec.ofNat 256 k <<< 5 + 32#256) = es.getD k 0 :=
    hS.arr.2.2 k (by omega)
  have tk : (BitVec.ofNat 256 k : Word).toNat = k := ofNat_toNat_lt (by omega)
  simp only [fun_sharedCommon, List.drop_succ_cons, List.drop_zero]
  yul_run using henv
  yul_vars
  rw [hS.ptr]
  refine index_dyn_spec fun _ => ?_
  rw [one_one, hCe]
  intro _ w8 h8
  subst h8
  yul_run using henv
  all_goals yul_vars
  · rename_i w9 w14 _ hnz h9 _ hfl _ h14 _
    subst h9 h14
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, hnx] at hnz
    rw [bool_ne_zero, decide_eq_true_iff] at hfl
    have hxl : (m.load pP).toNat = xs.length := by rw [hX.1, List.length_map]
    have hyl : (m.load point).toNat = ys.length := by rw [hY.1, List.length_map]
    refine checked_sub_spec fun hsub => ?_
    rw [one_one]
    intro w11 h11
    rw [hxl, hyl] at hsub
    have e11 : w11 = BitVec.ofNat 256 (ys.length - xs.length) := by
      apply BitVec.eq_of_toNat_eq
      rw [h11, BitVec.toNat_sub, hxl, hyl, ofNat_toNat_lt (by omega)]
      have := (m.load point).isLt
      omega
    clear h11
    subst e11
    yul_run using henv
    all_goals yul_vars
    rotate_left
    · rename_i hz hv _
      rw [bool_eq_zero, decide_eq_false_iff_not] at hv
      exact absurd hz hv
    rename_i w14 w15 w16 _ h14 h15 _ _ h16
    subst h14 h16
    refine checked_sub_spec fun _ => ?_
    rw [one_one]
    yul_run using henv
    yul_vars
    rename_i w12 h12 _ _ _ _ w15' w13 h13 w17 w18z h18z w18 h18 h15' _ h17
    subst h12 h17 h13 h18
    clear h15'
    have hdl : (ys.drop (ys.length - xs.length)).length = xs.length := by
      rw [List.length_drop]
      omega
    have hxk : ∀ j, j < xs.length → m.load (pP + BitVec.ofNat 256 j <<< 5 + 32#256) =
        packed (xs.getD j 0) := fun j hj => by
      rw [elemAddr]
      exact hX.at hj
    have hyk : ∀ j, j < xs.length →
        m.load (point + BitVec.ofNat 256 (ys.length - xs.length + j) <<< 5 + 32#256) =
        packed ((ys.drop (ys.length - xs.length)).getD j 0) := fun j hj => by
      rw [elemAddr, getD_drop']
      exact hY.at (by omega)
    refine SExecs.loop ?_
    refine STurns.inv (fun l m' => ∃ (j : ℕ) (sa ea pa : EF) (y19 y20 y21 y22 y23 : Word),
      l = [st, point, ctx, x3, pP, BitVec.ofNat 256 k, x6, x7, es.getD k 0,
        es.getD k 0 + 96#256, m.load point, BitVec.ofNat 256 (ys.length - xs.length), packed sa,
        packed ea, m.load point, w15', m.load pP, packed pa, BitVec.ofNat 256 j, y19, y20, y21,
        y22, y23, x24, x25] ∧
      nextAt xs (ys.drop (ys.length - xs.length)) j = (sa, ea, pa) ∧ j ≤ xs.length ∧ m' = m)
      ?_ ?_
    · exact ⟨0, 0, 1, 1, x19, x20, x21, x22, x23, by rw [packed_zero, packed_one], rfl,
        Nat.zero_le _, rfl⟩
    rintro l m2 ⟨j, sa, ea, pa, y19, y20, y21, y22, y23, rfl, hN, hjn, rfl⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i hc
      exact absurd hc (by decide)
    · rename_i _ hbr
      rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not,
        BitVec.lt_def, hxl, ofNat_toNat_lt (by omega)] at hbr
      have hje : j = xs.length := by omega
      subst hje
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      intro w24 h24
      subst h24
      yul_run using henv
      yul_vars
      rename_i w3 _ _ _ _ _ h3
      have t32 := toNat_addLit (a := es.getD k 0) (k := 32) (by omega)
      have t64 := toNat_addLit (a := es.getD k 0) (k := 64) (by omega)
      have t96 := toNat_addLit (a := es.getD k 0) (k := 96) (by omega)
      have c96 := toNat_addLit (a := ctx) (k := 96) (by omega)
      generalize hm' : ((m2.store (es.getD k 0 + 32#256) (packed ea)).store
        (es.getD k 0 + 64#256) (packed (sa + pa))).store (es.getD k 0 + 96#256) 3#256 = m'
        at h3 ⊢
      have l0 : m'.load (es.getD k 0) = pP := by
        rw [← hm', Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store_ne _ _ (by omega), hpe]
      have l32 : m'.load (es.getD k 0 + 32#256) = packed ea := by
        rw [← hm', Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store]
      have l64 : m'.load (es.getD k 0 + 64#256) = packed (sa + pa) := by
        rw [← hm', Machine.load_store_ne _ _ (by omega), Machine.load_store]
      have hb : ∀ i, ¬((es.getD k 0).toNat ≤ i ∧ i < (es.getD k 0).toNat + 128) →
          m'.byte i = m2.byte i := fun i hi => by
        rw [← hm', Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
          Machine.byte_store_ne _ _ (by omega)]
      have n64 : (64#256 : Word).toNat = 64 := rfl
      have hfr : free m' = free m2 :=
        congrArg BitVec.toNat (load_kept fun i i1 i2 => hb i (by omega))
      have hea : ea = eqPoly xs (ys.drop (ys.length - xs.length)) := by
        have e := nextAt_eq xs (ys.drop (ys.length - xs.length)) xs.length (le_refl _)
          (by omega)
        rw [hN, List.take_of_length_le (by rw [List.length_zipWith]; omega)] at e
        exact e
      have hsp : sa + pa = nextMle xs (ys.drop (ys.length - xs.length)) := by
        have e := nextAt_full xs (ys.drop (ys.length - xs.length)) hdl.symm
        rw [hN] at e
        exact e
      rw [h3, l64]
      refine h _ _ m' (by rw [ite_eq_right hnz, hsp]; rfl)
        (hS.upd (k := k) (xs := xs) (by omega) (Or.inl ⟨rfl, hk⟩) (by omega)
          (fun i _ _ i3 _ => hb i i3) ?_ (by rw [l0]; exact hX) (by rw [l0]; exact hxp)
          (fun _ => by rw [l32, hea]) fun _ => by rw [l64, hsp]) (by omega)
        fun i _ _ i3 => hb i i3
      rw [load_kept fun i i1 i2 => hb i (by omega)]
      exact hS.count
    · rename_i _ hlt
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
        BitVec.lt_def, hxl, ofNat_toNat_lt (by omega)] at hlt
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _ w19 h19
      rw [hxk j hlt] at h19
      subst h19
      yul_run using henv
      yul_vars
      refine checked_add_spec fun _ => ?_
      rw [one_one, ← BitVec.ofNat_add]
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      rw [hyk j hlt]
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      intro w20 h20
      subst h20
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      rw [hxk j hlt]
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      intro w21 h21
      subst h21
      yul_run using henv
      yul_vars
      refine checked_add_spec fun _ => ?_
      rw [one_one, ← BitVec.ofNat_add]
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      rw [hyk j hlt]
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      intro w22 h22
      subst h22
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      intro w23 h23
      subst h23
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      intro w12 h12
      subst h12
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      refine usr_subLanes_48210_spec ?_
      rw [one_one, ← packed_one, subW_packed]
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      intro w13 h13
      subst h13
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      intro w17 h17
      subst h17
      yul_run using henv
      yul_vars
      rename_i wk hwk
      rw [← BitVec.ofNat_add] at hwk
      subst hwk
      refine fun _ => ⟨j + 1, _, _, _, _, _, _, _, _, rfl, ?_, by omega, trivial⟩
      rw [nextAt, hN]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show _ = _
        ring
      · show _ = _
        ring
      · rfl
  · rename_i w9 w3 _ hnz h9 _ hfl _ h3
    subst h9 h3
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, hnx] at hnz
    rw [bool_eq_zero, decide_eq_false_iff_not] at hfl
    refine h _ _ m ?_ hS (le_refl _) fun _ _ _ _ => rfl
    show m.load (es.getD k 0 + 64#256) = _
    rw [ite_eq_right hnz]
    exact hz5 hfl
  · rename_i w25 _ hnz h25 _ hfl
    subst h25
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      hnx] at hnz
    refine fun_statementCommon_spec henv hcd hf hpP hnx hX hY (by omega) (by omega) (by omega)
      fun hlen m1 hf1 hk1 => ?_
    rw [one_one]
    yul_run using henv
    yul_vars
    rename_i w3 _ _ _ _ h3
    rw [ite_eq_left hnz] at h3 ⊢
    generalize hV : packed (eqPoly xs (ys.drop (ys.length - xs.length))) = V at h3 ⊢
    have t32 := toNat_addLit (a := es.getD k 0) (k := 32) (by omega)
    have t64 := toNat_addLit (a := es.getD k 0) (k := 64) (by omega)
    have t96 := toNat_addLit (a := es.getD k 0) (k := 96) (by omega)
    have c96 := toNat_addLit (a := ctx) (k := 96) (by omega)
    have e1 : (m1.store (es.getD k 0 + 32#256) V).load (es.getD k 0 + 96#256) =
        m.load (es.getD k 0 + 96#256) := by
      rw [Machine.load_store_ne _ _ (by omega)]
      exact load_kept fun i i1 i2 => hk1 i (by omega) (by omega)
    rw [e1] at h3 ⊢
    have l0 : ((m1.store (es.getD k 0 + 32#256) V).store (es.getD k 0 + 96#256)
        (m.load (es.getD k 0 + 96#256) ||| 1#256)).load (es.getD k 0) = pP := by
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), ← hpe]
      exact load_kept fun i i1 i2 => hk1 i (by omega) (by omega)
    have l64 : ((m1.store (es.getD k 0 + 32#256) V).store (es.getD k 0 + 96#256)
        (m.load (es.getD k 0 + 96#256) ||| 1#256)).load (es.getD k 0 + 64#256) =
        m.load (es.getD k 0 + 64#256) := by
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact load_kept fun i i1 i2 => hk1 i (by omega) (by omega)
    generalize hm' : (m1.store (es.getD k 0 + 32#256) V).store (es.getD k 0 + 96#256)
      (m.load (es.getD k 0 + 96#256) ||| 1#256) = m' at h3 l0 l64 ⊢
    have l32 : m'.load (es.getD k 0 + 32#256) = V := by
      rw [← hm', Machine.load_store_ne _ _ (by omega), Machine.load_store]
    have l96 : m'.load (es.getD k 0 + 96#256) = m.load (es.getD k 0 + 96#256) ||| 1#256 := by
      rw [← hm', Machine.load_store]
    have hb : ∀ i, ¬((es.getD k 0).toNat ≤ i ∧ i < (es.getD k 0).toNat + 128) →
        m'.byte i = m1.byte i := fun i hi => by
      rw [← hm', Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
    have n64 : (64#256 : Word).toNat = 64 := rfl
    have hfr : free m' = free m1 :=
      congrArg BitVec.toNat (load_kept fun i i1 i2 => hb i (by omega))
    rw [h3, l32]
    refine h _ _ m' (by rw [ite_eq_left hnz, ← hV]; rfl)
      (hS.upd (k := k) (xs := xs) (by omega) (Or.inl ⟨rfl, hk⟩) (by omega)
        (fun i i1 i2 i3 _ => by rw [hb i i3]; exact hk1 i i2 (by omega)) ?_ (by rw [l0]; exact hX)
        (by rw [l0]; exact hxp) (fun _ => by rw [l32, hV]) fun hfl => ?_) (by omega)
      fun i i1 i2 i3 => by rw [hb i i3]; exact hk1 i i2 (by omega)
    · rw [load_kept fun i i1 i2 => (hb i (by omega)).trans (hk1 i (by omega) (by omega))]
      exact hS.count
    · rw [l96, or1_and2] at hfl
      rw [l64]
      exact hz5 hfl
  · rename_i w25 w3 _ hnz h25 _ hfl _ h3
    subst h25 h3
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      hnx] at hnz
    rw [bool_eq_zero, decide_eq_false_iff_not] at hfl
    refine h _ _ m ?_ hS (le_refl _) fun _ _ _ _ => rfl
    show m.load (es.getD k 0 + 32#256) = _
    rw [ite_eq_left hnz]
    exact hz4 hfl

set_option maxHeartbeats 2000000 in
/-- `sharedCommon`: `statementCommon`, kept in the context by the statement's point. The first
time it is asked for a point it takes the next entry. -/
theorem fun_sharedCommon_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {st point ctx C pP isNext : Word} {xs ys : List EF} {es : List Word}
    {cnt lo : ℕ} {Q : List Word → Machine → Prop}
    (hS : Shared m ctx C ys es cnt lo)
    (hpP : m.load (st + 32#256) = pP) (hnx : m.load (st + 128#256) = isNext)
    (hX : Arr m pP (xs.map packed)) (hY : Arr m point (ys.map packed))
    (hst : 96 ≤ st.toNat ∧ st.toNat + 160 ≤ lo)
    (hxp : 96 ≤ pP.toNat ∧ pP.toNat + 32 + 32 * xs.length ≤ lo)
    (hyp : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * ys.length ≤ lo)
    (h : ∀ m' cnt', Shared m' ctx C ys es cnt' lo → cnt ≤ cnt' → free m ≤ free m' →
      (∀ i, 96 ≤ i → i < free m → ¬(ctx.toNat + 96 ≤ i ∧ i < ctx.toNat + 128) →
        (∀ j, j < es.length →
          ¬((es.getD j 0).toNat ≤ i ∧ i < (es.getD j 0).toNat + 128)) → m'.byte i = m.byte i) →
      Q [packed (if isNext = 0 then eqPoly xs (ys.drop (ys.length - xs.length))
        else nextMle xs (ys.drop (ys.length - xs.length)))] m') :
    SCall R env fun_sharedCommon [st, point, ctx] m Q := by
  obtain ⟨hctx1, hctx2⟩ := hS.ctxb
  obtain ⟨harr1, harr2, harr3⟩ := hS.arrb
  have hle := hS.le
  have hl := hS.lo96
  have ht0 : free m < 2 ^ 256 := (m.load 64#256).isLt
  have hCl : (m.load C).toNat = es.length := hS.arr.1
  have hCb := hS.arr.2.1
  refine SCall.intro ?_
  rw [← List.take_append_drop 6 fun_sharedCommon.body]
  refine SExecs.append _ ?_
  generalize hK : andThen R env (List.drop 6 fun_sharedCommon.body) _ = K
  simp only [fun_sharedCommon, List.take_succ_cons, List.take_zero, Nat.reduceSub,
    List.reduceReplicate, List.cons_append, List.nil_append]
  have fin : ∀ (m' : Machine) (cnt' j : ℕ) (y6 : Word), Shared m' ctx C ys es cnt' lo →
      cnt ≤ cnt' → j < cnt' → m'.load (es.getD j 0) = pP →
      (∀ i, ¬(ctx.toNat + 96 ≤ i ∧ i < ctx.toNat + 128) →
        ¬((es.getD j 0).toNat ≤ i ∧ i < (es.getD j 0).toNat + 128) → m'.byte i = m.byte i) →
      K .next [st, point, ctx, 0, pP, BitVec.ofNat 256 j, y6, ctx + 96#256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] m' := by
    intro m' cnt' j y6 hS' hcc hj hpe hb
    subst hK
    rw [andThen_next]
    have hle' := hS'.le
    obtain ⟨hj1, hj2, hj3, hj4⟩ := hS.ent j (by omega)
    have n64 : (64#256 : Word).toNat = 64 := rfl
    have hfr : free m' = free m :=
      congrArg BitVec.toNat (load_kept fun i i1 i2 => hb i (by omega) (by omega))
    have t32 := toNat_addLit (a := st) (k := 32) (by omega)
    have t128 := toNat_addLit (a := st) (k := 128) (by omega)
    have hkeep : ∀ i, i < lo → m'.byte i = m.byte i := fun i hi => hb i (by omega) (by omega)
    refine shared_tail (isNext := isNext) (xs := xs) henv hcd (by omega) hS' hj hpe
      (by rw [load_kept fun i i1 i2 => hkeep i (by omega)]; exact hpP)
      (by rw [load_kept fun i i1 i2 => hkeep i (by omega)]; exact hnx)
      (Arr.same hX fun i i1 i2 => hkeep i (by rw [List.length_map] at i2; omega))
      (Arr.same hY fun i i1 i2 => hkeep i (by rw [List.length_map] at i2; omega))
      hst hxp hyp fun f l' m'' hl hS'' hfr'' hun => ?_
    show Q [l'.getD 3 0] m''
    rw [hl]
    refine h m'' cnt' hS'' hcc (by omega) fun i i1 i2 i3 i4 => ?_
    rw [hun i i1 (by omega) (i4 j (by omega))]
    exact hb i i3 (i4 j (by omega))
  yul_run using henv
  yul_vars
  rename_i w4 w5z _ w5 h5 _ h4
  subst h5 h4
  rw [hpP]
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (j : ℕ) (y6 : Word),
    l = [st, point, ctx, 0, pP, BitVec.ofNat 256 j, y6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧ j ≤ cnt ∧ m' = m) ?_ ?_
  · exact ⟨0, 0, rfl, Nat.zero_le _, rfl⟩
  rintro l m1 ⟨j, y6, rfl, hj, rfl⟩
  have tj : (BitVec.ofNat 256 j : Word).toNat = j := ofNat_toNat_lt (by omega)
  have tcn : (BitVec.ofNat 256 cnt : Word).toNat = cnt := ofNat_toNat_lt (by omega)
  yul_run using henv
  all_goals yul_vars
  · rename_i hc _ _ _ _ _
    exact absurd hc (by decide)
  · rename_i hc _ _ _ _
    exact absurd hc (by decide)
  · rename_i w6 _ h6 hlt _
    subst h6
    rw [bool_ne_zero, decide_eq_true_iff, hS.count, BitVec.lt_def, tj, tcn] at hlt
    rw [hS.ptr]
    refine index_dyn_spec fun _ => ?_
    rw [one_one, hS.arr.2.2 j (by omega)]
    yul_run using henv
    all_goals yul_vars
    · rename_i _ w6 h6 w7 hbrk h7 _ heq _
      rw [h7, bool_ne_zero, decide_eq_true_iff, hS.count] at heq
      have := congrArg BitVec.toNat heq
      rw [tj, tcn] at this
      omega
    · rename_i _ w6 h6 w7 hbrk h7 _ _
      rw [h6, bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not,
        bool_eq_zero, decide_eq_false_iff_not, not_not] at hbrk
      subst h7
      exact fin m1 cnt j _ hS (le_refl _) hlt hbrk fun _ _ _ => rfl
    · refine increment_spec fun _ => ?_
      rw [one_one, ← BitVec.ofNat_add]
      intro w hw
      subst hw
      yul_run using henv
      exact fun _ => ⟨j + 1, _, rfl, by omega, trivial⟩
  · rename_i w6 w7 _ h6 hz _ h7 _ heq _
    subst h7
    rw [bool_ne_zero, decide_eq_true_iff, hS.count] at heq
    have hjc : j = cnt := by
      have := congrArg BitVec.toNat heq
      rw [tj, tcn] at this
      exact this
    subst hjc
    rw [hS.ptr]
    refine index_dyn_spec fun hlen => ?_
    rw [tj, hCl] at hlen
    rw [one_one, hS.arr.2.2 j hlen]
    intro _ _
    yul_run using henv
    yul_vars
    obtain ⟨hj1, hj2, hj3, hj4⟩ := hS.ent j hlen
    have c96 := toNat_addLit (a := ctx) (k := 96) (by omega)
    have t96 := toNat_addLit (a := es.getD j 0) (k := 96) (by omega)
    rw [Machine.load_store_ne _ _ (by omega), hS.count]
    refine increment_spec fun _ => ?_
    rw [one_one, ← BitVec.ofNat_add]
    yul_run using henv
    yul_vars
    have l0 : ((m1.store (es.getD j 0) pP).store (ctx + 96#256)
        (BitVec.ofNat 256 (j + 1))).load (es.getD j 0) = pP := by
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
    have l96 : ((m1.store (es.getD j 0) pP).store (ctx + 96#256)
        (BitVec.ofNat 256 (j + 1))).load (es.getD j 0 + 96#256) = 0 := by
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact hS.unused j (le_refl _) hlen
    have hbM : ∀ i, ¬(ctx.toNat + 96 ≤ i ∧ i < ctx.toNat + 128) →
        ¬((es.getD j 0).toNat ≤ i ∧ i < (es.getD j 0).toNat + 128) →
        ((m1.store (es.getD j 0) pP).store (ctx + 96#256) (BitVec.ofNat 256 (j + 1))).byte i =
          m1.byte i := fun i i1 i2 => by
      rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
    have n64 : (64#256 : Word).toNat = 64 := rfl
    refine fin _ (j + 1) j _ (hS.upd (k := j) (xs := xs) hlen (Or.inr ⟨rfl, rfl⟩)
      (le_of_eq (congrArg BitVec.toNat (load_kept fun i i1 i2 =>
        hbM i (by omega) (by omega))).symm)
      (fun i _ _ i3 i4 => hbM i i4 i3) (Machine.load_store _ _ _) (by rw [l0]; exact hX)
      (by rw [l0]; exact hxp) (fun hfl => absurd (by rw [l96]; rfl) hfl)
      fun hfl => absurd (by rw [l96]; rfl) hfl) (by omega) (by omega) l0 hbM
  · rename_i w6 w7 _ h6 hz _ h7 _ hne
    rw [h6, bool_eq_zero, decide_eq_false_iff_not, hS.count, BitVec.lt_def, tj, tcn] at hz
    rw [h7, bool_eq_zero, decide_eq_false_iff_not, hS.count] at hne
    exact absurd (by rw [show j = cnt by omega]) hne
  · rename_i hz hv
    rw [bool_eq_zero, decide_eq_false_iff_not] at hv
    exact absurd hz hv

end ZkEvm
