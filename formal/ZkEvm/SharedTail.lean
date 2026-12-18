module

public import ZkEvm.SharedLoop

@[expose] public section

/-! The selected entry returns a cached weight or populates it on a miss. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem shared_tail (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {st point ctx C pP isNext : Word} {xs ys : List EF} {es : List Word}
    {cnt lo k : ℕ} {l : List Word} (len : 30 ≤ l.length) (st0 : l.getD 0 0 = st)
    (p1 : l.getD 1 0 = point) (p4 : l.getD 4 0 = pP) (slot : l.getD 7 0 = es.getD k 0)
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
    SExecs R env (fun_sharedCommon.body.drop 8) l m Q := by
  obtain ⟨hctx1, hctx2⟩ := hS.ctxb
  obtain ⟨harr1, harr2, harr3⟩ := hS.arrb
  have hle := hS.le
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hS.ent k (by omega)
  have hl := hS.lo96
  have ht0 : free m < 2 ^ 256 := (m.load 64#256).isLt
  obtain ⟨zs, hz1, hz2, hz3, hz4, hz5⟩ := hS.used k hk
  rw [hpe] at hz1 hz2 hz3
  obtain rfl := hX.inj hz1
  iterate 7 yul_step
  intro _
  refine ⟨fun hnz => ?_, fun hnz => ?_⟩
  · rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, st0, hnx] at hnz
    iterate 4 yul_step
    intro p9 eq9
    rw [slot] at eq9
    subst p9
    iterate 6 yul_step
    intro _
    refine ⟨fun _ => ?_, fun hit => ?_⟩
    · refine shared_miss henv (by simpa only [List.length_set] using len)
        (xs := xs) (ys := ys) (entry := es.getD k 0) ?_ ?_ ?_ ?_ ?_
      · yul_locals
        rw [p4]; exact hX
      · yul_locals
        rw [p1]; exact hY
      · yul_locals
        exact slot
      · yul_locals
      intro u hu entry
      rw [andThen_next]
      yul_run
      rename_i w3 h3
      rw [entry] at h3
      have t32 := toNat_addLit (a := es.getD k 0) (k := 32) (by omega)
      have t64 := toNat_addLit (a := es.getD k 0) (k := 64) (by omega)
      have t96 := toNat_addLit (a := es.getD k 0) (k := 96) (by omega)
      have c96 := toNat_addLit (a := ctx) (k := 96) (by omega)
      generalize hm' : ((m.store (es.getD k 0 + 32#256) (packed (eqPoly xs (ys.drop (ys.length - xs.length))))).store
        (es.getD k 0 + 64#256) (packed (nextMle xs (ys.drop (ys.length - xs.length))))).store (es.getD k 0 + 96#256) 3#256 = m'
        at h3 ⊢
      have l0 : m'.load (es.getD k 0) = pP := by
        rw [← hm', Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store_ne _ _ (by omega), hpe]
      have l32 : m'.load (es.getD k 0 + 32#256) = packed (eqPoly xs (ys.drop (ys.length - xs.length))) := by
        rw [← hm', Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store]
      have l64 : m'.load (es.getD k 0 + 64#256) = packed (nextMle xs (ys.drop (ys.length - xs.length))) := by
        rw [← hm', Machine.load_store_ne _ _ (by omega), Machine.load_store]
      have hb : ∀ i, ¬((es.getD k 0).toNat ≤ i ∧ i < (es.getD k 0).toNat + 128) →
          m'.byte i = m.byte i := fun i hi => by
        rw [← hm', Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
          Machine.byte_store_ne _ _ (by omega)]
      have n64 : (64#256 : Word).toNat = 64 := rfl
      have hfr : free m' = free m :=
        congrArg BitVec.toNat (load_kept fun i i1 i2 => hb i (by omega))
      rw [l64] at h3
      refine h _ _ m' (by rw [getD_set_self (by omega), h3, ite_eq_right hnz])
        (hS.upd (k := k) (xs := xs) (by omega) (Or.inl ⟨rfl, hk⟩) (by omega)
          (fun i _ _ i3 _ => hb i i3) ?_ (by rw [l0]; exact hX) (by rw [l0]; exact hxp)
          (fun _ => by rw [l32]) fun _ => by rw [l64]) (by omega)
        fun i _ _ i3 => hb i i3
      rw [load_kept fun i i1 i2 => hb i (by omega)]
      exact hS.count
    · yul_run
      yul_locals
      rename_i w3 h3
      rw [bool_eq_zero, decide_eq_false_iff_not] at hit
      rw [slot] at h3
      refine h _ _ m ?_ hS (le_refl _) fun _ _ _ _ => rfl
      rw [getD_set_self (by simp only [List.length_set]; omega), h3, ite_eq_right hnz]
      exact hz5 hit
  · rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      st0, hnx] at hnz
    yul_run using henv
    all_goals yul_locals
    · rename_i f hf' _ _
      rw [slot] at hf'
      subst f
      rw [st0, p1]
      refine fun_statementCommon_spec henv hcd hf hpP hnx hX hY (by omega) (by omega) (by omega)
        fun _ m1 hf1 hk1 => ?_
      rw [one_one]
      yul_run
      yul_locals
      rw [slot]
      rename_i h3
      rw [slot] at h3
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
      rw [l32] at h3
      refine h _ _ m' (by rw [getD_set_self (by simp only [List.length_set]; omega), h3, ite_eq_left hnz, ← hV])
        (hS.upd (k := k) (xs := xs) (by omega) (Or.inl ⟨rfl, hk⟩) (by omega)
          (fun i i1 i2 i3 _ => by rw [hb i i3]; exact hk1 i i2 (by omega)) ?_ (by rw [l0]; exact hX)
          (by rw [l0]; exact hxp) (fun _ => by rw [l32, hV]) fun hfl => ?_) (by omega)
        fun i i1 i2 i3 => by rw [hb i i3]; exact hk1 i i2 (by omega)
      · rw [load_kept fun i i1 i2 => (hb i (by omega)).trans (hk1 i (by omega) (by omega))]
        exact hS.count
      · rw [l96, or1_and2] at hfl
        rw [l64]
        exact hz5 hfl
    · rename_i f ef _ _ hit _ h3
      rw [slot] at ef h3
      subst f
      rw [bool_eq_zero, decide_eq_false_iff_not] at hit
      refine h _ _ m ?_ hS (le_refl _) fun _ _ _ _ => rfl
      rw [getD_set_self (by simp only [List.length_set]; omega), h3, ite_eq_left hnz]
      exact hz4 hit

end ZkEvm
