module

public import ZkEvm.SharedSlot
public import ZkEvm.SharedTail

@[expose] public section

/-! The weight context on both hits and misses. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 850000 in
/-- The cache gains at most one entry per statement. The room hypothesis is
consumed by the unchecked slot read even when the scan finds no match. -/
theorem fun_sharedCommon_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {st point ctx C pP isNext : Word} {xs ys : List EF} {es : List Word}
    {cnt lo : ℕ} {Q : List Word → Machine → Prop}
    (hS : Shared m ctx C ys es cnt lo) (room : cnt < es.length)
    (hpP : m.load (st + 32#256) = pP) (hnx : m.load (st + 128#256) = isNext)
    (hX : Arr m pP (xs.map packed)) (hY : Arr m point (ys.map packed))
    (hst : 96 ≤ st.toNat ∧ st.toNat + 160 ≤ lo)
    (hxp : 96 ≤ pP.toNat ∧ pP.toNat + 32 + 32 * xs.length ≤ lo)
    (hyp : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * ys.length ≤ lo)
    (h : ∀ m' cnt', Shared m' ctx C ys es cnt' lo → cnt ≤ cnt' → cnt' ≤ cnt + 1 → free m ≤ free m' →
      (∀ i, 96 ≤ i → i < free m → ¬(ctx.toNat + 96 ≤ i ∧ i < ctx.toNat + 128) →
        (∀ j, j < es.length →
          ¬((es.getD j 0).toNat ≤ i ∧ i < (es.getD j 0).toNat + 128)) → m'.byte i = m.byte i) →
      Q [packed (if isNext = 0 then eqPoly xs (ys.drop (ys.length - xs.length))
        else nextMle xs (ys.drop (ys.length - xs.length)))] m') :
    SCall R env fun_sharedCommon [st, point, ctx] m Q := by
  refine SCall.intro ?_
  refine SExecs.append (a := fun_sharedCommon.body.take 8) (b := fun_sharedCommon.body.drop 8) ?_
  refine shared_slot henv hf (by rw [List.length_append, List.length_replicate]; exact le_rfl)
    hS room ?_ ?_ hX hxp ?_
  · exact hpP
  · rfl
  intro u M cnt' j hu same ptr entry addr lower upper hj hs grow keep
  rw [andThen_next]
  have pos := hj.trans_le hs.le
  have := hS.ent j pos
  have := hS.ctxb
  have := hS.lo96
  have top : free m < 2 ^ 256 := (m.load 64#256).isLt
  have t32 := toNat_addLit (a := st) (k := 32) (by omega)
  have t128 := toNat_addLit (a := st) (k := 128) (by omega)
  have clean : ∀ i, 96 ≤ i → i < lo → M.byte i = m.byte i :=
    fun i _ _ => keep i (by omega) (by omega) (by omega) (by omega)
  refine shared_tail henv hcd (by omega) (xs := xs) (isNext := isNext) (st := st) (point := point)
    hu (same _ (by decide)) (same _ (by decide)) ptr entry hs hj addr
    (by rw [load_kept fun i _ _ => clean i (by omega) (by omega), hpP])
    (by rw [load_kept fun i _ _ => clean i (by omega) (by omega), hnx])
    (hX.same fun i _ hi => clean i (by omega) (by rw [List.length_map] at hi; omega))
    (hY.same fun i _ hi => clean i (by omega) (by rw [List.length_map] at hi; omega))
    hst hxp hyp fun fl v N value hs' grow' keep' => ?_
  show Q [v.getD 3 0] N
  rw [value]
  refine h _ cnt' hs' lower upper (grow.trans grow') fun i low hi outside apart => ?_
  rw [keep' i low (by omega) (apart j pos), keep i low hi outside (apart j pos)]

end ZkEvm
