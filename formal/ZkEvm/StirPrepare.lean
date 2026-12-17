module

public import ZkEvm.StirTable16
public import ZkEvm.StirTable32

@[expose] public section

/-! The cached row pointer can differ from the free pointer restored after the folds. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem stir_prepare (henv : env.self.funs = funs) {l : List Word} (hl : 65 ≤ l.length)
    (hf : 128 ≤ free m) (fit : free m ≤ 2 ^ 32)
    {ps : List EF} (hp : Arr m (l.getD 8 0) (ps.map packed))
    (hs : 96 ≤ (l.getD 8 0).toNat ∧ (l.getD 8 0).toNat + 32 + 32 * ps.length ≤ free m)
    (dim : (m.load (l.getD 10 0)).toNat = ps.length)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 65 ≤ u.length → (∀ j, j < 21 → u.getD j 0 = l.getD j 0) →
      u.getD 22 0 = m.load 64#256 → PrepRow M (u.getD 21 0) ps →
      free m ≤ (u.getD 21 0).toNat → (u.getD 21 0).toNat + rowBytes ps = free M →
      free M < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i) → K .next u M) :
    SExecs R env ((fun_stirWithCodec.body.drop 17).take 6) l m K := by
  refine SExecs.append (a := (fun_stirWithCodec.body.drop 17).take 5)
    (b := (fun_stirWithCodec.body.drop 22).take 1) ?_
  generalize rest : (fun_stirWithCodec.body.drop 22).take 1 = ss
  yul_run
  yul_locals
  subst_vars
  refine SExecs.ite (SEval1.pure2 (fun _ _ => rfl) (SEval1.lit (SEval1.var ?_)))
  yul_locals
  constructor
  · intro other
    rw [bool_ne_zero, decide_eq_true_iff] at other
    change Evm.bool (decide (m.load (l.getD 10 0) = 4#256)) = 0 at other
    rw [bool_eq_zero, decide_eq_false_iff_not] at other
    refine SExecs.ite (SEval1.pure2 (fun _ _ => rfl) (SEval1.lit (SEval1.var ?_)))
    yul_locals
    constructor
    · intro five
      rw [bool_ne_zero, decide_eq_true_iff] at five
      rw [five] at dim
      have len : ps.length = 5 := dim.symm
      obtain ⟨p, a, b, c, d, rfl⟩ := len5 len
      refine stir_table32 henv (by simpa only [List.length_set] using hl) hf fit
        (p := p) (a := a) (b := b) (c := c) (d := d) ?_ ?_ ?_
      · yul_locals
        exact hp
      · yul_locals
        omega
      intro u M hu same start grow row
      have fm := grow.free_eq (by omega)
      yul_run
      refine h u M hu (fun j hj => ?_) ?_ row (by omega) ?_ (by omega)
        (fun i hi ne => grow.kept i ne (by omega))
      · rw [same j (by omega) (by omega)]
        yul_locals
      · rw [same 22 (by decide) (by decide)]
        yul_locals
      · change (u.getD 21 0).toNat + 3072 = free M
        omega
    · intro neither
      rw [bool_eq_zero, decide_eq_false_iff_not] at neither
      have no4 : ps.length ≠ 4 := fun e =>
        other (BitVec.eq_of_toNat_eq (by rw [dim, e]; rfl))
      have no5 : ps.length ≠ 5 := fun e =>
        neither (BitVec.eq_of_toNat_eq (by rw [dim, e]; rfl))
      yul_run
      refine h _ m (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_ ?_ ?_
        (by omega) (fun _ _ _ => rfl)
      all_goals yul_locals
      · exact ⟨fun e => False.elim (no4 e), fun e => False.elim (no5 e)⟩
      · exact le_rfl
      · rw [rowBytes, ite_eq_right no4, ite_eq_right no5, Nat.add_zero]
        rfl
  · intro four
    rw [bool_eq_zero, decide_eq_false_iff_not] at four
    change Evm.bool (decide (m.load (l.getD 10 0) = 4#256)) ≠ 0 at four
    rw [bool_ne_zero, decide_eq_true_iff] at four
    rw [four] at dim
    have len : ps.length = 4 := dim.symm
    obtain ⟨a, b, c, d, rfl⟩ := len4 len
    refine stir_table16 henv (by simpa only [List.length_set] using hl) hf fit
      (a := a) (b := b) (c := c) (d := d) ?_ ?_
    · yul_locals
      exact hp
    intro u M hu same start grow row
    have fm := grow.free_eq (by omega)
    yul_run
    refine h u M hu (fun j hj => ?_) ?_ row (by omega) ?_ (by omega)
      (fun i hi ne => grow.kept i ne (by omega))
    · rw [same j (by omega) (by omega)]
      yul_locals
    · rw [same 22 (by decide) (by decide)]
      yul_locals
    · change (u.getD 21 0).toNat + 1536 = free M
      omega

end ZkEvm
