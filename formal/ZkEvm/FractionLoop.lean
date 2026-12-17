module

public import ZkEvm.FractionTurn

@[expose] public section

/-! Induction over all eight memory or bytecode cells. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem fractions_low_loop (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {pt fs bs : List EF} {kind : Word} {height : ℕ} {γ : EF}
    (hf : 21 ≤ fs.length) (hb : 16 ≤ bs.length)
    (flat : Arr m (l.getD 3 0) (fs.map packed)) (beta : Arr m (l.getD 16 0) (bs.map packed))
    (rows : FractionRows m m (l.getD 6 0) (l.getD 7 0) 8 0
      (lowNum fs) (lowDen kind height pt fs bs γ))
    (hc : (l.getD 4 0).toNat + 32 ≤ (l.getD 6 0).toNat)
    (gamma : m.load (l.getD 4 0) = packed γ)
    (ff : (l.getD 3 0).toNat + 32 + 32 * fs.length ≤ (l.getD 6 0).toNat)
    (fb : (l.getD 16 0).toNat + 32 + 32 * bs.length ≤ (l.getD 6 0).toNat)
    (isMem : l.getD 27 0 = Evm.bool (kind = 0))
    (step : l.getD 32 0 = packed (const (2 ^ height) * lowWeight bs kind))
    (term : l.getD 33 0 = packed (lowTerm bs kind height (mleOfIndex pt) 0))
    (last : l.getD 34 0 = packed (lowOffset bs kind))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, u.getD 6 0 = l.getD 6 0 → u.getD 7 0 = l.getD 7 0 →
      FractionRows m M (l.getD 6 0) (l.getD 7 0) 8 8 (lowNum fs) (lowDen kind height pt fs bs γ) →
      K .leave u M) :
    SExecs R env (lowPart.drop 22) l m K := by
  yul_run
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ i : ℕ, i ≤ 8 ∧ 71 ≤ u.length ∧
    (∀ j, j < 35 → j ≠ 33 → u.getD j 0 = l.getD j 0) ∧ u.getD 35 0 = BitVec.ofNat 256 i ∧
    u.getD 33 0 = packed (lowTerm bs kind height (mleOfIndex pt) i) ∧
    FractionRows m M (l.getD 6 0) (l.getD 7 0) 8 i (lowNum fs) (lowDen kind height pt fs bs γ)) ?_ ?_
  · refine ⟨0, by decide, ?_, fun j hj ne => ?_, ?_, ?_, rows⟩
    all_goals yul_locals
    · exact hl
    · exact term
  rintro u M ⟨i, hi, hu, same, idx, ti, out⟩
  repeat yul_step
  · yul_locals
    rename_i stop x hx y hy
    rw [idx, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 by rfl] at stop
    have eq : i = 8 := by omega
    subst i x y
    refine h _ _ ?_ ?_ out
    all_goals yul_locals
    all_goals exact same _ (by decide) (by decide)
  · rename_i more
    rw [idx, bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 by rfl] at more
    have fl := out.array flat ff
    have be := out.array beta fb
    refine SExecs.append (a := lowBody.take 3) (b := lowBody.drop 3) ?_
    refine low_fingerprint henv hu more hf hb ?_ ?_ ?_ ti ?_ idx ?_
    · rw [same _ (by decide) (by decide)]
      exact fl
    · rw [same _ (by decide) (by decide)]
      exact be
    · exact (same _ (by decide) (by decide)).trans isMem
    · exact (same _ (by decide) (by decide)).trans last
    intro v hv fromU fp
    rw [andThen_next]
    have keep : ∀ j, j < 35 → j ≠ 33 → v.getD j 0 = l.getD j 0 :=
      fun j hj ne => (fromU j (by omega)).trans (same j hj ne)
    have six := keep 6 (by decide) (by decide)
    have seven := keep 7 (by decide) (by decide)
    have four := keep 4 (by decide) (by decide)
    refine low_write henv hv more hf ?_ (initial := m) (γ := γ) ?_ ?_ ?_ ?_ ?_ ?_ fp ?_
    · rw [keep _ (by decide) (by decide)]
      exact fl
    · rw [six, seven]
      exact out
    · rw [four, six]
      exact hc
    · rw [four]
      exact gamma
    · exact (keep _ (by decide) (by decide)).trans step
    · exact (fromU _ (by decide)).trans ti
    · exact (fromU _ (by decide)).trans idx
    intro w N hw same' term' out'
    rw [six, seven] at out'
    rw [turnEnd_next]
    yul_run
    rename_i next hn
    rw [same' _ (by decide) (by decide), fromU _ (by decide), idx, ← BitVec.ofNat_add] at hn
    subst next
    refine fun _ => ⟨i + 1, more, ?_, fun j hj ne => ?_, ?_, ?_, out'⟩
    all_goals yul_locals
    · exact hw
    · exact (same' _ (by omega) ne).trans (keep _ hj ne)
    · exact term'

end ZkEvm
