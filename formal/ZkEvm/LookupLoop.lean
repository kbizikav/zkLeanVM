module

public import ZkEvm.LookupStore

@[expose] public section

/-! Induction from the bus row to the end of the selected table. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


theorem fractionCount_pos (kind : Word) : 0 < fractionCount kind := by
  unfold fractionCount
  split_ifs <;> decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem fractions_tail (henv : env.self.funs = funs) {initial : Machine}
    {l : List Word} (hl : 71 ≤ l.length)
    {kind : Word} (hk : ¬kind < 2#256) {fs bs air : List EF} {γ : EF}
    (hf : lookupWidth kind ≤ fs.length) (hb : 16 ≤ bs.length)
    (flat : Arr initial (l.getD 3 0) (fs.map packed))
    (beta : Arr initial (l.getD 16 0) (bs.map packed))
    (hc : (l.getD 4 0).toNat + 32 ≤ (l.getD 6 0).toNat)
    (gamma : initial.load (l.getD 4 0) = packed γ)
    (ff : (l.getD 3 0).toNat + 32 + 32 * fs.length ≤ (l.getD 6 0).toNat)
    (fb : (l.getD 16 0).toNat + 32 + 32 * bs.length ≤ (l.getD 6 0).toNat)
    (k : l.getD 0 0 = kind) (isExec : l.getD 43 0 = Evm.bool (kind = 2#256))
    (len : l.getD 15 0 = BitVec.ofNat 256 (fractionCount kind))
    (rows : FractionRows initial m (l.getD 6 0) (l.getD 7 0) (fractionCount kind) 1
      (tableNum kind air) (tableDen kind fs bs air γ))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (v : List Word) M, v.getD 6 0 = l.getD 6 0 → v.getD 7 0 = l.getD 7 0 →
      FractionRows initial M (l.getD 6 0) (l.getD 7 0) (fractionCount kind) (fractionCount kind)
        (tableNum kind air) (tableDen kind fs bs air γ) → K .next v M) :
    SExecs R env (fun_fractions.body.drop 15) l m K := by
  iterate 2 (refine SExecs.set1 ?_; yul_step; intro v hv; subst v)
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ i : ℕ, 0 < i ∧ i ≤ fractionCount kind ∧ 71 ≤ u.length ∧
    (∀ j, j < 44 → j ≠ 42 → u.getD j 0 = l.getD j 0) ∧ u.getD 45 0 = BitVec.ofNat 256 i ∧
    WeightedAddr kind fs bs (i - 1) (u.getD 44 0) ∧
    FractionRows initial M (l.getD 6 0) (l.getD 7 0) (fractionCount kind) i
      (tableNum kind air) (tableDen kind fs bs air γ)) ?_ ?_
  · refine ⟨1, by decide, fractionCount_pos _, ?_, fun j hj _ => ?_, ?_,
      fun _ hp => (Nat.lt_irrefl 0 hp).elim, rows⟩
    all_goals yul_locals
    exact hl
  rintro u M ⟨i, hi, hn, hu, same, idx, prev, out⟩
  have lim := fractionCount_le kind
  have size := (same _ (by decide) (by decide)).trans len
  have six := same 6 (by decide) (by decide)
  have seven := same 7 (by decide) (by decide)
  repeat yul_step
  · rename_i stop
    rw [idx, size, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)] at stop
    have last : i = fractionCount kind := by omega
    subst i
    exact h u M six seven out
  · rename_i more
    rw [idx, size, bool_ne_zero, decide_eq_true_iff, BitVec.lt_def,
      ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)] at more
    refine lookup_store henv (initial := initial) (γ := γ) (air := air) hu hk hf hb
      ?_ ?_ ?_ ?_ ?_ ?_ ((same _ (by decide) (by decide)).trans k)
      ((same _ (by decide) (by decide)).trans isExec) hi more idx prev ?_ ?_
    · rw [same _ (by decide) (by decide)]; exact flat
    · rw [same _ (by decide) (by decide)]; exact beta
    · rw [same _ (by decide) (by decide), six]; exact hc
    · rw [same _ (by decide) (by decide)]; exact gamma
    · rw [same _ (by decide) (by decide), six]; exact ff
    · rw [same _ (by decide) (by decide), six]; exact fb
    · rw [six, seven]; exact out
    intro v N hv kept next wrote
    rw [six, seven] at wrote
    rw [turnEnd_next]
    yul_run
    rename_i j hj
    rw [kept _ (by decide) (by decide) (by decide), idx, ← BitVec.ofNat_add] at hj
    subst j
    refine fun _ => ⟨i + 1, by omega, more, ?_, fun j hj ne => ?_, ?_, ?_, wrote⟩
    all_goals yul_locals
    · exact hv
    · exact (kept _ (by omega) ne (by omega)).trans (same _ hj ne)
    · exact next

end ZkEvm
