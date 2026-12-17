module

public import ZkEvm.LookupColumn

@[expose] public section

/-! The optimized table cases return the column and the matching value. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem lookup_other {l : List Word} (hl : 71 ≤ l.length) {kind : Word}
    (hk : kind ≠ 2#256) {i : ℕ} (hi : 0 < i) (hb : i < 33) (k : l.getD 0 0 = kind)
    (idx : l.getD 45 0 = BitVec.ofNat 256 i) (empty : l.getD 49 0 = 0#256)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 71 ≤ u.length → (∀ j, j < 49 → u.getD j 0 = l.getD j 0) →
      u.getD 49 0 = BitVec.ofNat 256 (lookupCol kind i) →
      u.getD 50 0 = pick m (l.getD 3 0) (valueCol kind i) → K .next u m) :
    SExecs R env tableRoot l m K := by
  refine SExecs.set1 ?_
  iterate 3 yul_step
  intro v hv
  subst v
  iterate 4 yul_step
  refine ⟨fun no => ?_, fun yes => ?_⟩
  · yul_locals
    simp only [k, bool_ne_zero, bool_eq_zero', decide_eq_true_iff, decide_eq_false_iff_not] at no
    refine hash_lookup (by simpa only [List.length_set] using hl) hb ?_ ?_ ?_
    · yul_locals
      exact idx
    · yul_locals
      exact empty
    intro u hu keep col val
    rw [andThen_next]
    refine SExecs.nil (h _ hu (fun j hj => ?_) ?_ ?_)
    · rw [keep j hj]
      yul_locals
    · rw [lookupCol, ite_eq_right hk, ite_eq_right no, col]
    · yul_locals
      rw [valueCol, ite_eq_right hk, ite_eq_right no, val]
  · yul_locals
    simp only [k, bool_eq_zero, bool_eq_zero', decide_eq_false_iff_not, not_not] at yes
    refine ext_lookup (by simpa only [List.length_set] using hl) hi hb ?_ ?_ ?_
    · yul_locals
      exact idx
    · yul_locals
      exact empty
    intro u hu keep col val
    rw [andThen_next]
    refine SExecs.nil (h _ hu (fun j hj => ?_) ?_ ?_)
    · rw [keep j hj]
      yul_locals
    · rw [lookupCol, ite_eq_right hk, ite_eq_left yes, col]
    · yul_locals
      rw [valueCol, ite_eq_right hk, ite_eq_left yes, val]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem lookup_tree {l : List Word} (hl : 71 ≤ l.length) {kind : Word} (hk : ¬kind < 2#256)
    {i : ℕ} (hi : 0 < i) (hn : i < fractionCount kind)
    (k : l.getD 0 0 = kind) (isExec : l.getD 43 0 = Evm.bool (kind = 2#256))
    (idx : l.getD 45 0 = BitVec.ofNat 256 i) {fs : List EF}
    (hf : lookupWidth kind ≤ fs.length) (flat : Arr m (l.getD 3 0) (fs.map packed))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 71 ≤ u.length → (∀ j, j < 49 → u.getD j 0 = l.getD j 0) →
      u.getD 49 0 = BitVec.ofNat 256 (lookupCol kind i) →
      u.getD 50 0 = packed (lookupVal kind fs i) → K .next u m) :
    SExecs R env (memLookup.take 4) l m K := by
  have atVal : pick m (l.getD 3 0) (valueCol kind i) = packed (lookupVal kind fs i) := by
    rw [pick, elemAddr, flat.at ((lookup_bounds hk hi hn).2.trans_le hf), lookup_value _ _ hi]
  iterate 3 (refine SExecs.set1 ?_; yul_step; intro v hv; subst v)
  iterate 4 yul_step
  refine ⟨fun no => ?_, fun yes => ?_⟩
  · yul_locals
    simp only [isExec, bool_ne_zero, bool_eq_zero', decide_eq_true_iff, decide_eq_false_iff_not] at no
    refine lookup_other (by simpa only [List.length_set] using hl) no hi
      (hn.trans_le (fractionCount_le _)) ?_ ?_ ?_ ?_
    · yul_locals
      exact k
    · yul_locals
      exact idx
    · yul_locals
    intro u hu keep col val
    rw [andThen_next]
    refine SExecs.nil (h _ hu (fun j hj => ?_) col ?_)
    · rw [keep j hj]
      yul_locals
    · yul_locals
      exact val.trans atVal
  · yul_locals
    simp only [isExec, bool_eq_zero, bool_eq_zero', decide_eq_false_iff_not, not_not] at yes
    yul_run
    yul_locals
    subst_vars
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_
    all_goals yul_locals
    · rw [lookupCol, ite_eq_left yes, idx]
    · rw [← atVal, valueCol, ite_eq_left yes, pick, idx, ← BitVec.ofNat_add]

end ZkEvm
