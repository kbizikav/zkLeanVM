module

public import ZkEvm.LookupInstr

@[expose] public section

/-! The execution table switches to the instruction lookup only on row one. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem lookup_flag {l : List Word} (hl : 71 ≤ l.length) {kind : Word} {i : ℕ}
    (hi : i < 33) (isExec : l.getD 43 0 = Evm.bool (kind = 2#256))
    (idx : l.getD 45 0 = BitVec.ofNat 256 i)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 71 ≤ u.length → (∀ j, j < 47 → u.getD j 0 = l.getD j 0) →
      (u.getD 48 0 = 0#256 ↔ ¬(kind = 2#256 ∧ i = 1)) → K .next u m) :
    SExecs R env ((highBody.drop 2).take 3) l m K := by
  have isOne : l.getD 45 0 = 1#256 ↔ i = 1 := by
    rw [idx, ← BitVec.toNat_inj, ofNat_toNat_lt (by omega)]
    rfl
  yul_run
  all_goals
    yul_locals
    subst_vars
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_
  all_goals yul_locals
  · rename_i yes
    rw [isExec, bool_ne_zero, decide_eq_true_iff] at yes
    rw [bool_eq_zero', decide_eq_false_iff_not, isOne, and_iff_right yes]
  · rename_i no
    rw [isExec, bool_eq_zero, decide_eq_false_iff_not] at no
    rw [isExec, bool_eq_zero', decide_eq_false_iff_not]
    simp only [no, false_and, not_false_eq_true]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem lookup_turn (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {kind : Word} (hk : ¬kind < 2#256) {i : ℕ} (hi : 0 < i) (hn : i < fractionCount kind)
    {fs bs : List EF} (hf : lookupWidth kind ≤ fs.length) (hb : 16 ≤ bs.length)
    (flat : Arr m (l.getD 3 0) (fs.map packed)) (beta : Arr m (l.getD 16 0) (bs.map packed))
    (k : l.getD 0 0 = kind) (isExec : l.getD 43 0 = Evm.bool (kind = 2#256))
    (idx : l.getD 45 0 = BitVec.ofNat 256 i)
    (prev : WeightedAddr kind fs bs (i - 1) (l.getD 44 0))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 71 ≤ u.length →
      (∀ j, j < 47 → j ≠ 42 → j ≠ 44 → u.getD j 0 = l.getD j 0) →
      u.getD 42 0 = packed (lookupFp kind fs bs i) →
      WeightedAddr kind fs bs i (u.getD 44 0) → K .next u m) :
    SExecs R env ((highBody.drop 2).take 4) l m K := by
  refine SExecs.append (a := (highBody.drop 2).take 3) (b := (highBody.drop 5).take 1) ?_
  refine lookup_flag hl (hn.trans_le (fractionCount_le _)) isExec idx fun u hu eq flag => ?_
  rw [andThen_next]
  have fl : Arr m (u.getD 3 0) (fs.map packed) := by rw [eq _ (by decide)]; exact flat
  have be : Arr m (u.getD 16 0) (bs.map packed) := by rw [eq _ (by decide)]; exact beta
  iterate 4 yul_step
  refine ⟨fun ordinary => ?_, fun instr => ?_⟩
  · rw [bool_ne_zero, decide_eq_true_iff, flag] at ordinary
    refine lookup_mem henv hu hk hi hn hf hb fl be ((eq _ (by decide)).trans k)
      ((eq _ (by decide)).trans isExec) ((eq _ (by decide)).trans idx) ?_ ordinary ?_
    · rw [eq _ (by decide)]; exact prev
    intro v hv same fp next
    rw [andThen_next]
    exact SExecs.nil (h _ hv (fun j hj a b => (same j hj a b).trans (eq j hj)) fp next)
  · rw [bool_eq_zero, decide_eq_false_iff_not, flag, not_not] at instr
    refine lookup_instr henv hu hf hb fl be instr fun v hv same fp next => ?_
    rw [andThen_next]
    exact SExecs.nil (h _ hv (fun j hj a b => (same j hj a b).trans (eq j hj)) fp next)

end ZkEvm
