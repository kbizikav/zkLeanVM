module

public import ZkEvm.SumAbsorb

@[expose] public section

/-! The first 31 statements of each round implement readEFs 12 and preserve the caller's locals. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1100000 in
theorem sum_read (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {l : List Word} {s : KState} (hl : 36 ≤ l.length)
    (ht : TRel env.calldata m (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) s)
    {K : Flow → List Word → Machine → Prop} (h : SumRead env l m s K) :
    SExecs R env (sumBody.take 31) l m K := by
  refine SExecs.append (a := sumBody.take 15) (b := (sumBody.drop 15).take 16) ?_
  generalize tail : (sumBody.drop 15).take 16 = ss
  yul_run
  yul_locals
  subst_vars
  have had : Evm.bool (decide (m.load (l.getD 0 0 + 32#256) + 256#256 <
      m.load (l.getD 0 0 + 32#256))) = 0 := by with_reducible assumption
  have hle : Evm.bool (decide (l.getD 2 0 < m.load (l.getD 0 0 + 32#256) + 256#256)) = 0 :=
    by with_reducible assumption
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at hle
  have hb := tooFar32 (p := m.load 64#256) (by with_reducible assumption)
  have hp : ExtensionPlan env.calldata m (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) 12#256
      (m.load (l.getD 0 0 + 32#256) + 256#256) s :=
    ⟨ht, hcd, hb, by decide, toNat_add_of_noOverflow had, hle⟩
  refine SExecs.append (a := (sumBody.drop 15).take 1) (b := (sumBody.drop 16).take 15) ?_
  refine sum_pairs henv hp ?_ ?_ ?_ ?_ ?_
  · refine ⟨?_, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals yul_locals
    · exact hl
    · rfl
  · yul_locals
    rfl
  · yul_locals
  · yul_locals
    refine ExtensionProgress.init hp ?_
    change (m.load 64#256 + 416#256).toNat = (m.load 64#256).toNat + 32 + 32 * 12
    rw [toNat_addLit (by omega)]
  intro u N hf cur prog
  rw [andThen_next]
  refine SExecs.append (a := (sumBody.drop 16).take 4) (b := (sumBody.drop 20).take 11) ?_
  refine sum_validate henv hf cur prog fun v frame checked => ?_
  rw [andThen_next]
  exact sum_absorb henv hp frame checked h

end ZkEvm
