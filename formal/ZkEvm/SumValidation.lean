module

public import ZkEvm.SumPairs

@[expose] public section

/-! A degree-eleven round reads 240 bytes and checks the 16 padding bytes before absorption. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem sum_validate (henv : env.self.funs = funs)
    {l u : List Word} {ending : Word} {s : KState} {N : Machine}
    (frame : SumFrame l u m ending)
    (cur : (u.getD 14 0).toNat = (extSource m (l.getD 0 0) (l.getD 1 0)).toNat + 240)
    (progress : ExtensionProgress env.calldata m N (l.getD 0 0) (l.getD 1 0) 12#256 s 12 (u.getD 16 0))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ v, SumFrame l v m ending →
      ExtensionAccepted env.calldata m N (l.getD 0 0) (l.getD 1 0) 12#256 s → K .next v N) :
    SExecs R env ((sumBody.drop 16).take 4) u N K := by
  have hl := frame.length
  have bytes : (u.getD 15 0 - u.getD 14 0 + 256#256).toNat = 16 := by
    rw [frame.src, BitVec.toNat_add, BitVec.toNat_sub, cur, show (256#256).toNat = 256 by rfl]
    omega
  yul_run
  all_goals try reject_extensions henv
  all_goals
    yul_locals
    subst_vars
  · rename_i _ chk
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not] at chk
    obtain ⟨valid, pad⟩ := BitVec.or_eq_zero_iff.mp chk
    refine h _ ?_ ⟨_, progress, valid, ?_⟩
    · refine frame.save (by simpa only [List.length_set] using hl) (fun j hj _ _ _ _ => ?_)
      yul_locals
    · exact extPadding.valid (n := 12#256) cur bytes pad
  · have hz : u.getD 15 0 - u.getD 14 0 + 256#256 = 0 := by assumption
    rw [hz] at bytes
    contradiction

end ZkEvm
