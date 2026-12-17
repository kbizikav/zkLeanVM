module

public import ZkEvm.SumStep

@[expose] public section

/-! All rounds of the deployed degree-eleven sumcheck, including zero rounds. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1150000 in
theorem fun_sumcheck_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st off len n : Word} {s : KState} {Q : List Word → Machine → Prop}
    (ht : TRel env.calldata m st off len s)
    (h : ∀ m' pt t' s', SumRun 11 0 n.toNat 0 s pt t' s' → pt.length = n.toNat →
      TRel env.calldata m' st off len s' → TStep m m' st →
      Arr m' (m.load 64#256) (pt.map packed) →
      Held m' (m.load st) (free m) (free m + 32 + 32 * n.toNat) →
      Q [m.load 64#256, packed t'] m') :
    SCall R env fun_sumcheck [st, off, len, n] m Q := by
  have hr := ht.chal
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  have hheld := ht.held
  refine SCall.intro ?_
  simp only [fun_sumcheck, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  rename_i wt hwt
  subst hwt
  refine allocate_zero_b_spec henv hcd (by omega) fun m0 hF hF64 => ?_
  rw [one_one]
  intro w hw
  subst hw
  obtain ⟨hK0, hS0, hH0⟩ := Fresh.held hr hF
  obtain ⟨ht0, hT0⟩ := ht.keep hK0 hS0 (Same.refl s)
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hFf := hF.free
  have hnlt := n.isLt
  yul_run using henv
  all_goals yul_vars
  · rename_i w1 w2 h2 hz h1
    subst h1 h2
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    subst hz
    rw [← packed_zero]
    exact h m0 [] 0 s (SumRun.zero 0 s) rfl ht0 hT0
      ⟨by rw [hF.len]; rfl, by rw [List.length_map, List.length_nil]; omega,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hH0
  · rename_i w1 h1 w2 h2 hz
    subst h1 h2
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    refine SExecs.loop ?_
    refine STurns.inv (fun u T => ∃ (pt : List EF) (t : EF) (s' : KState), pt.length ≤ n.toNat ∧
      SumRegisters u m st off len n t pt.length ∧ SumProgress env m T st off len n s pt t s') ?_ ?_
    · refine ⟨[], 0, s, Nat.zero_le _, ⟨le_rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩,
        ⟨SumRun.zero 0 s, ht0, hT0, hH0, hF.len, fun _ e => False.elim (by simp at e)⟩⟩
      exact packed_zero.symm
    rintro u T ⟨pt, t, s1, hk, regs, prog⟩
    refine SEval1.pure2 (fun _ _ => rfl) (SEval1.var (SEval1.var ⟨fun done => ?_, fun more => ?_⟩))
    · rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, regs.index,
        ofNat_toNat_lt (by omega), regs.count] at done
      have eq : pt.length = n.toNat := by omega
      rw [andThen_next]
      yul_run
      rename_i result er
      rw [regs.claim] at er
      subst result
      have room := regs.length
      show Q [(u.set 5 (packed t)).getD 4 0, (u.set 5 (packed t)).getD 5 0] T
      yul_locals
      rw [regs.point]
      refine h T pt t s1 ?_ eq prog.transcript prog.step
        ⟨by rw [prog.count, List.length_map, eq], by rw [List.length_map, eq]; omega, prog.point⟩
        prog.held
      rw [← eq]
      exact prog.run
    · rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, regs.index,
        ofNat_toNat_lt (by omega), regs.count] at more
      refine sum_step henv hcd hheld.1 (by omega) regs prog more ?_
      intro v M pt' t' s' length frame out
      rw [turnEnd_next]
      yul_run
      rename_i j hj
      rw [frame.index, ← BitVec.ofNat_add, ← length] at hj
      subst j
      have room := frame.length
      refine fun _ => ⟨pt', t', s', by omega, ?_, out⟩
      constructor <;> yul_locals
      · exact room
      · exact frame.state
      · exact frame.offset
      · exact frame.size
      · exact frame.count
      · exact frame.point
      · exact frame.claim

end ZkEvm
