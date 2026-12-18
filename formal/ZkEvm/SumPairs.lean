module

public import ZkEvm.Sumcheck

@[expose] public section

/-! The degree-eleven sumcheck inlines a reader for six pairs of extension elements. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def sumBody := loopAt fun_sumcheck.body 5

structure SumFrame (l u : List Word) (m : Machine) (ending : Word) : Prop where
  length : 36 ≤ u.length
  keeps : ∀ j, j < 8 → u.getD j 0 = l.getD j 0
  dest : u.getD 8 0 = l.getD 0 0 + 32#256
  endAt : u.getD 10 0 = ending
  arr : u.getD 12 0 = m.load 64#256
  stop : u.getD 13 0 = m.load 64#256 + 416#256
  src : u.getD 15 0 = extSource m (l.getD 0 0) (l.getD 1 0)
  first : u.getD 18 0 = m.load 64#256 + 32#256

theorem SumFrame.save {l u v : List Word} {ending : Word} (a : SumFrame l u m ending)
    (hv : 36 ≤ v.length)
    (same : ∀ j, j < 19 → j ≠ 11 → j ≠ 14 → j ≠ 16 → j ≠ 17 → v.getD j 0 = u.getD j 0) :
    SumFrame l v m ending := by
  refine ⟨hv, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (same j (by omega) (by omega) (by omega) (by omega) (by omega)).trans (a.keeps j hj)
  all_goals rw [same _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  · exact a.dest
  · exact a.endAt
  · exact a.arr
  · exact a.stop
  · exact a.src
  · exact a.first

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem sum_pairs (henv : env.self.funs = funs)
    {l u : List Word} {ending : Word} {s : KState} {N : Machine}
    (hp : ExtensionPlan env.calldata m (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) 12#256 ending s)
    (hf : SumFrame l u m ending)
    (src : u.getD 14 0 = extSource m (l.getD 0 0) (l.getD 1 0))
    (dst : u.getD 17 0 = m.load 64#256 + 32#256)
    (start : ExtensionProgress env.calldata m N (l.getD 0 0) (l.getD 1 0) 12#256 s 0 (u.getD 16 0))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ v T, SumFrame l v m ending →
      (v.getD 14 0).toNat = (extSource m (l.getD 0 0) (l.getD 1 0)).toNat + 240 →
      ExtensionProgress env.calldata m T (l.getD 0 0) (l.getD 1 0) 12#256 s 12 (v.getD 16 0) →
      K .next v T) :
    SExecs R env ((sumBody.drop 15).take 1) u N K := by
  have h12 : (12#256 : Word).toNat = 12 := rfl
  have hb := hp.arrayBound
  have hc := hp.endBound
  have endEq : (m.load 64#256 + 416#256).toNat = (m.load 64#256).toNat + 416 :=
    toNat_addLit (by omega)
  refine SExecs.loop ?_
  refine STurns.inv (fun v T => SumFrame l v m ending ∧ ∃ k : ℕ,
    k ≤ 12 ∧ k % 2 = 0 ∧
    (v.getD 14 0).toNat = (extSource m (l.getD 0 0) (l.getD 1 0)).toNat + 20 * k ∧
    (v.getD 17 0).toNat = (m.load 64#256).toNat + 32 + 32 * k ∧
    ExtensionProgress env.calldata m T (l.getD 0 0) (l.getD 1 0) 12#256 s k (v.getD 16 0)) ?_ ?_
  · refine ⟨hf, 0, Nat.zero_le _, rfl, ?_, ?_, start⟩
    · rw [src]; rfl
    · rw [dst, toNat_addLit (by omega)]
  rintro v T ⟨frame, k, hk, even, rd, wr, progress⟩
  have hv := frame.length
  yul_run using henv
  · rename_i done
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, wr, frame.stop, endEq] at done
    have : k = 12 := by omega
    subst k
    exact h v T frame rd progress
  rename_i more
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, wr, frame.stop, endEq] at more
  refine usr_decode_spec ?_
  yul_run using henv
  refine usr_decode_spec ?_
  yul_run
  yul_locals
  subst_vars
  refine fun _ => ⟨?_, k + 2, by omega, by omega, ?_, ?_,
    progress.storePair hp (by omega) rd wr⟩
  · refine frame.save (by simpa only [List.length_set] using hv) (fun j hj _ _ _ _ => ?_)
    yul_locals
  · rw [toNat_addLit (by omega)]; omega
  · rw [toNat_addLit (by omega)]; omega

end ZkEvm
