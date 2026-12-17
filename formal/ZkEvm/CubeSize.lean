module

public import ZkEvm.EqTable
public import ZkEvm.Parts

@[expose] public section

/-! A successful base evaluation has a nonempty input and at most 16 low coordinates. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem cube_size (henv : env.self.funs = funs) {l : List Word} (hl : 56 ≤ l.length)
    {vs : List Word} {ps : List EF} (hE : Arr m (l.getD 0 0) vs)
    (hA : Arr m (l.getD 1 0) (ps.map packed))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 56 ≤ u.length → (∀ j, j < 2 → u.getD j 0 = l.getD j 0) →
      u.getD 2 0 = 0#256 → (u.getD 3 0).toNat = vs.length → vs.length = 2 ^ ps.length →
      (u.getD 8 0).toNat ≤ ps.length → ps.length - (u.getD 8 0).toNat ≤ 16 → K .next u m) :
    SExecs R env (fun_evaluateBaseHypercube.body.take 11) l m K := by
  have hlen := hA.1
  have hlenE := hE.1
  rw [List.length_map] at hlen
  yul_run using henv
  all_goals yul_locals
  rotate_left
  · rename_i bad cond _ _ _ _ _ _ _
    rw [bool_eq_zero, decide_eq_false_iff_not] at cond
    exact (cond bad).elim
  rename_i _ h2 _ _ _ _ _ _ _ _ hSZ hF1 hnz _ _ _ _ _ hLN hsh _ _ _ _
  subst h2 hSZ hLN
  rw [hF1, bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hnz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not]
    at hsh
  have hn256 : ps.length < 256 := by
    by_contra hge
    refine hnz ?_
    rw [hsh]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
      Nat.one_mul, hlen]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
  have hsz : vs.length = 2 ^ ps.length := by
    rw [← hlenE, hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show (1#256 : Word).toNat = 1 from rfl, Nat.one_mul, hlen]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hn256)
  refine checked_sub_spec fun hsub => ?_
  rw [one_one]
  yul_run
  rename_i hle16
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt,
    show (16#256 : Word).toNat = 16 from rfl, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsub),
    hlen] at hle16
  rw [hlen] at hsub
  refine h _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_ hsz ?_ ?_
  all_goals yul_locals
  · exact hlenE
  · exact hsub
  · exact hle16

end ZkEvm
