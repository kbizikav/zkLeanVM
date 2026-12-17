module

public import ZkEvm.SharedStep

@[expose] public section

/-! Checked suffix offset and the first coordinate of a shared evaluation. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 700000 in
theorem shared_bounds (henv : env.self.funs = funs) {l : List Word} (hl : 30 ≤ l.length)
    {xs ys : List EF}
    (ax : Arr m (l.getD 4 0) (xs.map packed)) (ay : Arr m (l.getD 1 0) (ys.map packed))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 30 ≤ u.length → (∀ j, j < 10 → u.getD j 0 = l.getD j 0) →
      xs.length ≤ ys.length → u.getD 11 0 = BitVec.ofNat 256 (ys.length - xs.length) →
      u.getD 18 0 = BitVec.ofNat 256 xs.length → CommonAcc u xs ys 0 → K .next u m) :
    SExecs R env (sharedMiss.take 12) l m K := by
  have x := ax.1
  have y := ay.1
  rw [List.length_map] at x y
  yul_run using henv
  yul_locals
  subst_vars
  refine checked_sub_spec fun le => ?_
  rw [x, y] at le
  rw [one_one]
  intro off defn
  have offVal : off.toNat = ys.length - xs.length := by
    rw [defn, BitVec.toNat_sub, y, x]
    have := (m.load (l.getD 1 0)).isLt
    omega
  have offset : off = BitVec.ofNat 256 (ys.length - xs.length) := by
    rw [← offVal, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear defn offVal
  subst off
  yul_run
  all_goals
    yul_locals
    subst_vars
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) le ?_ ?_ ⟨?_, ?_, ?_⟩
  all_goals yul_locals
  all_goals first
    | rw [← x, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    | exact packed_zero.symm
    | exact packed_one.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem shared_first (henv : env.self.funs = funs) {l : List Word} (hl : 30 ≤ l.length)
    {xs ys : List EF} (le : xs.length ≤ ys.length)
    (ax : Arr m (l.getD 4 0) (xs.map packed)) (ay : Arr m (l.getD 1 0) (ys.map packed))
    (offset : l.getD 11 0 = BitVec.ofNat 256 (ys.length - xs.length))
    (width : l.getD 18 0 = BitVec.ofNat 256 xs.length) (zero : CommonAcc l xs ys 0)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 30 ≤ u.length →
      (∀ j, j < 19 → j ≠ 12 → j ≠ 13 → j ≠ 17 → u.getD j 0 = l.getD j 0) →
      u.getD 21 0 = 1#256 → CommonAcc u xs ys (min 1 xs.length) → K .next u m) :
    SExecs R env ((sharedMiss.drop 12).take 2) l m K := by
  have size := ax.1
  rw [List.length_map] at size
  have empty : l.getD 18 0 = 0 ↔ xs.length = 0 := by
    have := (m.load (l.getD 4 0)).isLt
    rw [width, ← BitVec.toNat_inj, ofNat_toNat_lt (by omega)]
    rfl
  yul_run using henv
  · repeat
      first | refine fun_mulPacked_spec ?_ | refine fun_sub_spec ?_ | refine fun_eq_spec ?_
      rw [one_one]
      yul_run using henv
    yul_locals
    subst_vars
    rename_i nonempty _ _
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, empty] at nonempty
    have x0 : m.load (l.getD 4 0 + 32#256) = packed (xs.getD 0 0) := ax.at (j := 0) (by omega)
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj a b c => ?_) ?_ ⟨?_, ?_, ?_⟩
    all_goals yul_locals
    all_goals
      simp only [min_eq_left (show 1 ≤ xs.length by omega), nextAt, getD_drop', Nat.add_zero,
        x0, offset, elemAddr, ay.at (j := ys.length - xs.length) (by omega), mulW_packed,
        subW_packed, eqW_packed, one_mul, mul_zero, zero_add]
    congr 1
    ring
  · rename_i none w hw
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      empty] at none
    subst w
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj a b c => ?_) ?_ ?_
    all_goals try yul_locals
    rw [none, Nat.min_zero]
    unfold CommonAcc
    yul_locals
    exact zero

end ZkEvm
