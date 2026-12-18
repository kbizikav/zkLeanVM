module

public import ZkEvm.Shared

@[expose] public section

/-! One pass over a pair of points on a shared next-row cache miss. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def sharedNext := yesAt fun_sharedCommon.body 8
def sharedMiss := yesAt sharedNext 1

/-- The counters are separate from the number of processed coordinates.
The compiler initializes the counter to one on the empty input too. -/
def CommonAcc (l : List Word) (xs ys : List EF) (i : ℕ) : Prop :=
  let t := nextAt xs (ys.drop (ys.length - xs.length)) i
  l.getD 12 0 = packed t.1 ∧ l.getD 13 0 = packed t.2.1 ∧ l.getD 17 0 = packed t.2.2

private theorem advance_next (x y s e : EF) :
    (x - x * y) * (s - e) + (e - e * (x * y + (1 - x) * (1 - y))) =
      x * (1 - y) * s + e * (1 - x) * y := by ring

private theorem advance_eq (x y e : EF) :
    e * (1 - ((x - x * y) + (y - x * y))) = e * (x * y + (1 - x) * (1 - y)) := by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem shared_step (henv : env.self.funs = funs) {l : List Word} (hl : 30 ≤ l.length)
    {xs ys : List EF} (le : xs.length ≤ ys.length)
    (ax : Arr m (l.getD 4 0) (xs.map packed)) (ay : Arr m (l.getD 1 0) (ys.map packed))
    (offset : l.getD 11 0 = BitVec.ofNat 256 (ys.length - xs.length))
    {i : ℕ} (hi : i < xs.length) (idx : l.getD 21 0 = BitVec.ofNat 256 i)
    (acc : CommonAcc l xs ys i)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 30 ≤ u.length →
      (∀ j, j < 21 → j ≠ 12 → j ≠ 13 → j ≠ 17 → u.getD j 0 = l.getD j 0) →
      u.getD 21 0 = BitVec.ofNat 256 (i + 1) → CommonAcc u xs ys (i + 1) → K .next u m) :
    SExecs R env (loopAt sharedMiss 14) l m K := by
  obtain ⟨s, e, p⟩ := acc
  yul_run using henv
  repeat
    first | refine fun_sub_spec ?_ | refine fun_add_spec ?_ | refine fun_mulPacked_spec ?_
          | refine fun_mulAdd_spec ?_ | refine fun_sub_44974_spec ?_
    rw [one_one]
    yul_run using henv
  yul_locals
  subst_vars
  refine h _ (by simpa only [List.length_set] using hl) (fun j hj a b c => ?_) ?_ ⟨?_, ?_, ?_⟩
  all_goals yul_locals
  · rw [idx, ← BitVec.ofNat_add]
  all_goals
    simp only [idx, offset, s, e, p, ← BitVec.ofNat_add, elemAddr, ax.at hi,
      ay.at (j := ys.length - xs.length + i) (by omega), ← packed_one, mulW_packed,
      addW_packed, subW_packed, mulAddW_packed, nextAt, getD_drop', advance_next, advance_eq]

end ZkEvm
