module

public import ZkEvm.Hypercube

@[expose] public section

/-! The final loop combines high weights and low-coordinate block results with mulAdd. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem cube_dot (henv : env.self.funs = funs) {l : List Word} (hl : 56 ≤ l.length)
    (zero : l.getD 2 0 = 0#256) {ws : List EF} (arr : Arr m (l.getD 9 0) (ws.map packed))
    {ys : ℕ → EF} (read : ∀ j, j < ws.length →
      m.load (l.getD 36 0 + BitVec.ofNat 256 j <<< 5 + 32#256) = packed (ys j))
    {K : Flow → List Word → Machine → Prop} (h : ∀ u : List Word,
      u.getD 2 0 = packed (∑ i ∈ Finset.range ws.length, ws.getD i 0 * ys i) → K .next u m) :
    SExecs R env (fun_evaluateBaseHypercube.body.drop 33) l m K := by
  have len := arr.1
  have fit := arr.2.1
  rw [List.length_map] at len fit
  yul_run
  rename_i _ idx _ _ size
  yul_locals
  subst idx size
  refine SExecs.loop ?_
  refine STurns.inv (fun u T => ∃ i : ℕ, i ≤ ws.length ∧ 56 ≤ u.length ∧
    u.getD 9 0 = l.getD 9 0 ∧ u.getD 36 0 = l.getD 36 0 ∧
    u.getD 52 0 = BitVec.ofNat 256 i ∧ (u.getD 53 0).toNat = ws.length ∧
    u.getD 2 0 = packed (∑ j ∈ Finset.range i, ws.getD j 0 * ys j) ∧ T = m) ?_ ?_
  · refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    all_goals yul_locals
    · exact hl
    · exact len
    · rw [Finset.sum_range_zero, packed_zero, zero]
  rintro u T ⟨i, hi, hu, same, ptr, cur, count, acc, rfl⟩
  yul_run using henv
  · rename_i done
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, cur, ofNat_toNat_lt (by omega),
      count] at done
    have : i = ws.length := by omega
    subst i
    exact h u acc
  rename_i more _ shift _ _ load _
  yul_locals
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, cur, ofNat_toNat_lt (by omega), count]
    at more
  rw [cur] at shift
  subst shift
  rw [same, arr.2.2 i (by rwa [List.length_map]), getD_map_packed more] at load
  subst load
  rw [ptr, read i more, acc]
  refine fun_mulAdd_spec ?_
  rw [one_one, mulAddW_packed]
  intro w hw
  subst w
  yul_run
  rename_i k hk
  yul_locals
  rw [cur, ← BitVec.ofNat_add] at hk
  subst k
  refine fun _ => ⟨i + 1, more, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals try yul_locals
  · exact hu
  · exact same
  · exact ptr
  · exact count
  · rw [Finset.sum_range_succ, add_comm]

end ZkEvm
