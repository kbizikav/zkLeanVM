module

public import ZkEvm.LookupRun

@[expose] public section

/-! The execution table's first lookup is the instruction, with twelve operands. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


private def instrSum (fs bs : List EF) (k : ℕ) : EF :=
  bs.getD 12 0 * fs.getD 0 0 + const 2 * bs.getD 15 0 +
    sum ((List.range k).map fun j => bs.getD j 0 * fs.getD (8 + j) 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem lookup_instr (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {kind : Word} {i : ℕ} {fs bs : List EF} (hf : lookupWidth kind ≤ fs.length)
    (hb : 16 ≤ bs.length) (flat : Arr m (l.getD 3 0) (fs.map packed))
    (beta : Arr m (l.getD 16 0) (bs.map packed)) (instr : kind = 2#256 ∧ i = 1)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 71 ≤ u.length →
      (∀ j, j < 47 → j ≠ 42 → j ≠ 44 → u.getD j 0 = l.getD j 0) →
      u.getD 42 0 = packed (lookupFp kind fs bs i) →
      WeightedAddr kind fs bs i (u.getD 44 0) → K .next u m) :
    SExecs R env instrLookup l m K := by
  rw [lookupWidth, ite_eq_left instr.1] at hf
  have f0 : m.load (l.getD 3 0 + 32#256) = packed (fs.getD 0 0) := flat.at (j := 0) (by omega)
  have b12 : m.load (l.getD 16 0 + 416#256) = packed (bs.getD 12 0) :=
    beta.at (j := 12) (by omega)
  have b15 : m.load (l.getD 16 0 + 512#256) = packed (bs.getD 15 0) :=
    beta.at (j := 15) (by omega)
  yul_run using henv
  repeat
    first | refine fun_add_b_spec ?_ | refine fun_mulPacked_spec ?_
    rw [one_one]
    yul_run using henv
  yul_locals
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ k : ℕ, k ≤ 12 ∧ 71 ≤ u.length ∧
    (∀ j, j < 47 → j ≠ 42 → u.getD j 0 = l.getD j 0) ∧ u.getD 69 0 = BitVec.ofNat 256 k ∧
    u.getD 42 0 = packed (instrSum fs bs k) ∧ M = m) ?_ ?_
  · refine ⟨0, by decide, ?_, fun j hj ne => ?_, ?_, ?_, rfl⟩
    all_goals yul_locals
    · exact hl
    · rw [b12, f0, b15, mulW_packed, addW_packed, addW_packed, instrSum, const_cast,
        Nat.cast_ofNat, two_mul, show sum ((List.range 0).map fun j => bs.getD j 0 *
          fs.getD (8 + j) 0) = 0 by rfl, add_zero]
  rintro u M ⟨k, hk, hu, same, idx, acc, rfl⟩
  yul_run using henv
  · rename_i stop
    rw [idx, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (12#256 : Word).toNat = 12 by rfl] at stop
    have k12 : k = 12 := by omega
    subst k
    refine h u hu (fun j hj a _ => same _ hj a) ?_ fun ne _ => (ne instr.1).elim
    rw [lookupFp, ite_eq_left instr]
    exact acc
  repeat
    first | refine fun_add_b_spec ?_ | refine fun_mulPacked_spec ?_
    rw [one_one]
    yul_run using henv
  yul_locals
  subst_vars
  rename_i more _ _
  rw [idx, bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
    show (12#256 : Word).toNat = 12 by rfl] at more
  refine fun _ => ⟨k + 1, more, hu, fun j hj ne => ?_, ?_, ?_, trivial⟩
  · yul_locals
    exact same j hj ne
  · rw [idx, ← BitVec.ofNat_add]
  · rw [same 16 (by decide) (by decide), same 3 (by decide) (by decide), idx,
      ← BitVec.ofNat_add, elemAddr, elemAddr, beta.at (j := k) (by omega),
      flat.at (j := 8 + k) (by omega), acc, mulW_packed, addW_packed,
      instrSum, instrSum, List.range_succ, List.map_append, List.map_singleton, sum_snoc, ← add_assoc]

end ZkEvm
