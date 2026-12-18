module

public import ZkEvm.ClaimPrefix

@[expose] public section

/-! The last iteration reads the claim value. All earlier iterations read the calldata point. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def flattenBody := loopAt fun_flattenClaim.body 8

def claimPoint (env : Env) (src n : Word) : List Word :=
  (List.range n.toNat).map fun j => cdw env (src.toNat + 32 * j)

theorem claimPoint_length (env : Env) (src n : Word) :
    (claimPoint env src n).length = n.toNat := by rw [claimPoint, List.length_map, List.length_range]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem claim_load (hcd : env.calldata.size < 2 ^ 256)
    {l : List Word} (hl : 10 ≤ l.length) {src n value : Word}
    (within : src.toNat + 32 * n.toNat ≤ env.calldata.size)
    (source : l.getD 0 0 = src) (size : l.getD 1 0 = n) (val : l.getD 2 0 = value)
    {i : ℕ} (hi : i ≤ n.toNat) (idx : l.getD 7 0 = BitVec.ofNat 256 i)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 10 ≤ u.length → (∀ j, j < 8 → u.getD j 0 = l.getD j 0) →
      u.getD 8 0 = (claimPoint env src n ++ [value]).getD i 0 → K .next u m) :
    SExecs R env (flattenBody.take 2) l m K := by
  have last : l.getD 7 0 = l.getD 1 0 ↔ i = n.toNat := by
    rw [idx, size, ← BitVec.toNat_inj, ofNat_toNat_lt (by omega)]
  yul_run
  all_goals
    yul_locals
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_
  all_goals yul_locals
  · rename_i w nonfinal hw
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, last] at nonfinal
    have hlti : i < (claimPoint env src n).length := by rw [claimPoint_length]; omega
    rw [hw, source, idx, shl5, toNat_addLit (by omega),
      List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton]; omega),
      List.getElem_append_left hlti]
    simp only [claimPoint, List.getElem_map, List.getElem_range, cdw]
  · rename_i w hw final
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
      not_not, last] at final
    rw [hw, val, final, ← claimPoint_length env src n, List.getD_eq_getElem _ _
      (by rw [List.length_append, List.length_singleton]; omega), List.getElem_append_right (le_refl _)]
    simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 650000 in
theorem claim_store (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {M : Machine} {l : List Word} (hl : 10 ≤ l.length)
    {ws : List Word} {value : Word} {i : ℕ} (hi : i ≤ ws.length)
    (pre : ClaimPrefix m M ws value i)
    (out : l.getD 3 0 = m.load 64#256) (idx : l.getD 7 0 = BitVec.ofNat 256 i)
    (v : l.getD 8 0 = (ws ++ [value]).getD i 0)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) N, 10 ≤ u.length → (∀ j, j < 7 → u.getD j 0 = l.getD j 0) →
      u.getD 7 0 = BitVec.ofNat 256 (i + 1) → ClaimPrefix m N ws value (i + 1) → K .next u N) :
    SExecs R env (flattenBody.drop 2) l M K := by
  yul_run using henv
  refine fun_validatePacked_spec fun valid => ?_
  obtain ⟨e, packedVal⟩ := validW_packed valid
  yul_run
  yul_locals
  subst_vars
  rw [out, idx, packedVal]
  refine h _ _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_
    (pre.push hf hi (v.symm.trans packedVal))
  all_goals yul_locals
  rw [← BitVec.ofNat_add]

end ZkEvm
