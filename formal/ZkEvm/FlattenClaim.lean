module

public import ZkEvm.ClaimLoad
public import ZkEvm.ClaimAlloc

@[expose] public section

/-! The optimized claims contract expands calldata directly into the padded coefficient array. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem claim_loop (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {M : Machine} {src n value : Word}
    (within : src.toNat + 32 * n.toNat ≤ env.calldata.size)
    {l : List Word} (hl : 10 ≤ l.length)
    (source : l.getD 0 0 = src) (size : l.getD 1 0 = n) (val : l.getD 2 0 = value)
    (out : l.getD 3 0 = m.load 64#256) (zero : l.getD 7 0 = 0#256)
    (init : ClaimPrefix m M (claimPoint env src n) value 0)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) N, u.getD 3 0 = m.load 64#256 →
      ClaimPrefix m N (claimPoint env src n) value ((claimPoint env src n).length + 1) →
      K .next u N) :
    SExecs R env (fun_flattenClaim.body.drop 8) l M K := by
  refine SExecs.loop ?_
  refine STurns.inv (fun u N => ∃ i : ℕ, i ≤ n.toNat + 1 ∧ 10 ≤ u.length ∧
    (∀ j, j < 4 → u.getD j 0 = l.getD j 0) ∧ u.getD 7 0 = BitVec.ofNat 256 i ∧
    ClaimPrefix m N (claimPoint env src n) value i) ?_ ?_
  · exact ⟨0, Nat.zero_le _, hl, fun _ _ => rfl, zero, init⟩
  rintro u N ⟨i, hi, hu, same, idx, pre⟩
  have arg := (same _ (by decide)).trans size
  have ptr := (same _ (by decide)).trans out
  repeat yul_step
  · rename_i stop
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      arg, idx, BitVec.lt_def, ofNat_toNat_lt (by omega)] at stop
    refine h u N ptr ?_
    rw [claimPoint_length, show n.toNat + 1 = i by omega]
    exact pre
  · rename_i more
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, arg, idx,
      BitVec.lt_def, ofNat_toNat_lt (by omega)] at more
    refine SExecs.append (a := flattenBody.take 2) (b := flattenBody.drop 2) ?_
    refine claim_load hcd hu within ((same _ (by decide)).trans source) arg
      ((same _ (by decide)).trans val) (by omega) idx fun v hv keep word => ?_
    rw [andThen_next]
    refine claim_store henv hf hv (by rw [claimPoint_length]; omega) pre
      ((keep _ (by decide)).trans ptr) ((keep _ (by decide)).trans idx) word ?_
    intro w U hw kept step next
    rw [turnEnd_next]
    yul_run
    exact fun _ => ⟨i + 1, by omega, hw, fun j hj =>
      (kept _ (by omega)).trans ((keep _ (by omega)).trans (same _ hj)), step, next⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 550000 in
/-- Success implies every calldata word and the final value were canonical.
The coefficient array is zero-padded to the next multiple of eight. -/
theorem fun_flattenClaim_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {src n value : Word} {Q : List Word → Machine → Prop}
    (within : src.toNat + 32 * n.toNat ≤ env.calldata.size)
    (h : ∀ (es : List EF) (e : EF), claimPoint env src n = es.map packed → value = packed e →
      ∀ M, Arr M (m.load 64#256) ((es ++ [e]).flatMap coeffWords ++
        List.replicate (flatCount n.toNat - 5 * (n.toNat + 1)) 0) →
      free M = free m + 32 + 32 * flatCount n.toNat → free M < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i) → Q [m.load 64#256] M) :
    SCall R env fun_flattenClaim [src, n, value] m Q := by
  refine SCall.intro ?_
  refine SExecs.append (a := fun_flattenClaim.body.take 8) (b := fun_flattenClaim.body.drop 8) ?_
  refine claim_alloc henv hcd hf (ws := claimPoint env src n)
    (by rw [List.length_append, List.length_replicate]; exact le_rfl) ?_ ?_
  · exact (claimPoint_length env src n).symm
  intro l M len same ptr zero init
  rw [andThen_next]
  refine claim_loop henv hcd hf within len (same 0 (by decide)) (same 1 (by decide))
    (value := value) (same 2 (by decide)) ptr zero init fun u N p result => ?_
  obtain ⟨es, e, point, last, arr, fm, fit, kept⟩ := result.done
  rw [claimPoint_length] at arr fm
  show Q [u.getD 3 0] N
  rw [p]
  exact h es e point last N arr fm fit kept

end ZkEvm
