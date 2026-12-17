module

public import ZkEvm.InputCopy

@[expose] public section

/-! The constraints contract's selector, offsets and checks before the one calldata copy. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The function selected by the `evaluate` selector. -/
def consBody : List Stmt := yesAt (yesAt Constraints.main 1) 0

def consCl (env : Env) : ℕ := 4 + (cdw env 708).toNat
def consCh (env : Env) : ℕ := 4 + (cdw env 740).toNat
def consPoint (env : Env) : ℕ := 4 + (cdw env 772).toNat

structure VerifiedHead (env : Env) : Prop where
  low : 804 ≤ env.calldata.size
  claims : (cdw env 708).toNat < 2 ^ 64
  challenges : (cdw env 740).toNat < 2 ^ 64
  point : (cdw env 772).toNat < 2 ^ 64
  length : consPoint env + 32 + 32 * (cdArr env (consPoint env)).length ≤ env.calldata.size

private theorem checked_size {n : ℕ} (hn : n < 2 ^ 256)
    (h : Evm.bool ((BitVec.ofNat 256 n + ~~~3#256).slt 800#256) = 0) :
    804 ≤ n ∧ BitVec.ofNat 256 n + ~~~3#256 = BitVec.ofNat 256 (n - 4) := by
  rw [bool_eq_zero, BitVec.slt_eq_decide, decide_eq_false_iff_not,
    show (800#256 : Word).toInt = 800 by rfl, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add,
    ofNat_toNat_lt hn, show (~~~3#256 : Word).toNat = 2 ^ 256 - 4 by rfl] at h
  have hmin : 804 ≤ n := by split at h <;> omega
  refine ⟨hmin, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_add, ofNat_toNat_lt hn, show (~~~3#256 : Word).toNat = 2 ^ 256 - 4 by rfl,
    ofNat_toNat_lt (by omega)]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem cons_check {l : List Word} (hl : 25 ≤ l.length) (hsize : env.calldata.size < 2 ^ 256)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, 25 ≤ l'.length → l'.getD 0 0 = l.getD 0 0 →
      l'.getD 1 0 = BitVec.ofNat 256 (env.calldata.size - 4) →
      l'.getD 2 0 = cdw env 708 → l'.getD 3 0 = cdw env 740 →
      VerifiedHead env → K .next l' (m.store 544#256 (cdw env 772))) :
    SExecs R env (consBody.take 16) l m K := by
  yul_run
  yul_locals
  rename_i n hn cl hc ch hh _ _ hp _ _ _ v hv _ hmin _ hcl _ hch _ hlen hend
  subst hn hc hh
  obtain ⟨low, size⟩ := checked_size hsize hmin
  rw [size]
  have small {w : Word} (b : Evm.bool (18446744073709551615#256 < w) = 0) :
      w.toNat < 2 ^ 64 := by
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      show (18446744073709551615#256 : Word).toNat = 18446744073709551615 by rfl] at b
    omega
  rw [Machine.load_store] at hp hv hend
  have ptr : (cdw env 772).toNat < 2 ^ 64 := small hp
  have len := small hlen
  have val : (4#256 + cdw env 772).toNat = consPoint env := by
    rw [BitVec.toNat_add, show (4#256 : Word).toNat = 4 by rfl, consPoint]
    omega
  change v = cdw env (4#256 + cdw env 772).toNat at hv
  rw [val] at hv
  have sum : (cdw env 772 + v <<< 5).toNat = (cdw env 772).toNat + 32 * v.toNat := by
    rw [BitVec.toNat_add, shl5_toNat len]
    omega
  change Evm.bool (BitVec.ofNat 256 env.calldata.size < cdw env 772 + v <<< 5 + 36#256) = 0 at hend
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, toNat_addLit (by omega),
    ofNat_toNat_lt hsize, sum] at hend
  refine h _ (by simpa only [List.length_set] using hl) ?_ ?_ ?_ ?_
    ⟨low, small hcl, small hch, ptr, ?_⟩
  all_goals try solve | yul_locals | yul_locals; rfl
  rw [cdArr_length, ← hv, consPoint]
  omega

end ZkEvm
