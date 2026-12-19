module

public import ZkEvm.ExecutionState
public import ZkEvm.LeafLoop

@[expose] public section

/-! Each address constraint uses the same flag computed for the corresponding operand. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 850000 in
theorem execution_address (henv : env.self.funs = funs)
    {xs ys bs : List EF} (rows : ExecutionRows m xs ys bs) (width : 20 ≤ xs.length)
    {l : List Word} (r : ExecRegs m xs l)
    {i : ℕ} (hi : i < 3) (idx : l.getD 354 0 = BitVec.ofNat 256 i)
    {M : Machine} (s : ExecState m M xs (execAddr xs bs i))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) T, 376 ≤ u.length → (∀ j, j < 355 → u.getD j 0 = l.getD j 0) →
      ExecState m T xs (execAddr xs bs (i + 1)) → K .next u T) :
    SExecs R env (loopAt airExec 35) l M K := by
  have hl := r.len
  yul_run using henv
  refine usr_addLanes_c_spec ?_
  rw [one_one]
  yul_run using henv
  refine usr_subLanes_d_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_zero_spec ?_
  yul_run using henv
  yul_locals
  subst_vars
  have two : 2#256 + BitVec.ofNat 256 i = BitVec.ofNat 256 (2 + i) := (BitVec.ofNat_add ..).symm
  have eight : 8#256 + BitVec.ofNat 256 i = BitVec.ofNat 256 (8 + i) := (BitVec.ofNat_add ..).symm
  have x1 : M.load (M.load 640#256 + 64#256) = packed (xs.getD 1 0) :=
    rows.col s.mem width 1 (by decide)
  rw [r.ptr, r.flags, idx, shl5 i, two, eight, s.cache.flags i hi,
    rows.index s.mem width (2 + i) (by omega), x1, rows.index s.mem width (8 + i) (by omega),
    addW_packed, subW_packed, mulW_packed]
  refine h _ _ (by simpa only [List.length_set] using r.len) (fun j hj => ?_) ?_
  · yul_locals
  · rw [execAddr_succ]
    exact s.push (addrCheck xs i) (by rw [execAddr_len]; omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem execution_addresses (henv : env.self.funs = funs)
    {xs ys bs : List EF} (rows : ExecutionRows m xs ys bs) (width : 20 ≤ xs.length)
    {l : List Word} (r : ExecRegs m xs l) {M : Machine} (s : ExecState m M xs (execBus xs bs))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) T, ExecRegs m xs u → (∀ j, j < 326 → u.getD j 0 = l.getD j 0) →
      ExecState m T xs (execAddr xs bs 3) → K .next u T) :
    SExecs R env ((airExec.drop 33).take 3) l M K := by
  refine SExecs.append (a := (airExec.drop 33).take 2) (b := (airExec.drop 35).take 1) ?_
  generalize rest : (airExec.drop 35).take 1 = ss
  yul_run
  subst ss
  refine SExecs.loop ?_
  refine STurns.inv (fun u T => ∃ i : ℕ, i ≤ 3 ∧ 376 ≤ u.length ∧
    (∀ j, j < 348 → u.getD j 0 = l.getD j 0) ∧ u.getD 354 0 = BitVec.ofNat 256 i ∧
    ExecState m T xs (execAddr xs bs i)) ?_ ?_
  · have hl := r.len
    refine ⟨0, by decide, ?_, fun j hj => ?_, ?_, ?_⟩
    · simpa only [List.length_set] using hl
    · yul_locals
    · yul_locals
      assumption
    · simpa [execAddr] using s
  rintro u T ⟨i, hi, hu, same, idx, st⟩
  refine SEval1.pure2 (fun _ _ => rfl) (SEval1.lit (SEval1.var ⟨fun done => ?_, fun more => ?_⟩))
  · rw [andThen_next]
    refine SExecs.nil ?_
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, idx, ofNat_toNat_lt (by omega)] at done
    change ¬ i < 3 at done
    have : i = 3 := by omega
    subst i
    exact h u T (r.kept hu same) (fun j hj => same j (by omega)) st
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, idx, ofNat_toNat_lt (by omega)] at more
  change i < 3 at more
  refine execution_address henv rows width (r.kept hu same) more idx st ?_
  intro v N hv eq t
  rw [turnEnd_next]
  yul_run
  rename_i w hw
  rw [eq 354 (by decide), idx, ← BitVec.ofNat_add] at hw
  subst w
  refine fun _ => ⟨i + 1, more, ?_, fun j hj => ?_, ?_, t⟩
  all_goals yul_locals
  · exact hv
  · exact (eq j (by omega)).trans (same j hj)

end ZkEvm
