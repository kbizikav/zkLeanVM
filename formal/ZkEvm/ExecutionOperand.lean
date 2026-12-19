module

public import ZkEvm.ExecutionCache
public import ZkEvm.LeafLoop

@[expose] public section

/-! The third operand uses its own frame-pointer flag. The first two share column 15. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem execution_column {l : List Word} (hl : 376 ≤ l.length)
    {i : ℕ} (hi : i < 3) (idx : l.getD 333 0 = BitVec.ofNat 256 i)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 376 ≤ u.length → (∀ j, j < 334 → u.getD j 0 = l.getD j 0) →
      u.getD 334 0 <<< 5 &&& 8160#256 = BitVec.ofNat 256 (fpIndex i) <<< 5 → K .next u m) :
    SExecs R env ((loopAt airExec 21).take 3) l m K := by
  yul_run
  all_goals
    yul_locals
    subst_vars
    rename_i guard
    rw [idx] at guard
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_
    · yul_locals
    · yul_locals
      interval_cases i <;> first | decide | exact (by contradiction)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem execution_operand (henv : env.self.funs = funs) {l : List Word} (hl : 376 ≤ l.length)
    {i : ℕ} (hi : i < 3) (idx : l.getD 333 0 = BitVec.ofNat 256 i)
    (flags : l.getD 331 0 = airFlags m) (values : l.getD 332 0 = airOperands m)
    {xs ys bs : List EF} (rows : ExecutionRows m xs ys bs) (width : 20 ≤ xs.length)
    {M : Machine} (s : AirSt m M []) (c : AirCache m M xs i)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) T, 376 ≤ u.length → (∀ j, j < 334 → u.getD j 0 = l.getD j 0) →
      AirSt m T [] → AirCache m T xs (i + 1) → K .next u T) :
    SExecs R env (loopAt airExec 21) l M K := by
  rw [← List.take_append_drop 3 (loopAt airExec 21)]
  refine SExecs.append ?_
  refine execution_column hl hi idx fun u hu same aux => ?_
  rw [andThen_next]
  yul_run using henv
  refine usr_subLanes_spec ?_
  rw [one_one]
  refine usr_subLanes_d_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine usr_addLanes_c_spec ?_
  rw [one_one]
  yul_run using henv
  refine usr_addLanes_c_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine usr_addLanes_c_spec ?_
  rw [one_one]
  yul_run using henv
  yul_locals
  rename_i _ _ wfp _ _ ptr af off col _ y z _ t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  subst t z y col off af ptr wfp
  have fp : fpIndex i < 20 := by unfold fpIndex; split <;> decide
  have sum (a : ℕ) : BitVec.ofNat 256 a + BitVec.ofNat 256 i = BitVec.ofNat 256 (a + i) :=
    (BitVec.ofNat_add ..).symm
  have eleven : 11#256 + BitVec.ofNat 256 i = BitVec.ofNat 256 (11 + i) := sum 11
  have eight : 8#256 + BitVec.ofNat 256 i = BitVec.ofNat 256 (8 + i) := sum 8
  have five : 5#256 + BitVec.ofNat 256 i = BitVec.ofNat 256 (5 + i) := sum 5
  rw [same 333 (by decide), idx, same 331 (by decide), flags, same 332 (by decide), values,
    aux, eleven, eight, five, shl5 i, rows.index s width _ fp, rows.index s width (11 + i) (by omega),
    ← packed_one, subW_packed, subW_packed]
  have pos := (s.offsets hi).1
  have t := s.store (p := airFlags m + BitVec.ofNat 256 (32 * i)) (packed (addrFlag xs i))
    (by omega) (by omega)
  have low := s.low
  have slot := t.slot (p := 640#256) (by decide) (by change 640 + 32 ≤ free m; omega)
  have orig := s.slot (p := 640#256) (by decide) (by change 640 + 32 ≤ free m; omega)
  have col1 := rows.col t width 1 (by decide)
  rw [show BitVec.ofNat 256 (32 * 1 + 32) = 64#256 from rfl] at col1
  rw [← addrFlag]
  rw [orig, ← slot, rows.index t width (11 + i) (by omega), rows.index t width (8 + i) (by omega),
    rows.index t width (5 + i) (by omega), col1, mulW_packed, mulW_packed, addW_packed,
    addW_packed, mulW_packed, addW_packed]
  obtain ⟨st, cache⟩ := c.advance s hi
  refine h _ _ (by simpa only [List.length_set] using hu) (fun j hj => ?_) ?_ ?_
  · yul_locals
    exact same j hj
  · exact st
  · exact cache

end ZkEvm
