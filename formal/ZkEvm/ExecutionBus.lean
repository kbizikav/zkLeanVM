module

public import ZkEvm.ExecutionState

@[expose] public section

/-! The bus emits its multiplicity and fingerprint before the twelve vanishing constraints. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem execution_bus (henv : env.self.funs = funs) {l : List Word} (hl : 376 ≤ l.length)
    (beta : l.getD 326 0 = airBeta m) (ptr : l.getD 329 0 = m.load 64#256)
    (flags : l.getD 331 0 = airFlags m) (values : l.getD 332 0 = airOperands m)
    {xs ys bs : List EF} (rows : ExecutionRows m xs ys bs) (width : 20 ≤ xs.length)
    {M : Machine} (s : AirSt m M []) (c : AirCache m M xs 3)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) T, ExecRegs m xs u → (∀ j, j < 326 → u.getD j 0 = l.getD j 0) →
      ExecState m T xs (execBus xs bs) → K .next u T) :
    SExecs R env ((airExec.drop 22).take 11) l M K := by
  refine SExecs.append (a := (airExec.drop 22).take 7) (b := (airExec.drop 29).take 4) ?_
  refine executionFlags_spec henv (by omega) (rows.val s) ?_
  intro u len same add deref mult
  have x16 : M.load (M.load 640#256 + 544#256) = packed (xs.getD 16 0) :=
    rows.col s width 16 (by decide)
  have x17 : M.load (M.load 640#256 + 576#256) = packed (xs.getD 17 0) :=
    rows.col s width 17 (by decide)
  have x18 : M.load (M.load 640#256 + 608#256) = packed (xs.getD 18 0) :=
    rows.col s width 18 (by decide)
  have x19 : M.load (M.load 640#256 + 640#256) = packed (xs.getD 19 0) :=
    rows.col s width 19 (by decide)
  rw [x18, flagAddW_packed] at add
  rw [x18, subW_packed, mulW_packed] at deref
  rw [x18, x16, x17, flagPrecompileW_packed] at mult
  have regs : ExecRegs m xs u := ⟨by omega, (same 329 (by decide)).trans ptr,
    (same 331 (by decide)).trans flags, (same 332 (by decide)).trans values, add, deref⟩
  rw [andThen_next]
  yul_run using henv
  yul_locals
  subst_vars
  rw [regs.ptr, regs.values, same 326 (by decide), beta, mult]
  have pos := s.positions.1
  have addr : (m.load 64#256).toNat = free m := rfl
  have room := rows.betaRoom.2
  refine fun_bus_spec henv s.eval (s.input rows.beta rows.betaRoom) (by rw [rows.betaLen])
    (.inl (by omega)) (.inl (by omega)) c.first c.second c.third x19 (by decide) ?_
  intro N ev keep
  yul_run
  obtain ⟨st, hk⟩ := s.write ev keep
  refine h _ _ (regs.kept ?_ (fun j hj => ?_)) (fun j hj => ?_) ⟨st, c.kept s hk⟩
  · simpa only [List.length_set] using regs.len
  · yul_locals
  · yul_locals
    exact same j (by omega)

end ZkEvm
