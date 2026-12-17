module

public import ZkEvm.ExecutionInit

@[expose] public section

/-! The two scratch arrays each occupy three words and stay disjoint from the evaluator. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


private theorem scratch_growth {cd : Array UInt8} {p : Word}
    (hf : 672 ≤ free m) (fit : free m + 96 < 2 ^ 64) (size : m.load 512#256 = 96#256) :
    Growth m ((m.store 64#256 (m.load 64#256 + 96#256)).write (m.load 64#256).toNat
      (readBytes cd p.toNat ((m.store 64#256 (m.load 64#256 + 96#256)).load 512#256).toNat)) 96 := by
  have := c64
  have count : (96#256 : Word).toNat = 96 := rfl
  have addr : (m.load 64#256).toNat = free m := rfl
  rw [Machine.load_store_ne _ _ (by decide), size]
  refine ⟨?_, fun i ne out => ?_⟩
  · rw [Machine.load_write_ne _ _ (Or.inl (by omega)), Machine.load_store]
  · rw [Machine.byte_write_ne _ _ (by rw [readBytes_length]; omega),
      Machine.byte_store_ne _ _ (by omega)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 950000 in
theorem air_space (henv : env.self.funs = funs) {l : List Word}
    {M : Machine} (hl : 376 ≤ l.length) (hf : 672 ≤ free m) (size : m.load 512#256 = 96#256)
    (frame : Growth m M 544) (fit : free m + 544 < 2 ^ 64)
    (ev : Evl M (m.load 64#256) (airValues m) 14 [])
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) T, 376 ≤ u.length → (∀ j, j < 331 → u.getD j 0 = l.getD j 0) →
      u.getD 331 0 = airFlags m → u.getD 332 0 = airOperands m → AirSt m T [] → K .next u T) :
    SExecs R env ((airExec.drop 15).take 4) l M K := by
  have addr : (m.load 64#256).toNat = free m := rfl
  have pos : (airValues m).toNat = free m + 64 := toNat_addLit (by omega)
  have slot : (512#256 : Word).toNat = 512 := rfl
  have fm := frame.free_eq (by omega)
  have size' := (frame.read (addr := 512#256) (by omega) (by omega)).trans size
  yul_run using henv
  refine allocate_memory_68348_spec fun cap => ?_
  intro p hp
  subst p
  yul_run using henv
  yul_locals
  have g1 := scratch_growth (cd := env.calldata) (p := BitVec.ofNat 256 env.calldata.size)
    (by omega) cap size'
  generalize first : Machine.write _ _ _ = N at g1 ⊢
  have fn := g1.free_eq (by omega)
  have size'' := (g1.read (addr := 512#256) (by omega) (by omega)).trans size'
  refine allocate_memory_68348_spec fun cap' => ?_
  intro q hq
  subst q
  yul_run
  yul_locals
  have g2 := scratch_growth (cd := env.calldata) (p := BitVec.ofNat 256 env.calldata.size)
    (by omega) cap' size''
  generalize second : Machine.write _ _ _ = T at g2 ⊢
  have both := g1.trans g2 (by omega)
  have firstPtr : M.load 64#256 = airFlags m := by
    rw [frame.next, airFlags, airValues, BitVec.add_assoc]
    rfl
  refine h _ T (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_
    ⟨hf, by omega, frame.trans both (by omega), ev.kept (fun j hj => both.kept j (by omega) (by omega))⟩
  · yul_locals
  · yul_locals
    exact firstPtr
  · yul_locals
    rw [g1.next, firstPtr]
    rfl

end ZkEvm
