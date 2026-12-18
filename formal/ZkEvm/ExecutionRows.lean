module

public import ZkEvm.ExecutionSpace

@[expose] public section

/-! The execution branch reads flat, shifted and beta words only from the original memory. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


structure ExecutionRows (m : Machine) (xs ys bs : List EF) : Prop where
  slot : m.load 512#256 = 96#256
  flat : Arr m (m.load 640#256) (xs.map packed)
  next : Arr m (m.load 608#256) (ys.map packed)
  beta : Arr m (airBeta m) (bs.map packed)
  flatRoom : 96 ≤ (m.load 640#256).toNat ∧
    (m.load 640#256).toNat + 32 + 32 * xs.length ≤ free m
  nextRoom : 96 ≤ (m.load 608#256).toNat ∧
    (m.load 608#256).toNat + 32 + 32 * ys.length ≤ free m
  betaRoom : 96 ≤ (airBeta m).toNat ∧ (airBeta m).toNat + 32 + 32 * bs.length ≤ free m
  betaLen : bs.length = 16

variable {M : Machine} {xs ys bs : List EF} {out : List Word}

theorem ExecutionRows.val (r : ExecutionRows m xs ys bs) (s : AirSt m M out) :
    M.load 512#256 = 96#256 := by
  have := s.low
  exact (s.slot (by decide) (by change 512 + 32 ≤ free m; omega)).trans r.slot

theorem ExecutionRows.col (r : ExecutionRows m xs ys bs) (s : AirSt m M out)
    (n : 20 ≤ xs.length) (i : ℕ) (hi : i < 20) :
    M.load (M.load 640#256 + BitVec.ofNat 256 (32 * i + 32)) = packed (xs.getD i 0) := by
  have := s.low
  rw [s.slot (p := 640#256) (by decide) (by change 640 + 32 ≤ free m; omega)]
  exact (s.input r.flat r.flatRoom).at (by omega)

theorem ExecutionRows.shift (r : ExecutionRows m xs ys bs) (s : AirSt m M out)
    (n : 2 ≤ ys.length) (i : ℕ) (hi : i < 2) :
    M.load (M.load 608#256 + BitVec.ofNat 256 (32 * i + 32)) = packed (ys.getD i 0) := by
  have := s.low
  rw [s.slot (p := 608#256) (by decide) (by change 608 + 32 ≤ free m; omega)]
  exact (s.input r.next r.nextRoom).at (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem execution_start (henv : env.self.funs = funs) {l : List Word}
    (hl : 376 ≤ l.length) (hf : 672 ≤ free m) (r : ExecutionRows m xs ys bs)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) T, 376 ≤ u.length → (∀ j, j < 326 → u.getD j 0 = l.getD j 0) →
      u.getD 326 0 = airBeta m → u.getD 329 0 = m.load 64#256 →
      u.getD 331 0 = airFlags m → u.getD 332 0 = airOperands m →
      20 ≤ xs.length → 2 ≤ ys.length → AirSt m T [] → K .next u T) :
    SExecs R env (airExec.take 19) l m K := by
  refine SExecs.append (a := airExec.take 6) (b := (airExec.drop 6).take 13) ?_
  refine execution_bounds_spec henv (by omega) ?_
  intro u hu same beta width shift _
  rw [r.flat.1, List.length_map] at width
  rw [r.next.1, List.length_map] at shift
  rw [andThen_next]
  refine SExecs.append (a := (airExec.drop 6).take 9) (b := (airExec.drop 15).take 4) ?_
  refine air_init henv (by omega) hf ?_
  intro v N hv old ptr growth lim eval
  rw [andThen_next]
  refine air_space henv hv hf r.slot growth lim eval ?_
  intro w T hw prev flags ops mem
  exact h w T hw (fun j hj => (prev j (by omega)).trans ((old j (by omega)).trans (same j hj)))
    ((prev 326 (by decide)).trans ((old 326 (by decide)).trans beta))
    ((prev 329 (by decide)).trans ptr) flags ops width shift mem

end ZkEvm
