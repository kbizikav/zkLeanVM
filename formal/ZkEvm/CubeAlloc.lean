module

public import ZkEvm.CubeSpread

@[expose] public section

/-! The result array is allocated below the temporary weights, which do not advance the free pointer. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1300000 in
theorem cube_alloc (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {l : List Word} (hl : 56 ≤ l.length)
    {n : ℕ} (num : (m.load (l.getD 9 0)).toNat = n)
    {ws : List EF} (arr : Arr m (l.getD 13 0) (ws.map packed))
    (low : 96 ≤ (l.getD 13 0).toNat ∧ (l.getD 13 0).toNat + 32 + 32 * ws.length ≤ free m)
    (small : ws.length ≤ 2 ^ 16)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 56 ≤ u.length → (∀ j, j < 36 → u.getD j 0 = l.getD j 0) →
      u.getD 36 0 = m.load 64#256 → (M.load (m.load 64#256)).toNat = n → u.getD 37 0 = 0 →
      u.getD 38 0 = BitVec.ofNat 256 (free M) → (u.getD 39 0).toNat = free M + 64 * ws.length →
      Spread M (free M) ws ws.length → free M = free m + 32 + 32 * n → free M < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i) → K .next u M) :
    SExecs R env ((fun_evaluateBaseHypercube.body.drop 21).take 7) l m K := by
  refine SExecs.append (a := (fun_evaluateBaseHypercube.body.drop 21).take 6)
    (b := (fun_evaluateBaseHypercube.body.drop 27).take 1) ?_
  generalize rest : (fun_evaluateBaseHypercube.body.drop 27).take 1 = ss
  yul_run using henv
  refine allocate_zero_b_spec henv hcd hf fun M fresh fit => ?_
  rw [one_one]
  intro p ep
  subst p
  yul_run
  rename_i _ zero _ _ src _ _ stop _ read _ ptr
  yul_locals
  subst zero src stop read ptr ss
  have fm := fresh.free
  rw [num] at fm
  have saved := arr.same (m' := M) (fun i h1 h2 =>
    fresh.kept i (by rw [List.length_map] at h2; omega) (by omega))
  have len := saved.1
  rw [List.length_map] at len
  have last : (M.load 64#256 + M.load (l.getD 13 0) <<< 6).toNat =
      free M + 64 * ws.length := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, len]
    unfold free at fit ⊢
    omega
  refine cube_spread (by simpa only [List.length_set] using hl) saved (by omega) fit small
    ?_ ?_ ?_ ?_
  · yul_locals
    exact last
  · yul_locals
  · yul_locals
  intro u T hu same spread kept
  have free_eq : T.load 64#256 = M.load 64#256 :=
    load_kept (fun i lo hi => kept i (by have := c64; omega))
  have size : free T = free M := congrArg BitVec.toNat free_eq
  have dest : free m = (m.load 64#256).toNat := rfl
  refine h u T hu (fun j hj => ?_) ?_ ?_ ?_ ?_ ?_ (by rwa [size]) (size.trans fm)
    (lt_of_eq_of_lt size fit) (fun i hi ne => (kept i (by omega)).trans (fresh.kept i hi ne))
  · rw [same j (by omega)]
    yul_locals
  · rw [same 36 (by decide)]
    yul_locals
  · rw [load_kept (fun i lo hi => kept i (by omega)), fresh.len, num]
  · rw [same 37 (by decide)]
    yul_locals
    rfl
  · rw [same 38 (by decide), size, free, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    yul_locals
  · rw [same 39 (by decide), size]
    yul_locals
    exact last

end ZkEvm
