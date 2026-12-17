module

public import ZkEvm.CubeAlloc
public import ZkEvm.CubeBlocks
public import ZkEvm.CubeCheck
public import ZkEvm.CubeDot

@[expose] public section

/-! Joining the checked block products to the high-coordinate dot product. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 550000 in
theorem cube_finish (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {l : List Word} (hl : 56 ≤ l.length)
    (zero : l.getD 2 0 = 0#256) {vs : List Word} (size : (l.getD 3 0).toNat = vs.length)
    (vals : Arr m (l.getD 0 0) vs)
    (he : 96 ≤ (l.getD 0 0).toNat ∧ (l.getD 0 0).toNat + 32 + 32 * vs.length ≤ free m)
    {xs ys : List EF} (high : Arr m (l.getD 9 0) (xs.map packed))
    (hx : 96 ≤ (l.getD 9 0).toNat ∧ (l.getD 9 0).toNat + 32 + 32 * xs.length ≤ free m)
    (low : Arr m (l.getD 13 0) (ys.map packed))
    (hy : 96 ≤ (l.getD 13 0).toNat ∧ (l.getD 13 0).toNat + 32 + 32 * ys.length ≤ free m)
    (small : ys.length ≤ 2 ^ 16) (rows : vs.length = xs.length * ys.length)
    {K : Flow → List Word → Machine → Prop}
    (h : CubeRange vs vs.length → ∀ (u : List Word) M, free m ≤ free M → free M < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i) →
      u.getD 2 0 = packed (∑ a ∈ Finset.range xs.length, xs.getD a 0 *
        ∑ j ∈ Finset.range ys.length,
          EF.ofBase (((vs.getD (a * ys.length + j) 0).toNat : ℕ) : F) * ys.getD j 0) →
      K .next u M) :
    SExecs R env (fun_evaluateBaseHypercube.body.drop 21) l m K := by
  have len := high.1
  rw [List.length_map] at len
  refine SExecs.append (a := (fun_evaluateBaseHypercube.body.drop 21).take 7)
    (b := fun_evaluateBaseHypercube.body.drop 28) ?_
  refine cube_alloc henv hcd hf hl len low hy small ?_
  intro u M hu same dst num flag start stop spread fm lim save
  rw [andThen_next]
  refine SExecs.append (a := (fun_evaluateBaseHypercube.body.drop 28).take 4)
    (b := fun_evaluateBaseHypercube.body.drop 32) ?_
  have orig : free m = (m.load 64#256).toNat := rfl
  have ev : Arr M (u.getD 0 0) vs := by
    rw [same 0 (by decide)]
    exact vals.same (fun i lo hi => save i (by omega) (by omega))
  refine cube_blocks hu ev ?_ spread (by omega) (n := xs.length) ?_ ?_ lim rows flag start stop ?_
  · rw [same 0 (by decide), dst]
    exact he.2
  · rw [dst]
    exact num
  · rw [dst, ← orig, fm]
  intro v T hv kept test results save'
  rw [dst] at save' results
  have mem : ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → T.byte i = m.byte i :=
    fun i hi ne => (save' i hi).trans (save i hi ne)
  have size' : free T = free M :=
    congrArg BitVec.toNat (load_kept (q := 64#256) (fun i lo hi => save' i (by have := c64; omega)))
  rw [andThen_next]
  refine SExecs.append (a := (fun_evaluateBaseHypercube.body.drop 32).take 1)
    (b := fun_evaluateBaseHypercube.body.drop 33) ?_
  refine cube_check henv hv (vs := vs) ?_ ?_ test fun all => ?_
  · rw [kept 0 (by decide), same 0 (by decide)]
    exact vals.same (fun i lo hi => mem i (by omega) (by omega))
  · rw [kept 3 (by decide), same 3 (by decide), size]
  rw [andThen_next]
  refine cube_dot henv hv ?_ (ws := xs) ?_
    (ys := fun a => ∑ j ∈ Finset.range ys.length,
      EF.ofBase (((vs.getD (a * ys.length + j) 0).toNat : ℕ) : F) * ys.getD j 0) ?_
    (fun w => h all w T (by omega) (by omega) mem)
  · rw [kept 2 (by decide), same 2 (by decide), zero]
  · rw [kept 9 (by decide), same 9 (by decide)]
    exact high.same (fun i lo hi => mem i (by rw [List.length_map] at hi; omega) (by omega))
  · intro a ha
    rw [kept 36 (by decide), dst, results a ha]
    apply innerW_packed small
    intro j hj
    apply all
    rw [rows]
    exact lt_of_lt_of_le (b := (a + 1) * ys.length) (by rw [Nat.succ_mul]; omega)
      (Nat.mul_le_mul_right _ ha)

end ZkEvm
