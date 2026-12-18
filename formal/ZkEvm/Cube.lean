module

public import ZkEvm.CubeLow
public import ZkEvm.CubeFinish

@[expose] public section

/-! The optimized base hypercube evaluation computes the full multilinear extension on success. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 640000 in
theorem fun_evaluateBaseHypercube_spec (henv : env.self.funs = funs)
    (hcd : env.calldata.size < 2 ^ 256) {evals point : Word} {vs : List Word} {ps : List EF}
    {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (hE : Arr m evals vs) (he : 96 ≤ evals.toNat ∧ evals.toNat + 32 + 32 * vs.length ≤ free m)
    (hA : Arr m point (ps.map packed))
    (hp : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * ps.length ≤ free m)
    (h : vs.length = 2 ^ ps.length → (∀ j, j < vs.length → (vs.getD j 0).toNat < 2130706433) →
      ∀ m', free m ≤ free m' → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [packed (Verifier.dotProduct (evalEq ps)
        (vs.map fun v => EF.ofBase ((v.toNat : ℕ) : F)))] m') :
    SCall R env fun_evaluateBaseHypercube [evals, point] m Q := by
  refine SCall.intro ?_
  refine SExecs.append (a := fun_evaluateBaseHypercube.body.take 11)
    (b := fun_evaluateBaseHypercube.body.drop 11) ?_
  refine cube_size henv (vs := vs) (ps := ps) ?_ ?_ ?_ ?_
  · exact le_rfl
  · exact hE
  · exact hA
  intro l hl init zero size shape large small
  have src : l.getD 0 0 = evals := init 0 (by decide)
  have pt : l.getD 1 0 = point := init 1 (by decide)
  rw [andThen_next]
  refine SExecs.append (a := (fun_evaluateBaseHypercube.body.drop 11).take 5)
    (b := fun_evaluateBaseHypercube.body.drop 16) ?_
  refine cube_split henv hcd hf hl (ps := ps) (by rw [pt]; exact hA)
    (by rw [pt]; exact hp) ?_
  intro u M hu same highPtr lo high fm first
  have pt' := (same 1 (by decide)).trans pt
  have hi' := same 8 (by decide)
  have orig : free m = (m.load 64#256).toNat := rfl
  have next : free M = (M.load 64#256).toNat := rfl
  rw [andThen_next]
  refine SExecs.append (a := (fun_evaluateBaseHypercube.body.drop 16).take 5)
    (b := fun_evaluateBaseHypercube.body.drop 21) ?_
  refine cube_low henv hcd (by omega) hu (ps := ps) ?_ ?_ (by rw [hi', lo]) (by omega) ?_
  · rw [pt']
    exact hA.same (fun i h1 h2 => first i (by rw [List.length_map] at h2; omega) (by omega))
  · rw [pt']
    omega
  intro v T hv saved lowPtr low ft _ second
  rw [hi'] at low
  have savedHigh := (saved 9 (by decide)).trans highPtr
  have savedSrc := (saved 0 (by decide)).trans ((same 0 (by decide)).trans src)
  have hx : (evalEq (ps.take (l.getD 8 0).toNat)).length = 2 ^ (l.getD 8 0).toNat := by
    rw [evalEq_length, List.length_take, min_eq_left large]
  have hy : (evalEq (ps.drop (l.getD 8 0).toNat)).length = 2 ^ (u.getD 10 0).toNat := by
    rw [evalEq_length, List.length_drop, lo]
  have hn : ps.length = (l.getD 8 0).toNat + (u.getD 10 0).toNat := by omega
  have mem : ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → T.byte i = m.byte i :=
    fun i hi ne => (second i (by omega) ne).trans (first i hi ne)
  rw [andThen_next]
  refine cube_finish henv hcd (by omega) hv ?_ (vs := vs) ?_ ?_ ?_
    (xs := evalEq (ps.take (l.getD 8 0).toNat)) ?_ ?_
    (ys := evalEq (ps.drop (l.getD 8 0).toNat)) ?_ ?_ ?_ ?_ ?_
  · rw [saved 2 (by decide), same 2 (by decide), zero]
  · rw [saved 3 (by decide), same 3 (by decide), size]
  · rw [savedSrc]
    exact hE.same (fun i h1 h2 => mem i (by omega) (by omega))
  · rw [savedSrc]
    omega
  · rw [savedHigh]
    exact high.same (fun i h1 h2 => second i (by rw [List.length_map, hx] at h2; omega) (by omega))
  · rw [savedHigh, hx]
    omega
  · rw [lowPtr]
    exact low
  · rw [lowPtr, hy]
    omega
  · rw [hy]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · rw [hx, hy, ← pow_add, ← hn, shape]
  intro valid w O growth fit save result
  show Q [w.getD 2 0] O
  rw [result, hx, hy, ← dot_split hn shape]
  exact h shape valid O (by omega) fit fun i hi ne => (save i (by omega) ne).trans (mem i hi ne)

end ZkEvm
