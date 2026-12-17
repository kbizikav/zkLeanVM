module

public import ZkEvm.FractionCall
public import ZkEvm.FractionBus

@[expose] public section

/-! All fractions of an execution, extension or hash section, including the bus. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1100000 in
/-- The three length bounds are supplied by the caller of the unchecked reads.
The AIR contribution is the actual pair at the start of the array. -/
theorem fun_fractions_high_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {kind height point f c a B : Word} {air fs bs : List EF} {γ : EF}
    {Q : List Word → Machine → Prop} (hk : ¬kind < 2#256)
    (nf : lookupWidth kind ≤ fs.length) (nb : 16 ≤ bs.length) (na : 2 ≤ air.length)
    (airArr : Arr m a (air.map packed)) (flatArr : Arr m f (fs.map packed))
    (g : m.load c = packed γ) (bp : m.load (c + 32#256) = B) (betaArr : Arr m B (bs.map packed))
    (aBound : 96 ≤ a.toNat ∧ a.toNat + 32 + 32 * air.length ≤ free m)
    (fBound : 96 ≤ f.toNat ∧ f.toNat + 32 + 32 * fs.length ≤ free m)
    (cBound : 96 ≤ c.toNat ∧ c.toNat + 64 ≤ free m)
    (bBound : 96 ≤ B.toNat ∧ B.toNat + 32 + 32 * bs.length ≤ free m)
    (h : ∀ M nums dens,
      Arr M nums (((List.range (fractionCount kind)).map (tableNum kind air)).map packed) →
      Arr M dens (((List.range (fractionCount kind)).map (tableDen kind fs bs air γ)).map packed) →
      nums.toNat = free m → dens.toNat = free m + 32 + 32 * fractionCount kind →
      free M = free m + 2 * (32 + 32 * fractionCount kind) →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i) → Q [nums, dens] M) :
    SCall R env fun_fractions [kind, height, point, f, c, a] m Q := by
  refine fractions_call henv hcd hf bp cBound (num := tableNum kind air)
    (den := tableDen kind fs bs air γ) rfl h ?_
  intro l M len k _ _ fl ch ap freeN low count b rows kept K finish
  have air' := arr_kept airArr aBound.1 (by rw [List.length_map]; exact aBound.2) kept
  have flat := arr_kept flatArr fBound.1 (by rw [List.length_map]; exact fBound.2) kept
  have beta := arr_kept betaArr bBound.1 (by rw [List.length_map]; exact bBound.2) kept
  have gamma : M.load c = packed γ := (load_kept fun i lo hi =>
    kept i (by omega) (by omega)).trans g
  refine SExecs.ite (SEval1.var ⟨fun wrong => ?_, fun _ => ?_⟩)
  · rw [low, bool_ne_zero, decide_eq_true_iff] at wrong
    exact (hk wrong).elim
  refine SExecs.nil ?_
  rw [andThen_next]
  refine SExecs.append (a := highPart.take 6) (b := fun_fractions.body.drop 15) ?_
  refine fractions_bus henv len k na (by rw [ap]; exact air') (by rw [ch, freeN]; omega)
    (by rw [ch]; exact gamma) rows fun u N hu same isExec out => ?_
  rw [andThen_next]
  have six := same 6 (by decide)
  have seven := same 7 (by decide)
  refine fractions_tail henv (initial := M) (γ := γ) (air := air) hu hk nf nb
    ?_ ?_ ?_ ?_ ?_ ?_ ((same _ (by decide)).trans k) isExec ((same _ (by decide)).trans count) ?_ ?_
  · rw [same _ (by decide), fl]; exact flat
  · rw [same _ (by decide), b]; exact beta
  · rw [same _ (by decide), ch, six, freeN]; omega
  · rw [same _ (by decide), ch]; exact gamma
  · rw [same _ (by decide), fl, six, freeN]; exact fBound.2
  · rw [same _ (by decide), b, six, freeN]; exact bBound.2
  · rw [six, seven]; exact out
  intro v O num den wrote
  rw [six, seven] at wrote
  exact finish _ _ _ (num.trans six) (den.trans seven) wrote

end ZkEvm
