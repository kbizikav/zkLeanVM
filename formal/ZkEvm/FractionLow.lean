module

public import ZkEvm.FractionCall
public import ZkEvm.FractionLoop

@[expose] public section

/-! The LogUp fractions for the memory and bytecode. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- All heights below 256 keep the initial shift by height exact. The Yul
checks themselves give the input lengths on every successful execution. -/
theorem fun_fractions_low_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {kind height point f c air B : Word} {pt fs bs : List EF} {γ : EF}
    {Q : List Word → Machine → Prop} (hk : kind < 2#256) (hh : height.toNat < 256)
    (pointArr : Arr m point (pt.map packed)) (flatArr : Arr m f (fs.map packed))
    (g : m.load c = packed γ) (bp : m.load (c + 32#256) = B) (betaArr : Arr m B (bs.map packed))
    (pBound : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * pt.length ≤ free m)
    (fBound : 96 ≤ f.toNat ∧ f.toNat + 32 + 32 * fs.length ≤ free m)
    (cBound : 96 ≤ c.toNat ∧ c.toNat + 64 ≤ free m)
    (bBound : 96 ≤ B.toNat ∧ B.toNat + 32 + 32 * bs.length ≤ free m)
    (h : ∀ M nums dens, Arr M nums (((List.range 8).map (lowNum fs)).map packed) →
      Arr M dens (((List.range 8).map (lowDen kind height.toNat pt fs bs γ)).map packed) →
      nums.toNat = free m → dens.toNat = free m + 288 → free M = free m + 576 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i) → Q [nums, dens] M) :
    SCall R env fun_fractions [kind, height, point, f, c, air] m Q := by
  refine fractions_call henv hcd hf bp cBound (num := lowNum fs)
    (den := lowDen kind height.toNat pt fs bs γ) (n := 8) (by rw [fractionCount, ite_eq_left hk])
    (fun M nums dens ns ds start next endp => h M nums dens ns ds start (by omega) (by omega)) ?_
  intro l M len k hgt p fl ch _ freeN low _ b rows kept K finish
  have point' := arr_kept pointArr pBound.1 (by rw [List.length_map]; exact pBound.2) kept
  have flat := arr_kept flatArr fBound.1 (by rw [List.length_map]; exact fBound.2) kept
  have beta := arr_kept betaArr bBound.1 (by rw [List.length_map]; exact bBound.2) kept
  have gamma : M.load c = packed γ := (load_kept fun i lo hi =>
    kept i (by omega) (by omega)).trans g
  refine SExecs.ite ?_
  refine SEval1.var ⟨fun _ => ?_, fun failed => ?_⟩
  case refine_2 =>
    rw [low, bool_eq_zero, decide_eq_false_iff_not] at failed
    exact failed hk |>.elim
  refine SExecs.append (a := lowPart.take 5) (b := lowPart.drop 5) ?_
  refine integerMle henv len (pt := pt) (by rw [p]; exact point') fun u hu ueq addr => ?_
  rw [andThen_next]
  refine SExecs.append (a := (lowPart.drop 5).take 6) (b := lowPart.drop 11) ?_
  refine fractions_checks henv hu fun v hv veq _ nb nf => ?_
  rw [ueq _ (by decide), b, beta.1, List.length_map] at nb
  rw [ueq _ (by decide), fl, flat.1, List.length_map] at nf
  have same : ∀ i, i < 17 → v.getD i 0 = l.getD i 0 :=
    fun i hi => (veq i (by omega)).trans (ueq i hi)
  rw [andThen_next]
  refine SExecs.append (a := (lowPart.drop 11).take 11) (b := lowPart.drop 22) ?_
  refine low_seed henv hv ((same _ (by decide)).trans k) ((same _ (by decide)).trans hgt) hk hh
    nb (by rw [same _ (by decide), b]; exact beta) ((veq _ (by decide)).trans addr) ?_
  intro w hw weq isMem step term last
  rw [andThen_next]
  have same' : ∀ i, i < 17 → w.getD i 0 = l.getD i 0 :=
    fun i hi => (weq i hi).trans (same i hi)
  have six := same' 6 (by decide)
  have seven := same' 7 (by decide)
  have four := (same' 4 (by decide)).trans ch
  have beta' := (same' 16 (by decide)).trans b
  have flat' := (same' 3 (by decide)).trans fl
  refine fractions_low_loop henv hw nf nb (γ := γ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ isMem step term last ?_
  · rw [flat']
    exact flat
  · rw [beta']
    exact beta
  · rw [six, seven]
    exact rows
  · rw [four, six, freeN]
    omega
  · rw [four]
    exact gamma
  · rw [flat', six, freeN]
    exact fBound.2
  · rw [beta', six, freeN]
    exact bBound.2
  intro z N q r out
  rw [six, seven] at out
  exact finish .leave z N (q.trans six) (r.trans seven) out

end ZkEvm
