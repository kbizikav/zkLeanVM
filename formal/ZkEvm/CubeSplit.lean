module

public import ZkEvm.CubeSize

@[expose] public section

/-! The first table uses the high coordinates. Its allocation leaves the original point intact. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem cube_split (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {l : List Word} (hl : 56 ≤ l.length)
    {ps : List EF} (hA : Arr m (l.getD 1 0) (ps.map packed))
    (hp : 96 ≤ (l.getD 1 0).toNat ∧ (l.getD 1 0).toNat + 32 + 32 * ps.length ≤ free m)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 56 ≤ u.length → (∀ j, j < 9 → u.getD j 0 = l.getD j 0) →
      u.getD 9 0 = m.load 64#256 → (u.getD 10 0).toNat = ps.length - (l.getD 8 0).toNat →
      Arr M (m.load 64#256) ((evalEq (ps.take (l.getD 8 0).toNat)).map packed) →
      free M = free m + 32 + 32 * 2 ^ (l.getD 8 0).toNat →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i) → K .next u M) :
    SExecs R env ((fun_evaluateBaseHypercube.body.drop 11).take 5) l m K := by
  have len := hA.1
  rw [List.length_map] at len
  yul_run using henv
  refine fun_eqTable_spec henv hcd hf hA hp fun _ _ M table fm _ kept => ?_
  rw [one_one]
  intro p ep
  subst p
  yul_run using henv
  yul_locals
  refine checked_sub_spec fun hsub => ?_
  rw [one_one]
  intro n en
  subst n
  have lo : (M.load (l.getD 1 0) - l.getD 8 0).toNat = ps.length - (l.getD 8 0).toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsub),
      load_kept fun i lo hi => kept i (by omega) (by omega), len]
  yul_run using henv
  all_goals yul_locals
  rotate_left
  · rename_i bad cond
    rw [bool_eq_zero, decide_eq_false_iff_not] at cond
    exact (cond bad).elim
  refine checked_add_spec fun _ => ?_
  rw [one_one]
  intro n en
  subst n
  yul_run
  refine h _ M (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_ table fm kept
  all_goals yul_locals
  exact lo

end ZkEvm
