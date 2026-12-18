module

public import ZkGuest.ReaderMaskedBalance
public import ZkGuest.RevealWeights

@[expose] public section

/-! The final three challenges extend the same 22 coordinates already used by the switches. Each switch skips the coordinates that preceded it. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

variable {m : Memory} {fp : F} {r : Relation} {i : ℕ}

def lastPoint (m : Memory) (fp : F) := efs m (slot m fp 1419) 3

def fullPoint (m : Memory) (fp : F) := efs m (slot m fp 6) 25

theorem point_eq (p : Saved m fp) (post : SaltedBatches.Post Poseidon.permute m fp)
    (h : RevealWeights.Sum.Post Poseidon.permute m fp) (init : r.challenges = []) :
    (p.finalState r).2.1.challenges ++ lastPoint m fp = fullPoint m fp := by
  obtain ⟨_, a, b, c, _⟩ := h
  rw [p.point post init, fullPoint, show slot m fp 6 = fp + 10 from post.1.1,
    show 25 = 22 + 3 from rfl, efs_add]
  refine congrArg (efs m (fp + 10) 22 ++ ·) ?_
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  change j < 3 at this
  interval_cases j <;> simp only [Nat.reduceMul, guest_code, add_zero]
  exacts [a.symm, b.symm, c.symm]

theorem suffix_point (post : SaltedBatches.Post Poseidon.permute m fp) (hi : i < 4) :
    (fullPoint m fp).drop (before (i + 1)) =
      efs m (RevealWeights.point m fp i) (stepConfig.oracle (i + 1)).vars := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, addr, _⟩ :=
    batch_of post (by omega : i + 1 ≤ 4)
  specialize addr (Nat.succ_ne_zero i)
  have eq : 25 = before (i + 1) + (stepConfig.oracle (i + 1)).vars := by
    interval_cases i <;> rfl
  rw [fullPoint, eq, efs_add, List.drop_left' (length_efs _ _ _), RevealWeights.point,
    show 224 + 32 * i = 192 + 32 * (i + 1) by omega, addr]

theorem Addition.value_eq (a : Addition m fp i) (post : SaltedBatches.Post Poseidon.permute m fp)
    (hi : i < 4) : tW a.terms (fullPoint m fp) = RevealWeights.value m fp i := by
  rw [a.valid.weight, suffix_point post hi]
  rfl

theorem masked_scale (m : Memory) (fp : F) (i : ℕ) (r : Relation) (ch : List EF) :
    tW (batchRel m fp i r).terms ch = epsilon m fp i * tW r.terms ch :=
  tW_scale _ _ _

theorem Addition.total (a : Addition m fp i) (post : SaltedBatches.Post Poseidon.permute m fp)
    (hi : i < 4) (r : Relation) : tW (a.insert r).terms (fullPoint m fp) =
      epsilon m fp i * tW r.terms (fullPoint m fp) + RevealWeights.value m fp i := by
  rw [Addition.insert, afterSwitch]
  dsimp only
  rw [tW_append, masked_scale, a.value_eq post hi]

private theorem later (post : RevealSums.Suffix.Post m fp) (hi : i < 4) :
    RevealSums.suffix m fp i = RevealSums.suffix m fp (i + 1) * epsilon m fp (i + 1) := by
  rw [post.2.2 i hi, epsilon, show 146 + (i + 1) = 147 + i by omega]

set_option maxHeartbeats 500000 in
theorem Saved.total (p : Saved m fp) (r : Relation) (post : SaltedBatches.Post Poseidon.permute m fp)
    (scales : RevealSums.Suffix.Post m fp) (weights : RevealWeights.Post m fp) :
    tW (p.finalState r).2.1.terms (fullPoint m fp) =
      RevealWeights.scale m fp * (ef m (slot m fp 7) + tW r.terms (fullPoint m fp)) := by
  rw [Saved.finalState, batchState, Saved.beforeLast]
  dsimp only
  rw [masked_scale, p.d.total post (by decide), p.c.total post (by decide), p.b.total post (by decide),
    p.a.total post (by decide), mul_add (RevealWeights.scale m fp) (ef m (slot m fp 7)), ← weights.1,
    scales.1, zero_add]
  simp only [RevealWeights.weighted, RevealWeights.scale, later scales (by decide : 0 < 4),
    later scales (by decide : 1 < 4), later scales (by decide : 2 < 4), later scales (by decide : 3 < 4),
    Nat.reduceAdd, scales.2.1, ← show epsilon m fp 0 = ef m (slot m fp 146) from rfl]
  ring

def ReturnEq (m : Memory) (fp : F) (r : Relation) :=
  ef m (slot m fp 9) = ef m (slot m fp 8) *
    (ef m (slot m fp 7) + tW r.terms (fullPoint m fp))

theorem Saved.equation (p : Saved m fp) (post : SaltedBatches.Post Poseidon.permute m fp)
    (scales : RevealSums.Suffix.Post m fp) (weights : RevealWeights.Post m fp)
    (h : RevealWeights.Sum.Post Poseidon.permute m fp) (init : r.challenges = [])
    (eq : ReturnEq m fp r) :
    ef m (slot m fp 1420) = evalMultilinearByCoeffs ((message m fp).take 8) (lastPoint m fp).reverse *
      tW (p.finalState r).2.1.terms ((p.finalState r).2.1.challenges ++ lastPoint m fp) := by
  have val : ef m (slot m fp 8) = evalMultilinearByCoeffs
      (efs m (slot m fp 333) 8) (lastPoint m fp).reverse := coeff_value h.2.2.2.2
  rw [message, SwitchSums.take_efs (by decide), ← val, point_eq p post h init, p.total _ post scales weights,
    weights.2, eq]
  exact mul_left_comm _ _ _

end ZkGuest.Reader.Masked
