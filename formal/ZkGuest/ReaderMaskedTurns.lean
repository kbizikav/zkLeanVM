module

public import ZkGuest.ReaderMaskedBatches

@[expose] public section

/-! A switch immediately precedes the next masked sumcheck. Its saved data must describe the extra terms and mask in that same sumcheck. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

def maskTree (m : Memory) (fp : F) (i : ℕ) : List F × ℕ :=
  (cells m (slot m fp (141 + i)) 8, (if i = 0 then 0 else 1) + width i)

def batchState (m : Memory) (fp : F) (i : ℕ) (r : Relation) : ZSt :=
  ((List.range (i + 1)).map (maskTree m fp), batchRel m fp i r,
    cells m (slot m fp (135 + i)) 8)

structure Addition (m : Memory) (fp : F) (i : ℕ) where
  terms : List Term
  mask : List EF
  valid : Switched m (SaltedSwitch.count i) (stepConfig.oracle (i + 1)).vars (before (i + 1))
    (slot m fp (156 + i)) (slot m fp (160 + i)) (slot m fp (164 + i)) terms mask

variable {m : Memory} {fp : F} {i : ℕ} {rel : Relation}

def Addition.insert (extra : Addition m fp i) (r : Relation) : Relation :=
  afterSwitch (batchRel m fp i r) (ef m (SaltedBatches.claimAt m fp (i + 1))) extra.terms extra.mask

theorem Addition.copied (extra : Addition m fp i) (post : SaltedBatches.Post Poseidon.permute m fp)
    (hi : i < 4) (prev : rel.challenges = efs m (fp + 10) (before i)) :
    (extra.insert rel).challenges = efs m (fp + 10) (before (i + 1)) :=
  batch_point (batch_of post hi.le) hi.le prev

theorem run_turn (zeros : cells m 8 8 = List.replicate 8 0)
    (post : SaltedBatches.Post Poseidon.permute m fp)
    (hi : i < 4) (prev : rel.challenges = efs m (fp + 10) (before i)) :
    ∃ extra : Addition m fp i, WithPaths m (afterState m fp i) (afterState m fp (i + 1))
      false false (32 + batchSize (i + 1)) (switchStep stepConfig i (batchState m fp i rel))
      (.yield (batchState m fp (i + 1) (extra.insert rel))) := by
  obtain ⟨f, current, run, src, value, oldRoot, point, dst, updated, newRoot, maskRoot, rho,
    pts, pw⟩ := turn_of post hi
  let s := batchState m fp i rel
  have tail : lastN s.2.1.challenges (stepConfig.oracle i).fold =
      efs m (cell m (f + 5)) (stepConfig.oracle i).fold := by
    rw [point]
    exact last_gammas m fp i rel
  obtain ⟨ts, mask, valid, resume⟩ := switch_run (s := s) zeros hi run (by rw [value]; rfl)
    (by rw [oldRoot]; rfl) tail
  have size : s.2.1.challenges.length = before (i + 1) :=
    (congrArg List.length (batch_point current hi.le prev)).trans (length_efs _ _ _)
  dsimp only at valid resume
  rw [rho, pts, pw, size] at valid
  let extra : Addition m fp i := ⟨ts, mask, valid⟩
  rw [src, dst, newRoot, maskRoot, updated] at resume
  refine ⟨extra, ?_⟩
  rw [switchStep]
  apply resume
  have batch := batch_read (b := false) (rel := extra.insert rel) zeros (batch_of post hi) hi rfl
  refine batch.withPaths.bind (k := 0) ?_
  have trees : (List.range (i + 1 + 1)).map (maskTree m fp) =
      s.1 ++ [(cells m (slot m fp (141 + (i + 1))) 8, 1 + (stepConfig.oracle (i + 1)).fold)] := by
    rw [List.range_succ, List.map_append, List.map_singleton, maskTree,
      ite_eq_right (Nat.succ_ne_zero _)]
    rfl
  conv => rhs; arg 1; rw [batchState, trees]
  exact (Span.result _).withPaths

end ZkGuest.Reader.Masked
