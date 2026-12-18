module

public import ZkGuest.ReaderMaskedTurns

@[expose] public section

/-! The five batches and four switches consume 576 cells. Every authenticated opening consumed by the switches precedes the base-case openings. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

structure Saved (m : Memory) (fp : F) where
  a : Addition m fp 0
  b : Addition m fp 1
  c : Addition m fp 2
  d : Addition m fp 3

variable {m : Memory} {fp : F} {r : Relation}

def Saved.beforeLast (p : Saved m fp) (r : Relation) :=
  p.d.insert (p.c.insert (p.b.insert (p.a.insert r)))

def Saved.finalState (p : Saved m fp) (r : Relation) :=
  batchState m fp 4 (p.beforeLast r)

def toBase (root : List F) (r : Relation) : VerifierM Id ZSt := do
  let mask ← nextBaseScalars Poseidon.permute 8
  let rel ← replayBatch Poseidon.permute r (width 0) (grind 0)
  forIn (List.range' 0 4) (([(mask, width 0)], rel, root) : ZSt) (switchStep stepConfig)

theorem base_split (root : List F) (r : Relation) :
    openRounds stepConfig root r = (toBase root r >>= baseCase stepConfig) := by
  simp only [toBase, openRounds, bind_assoc]
  rfl

theorem Saved.point (p : Saved m fp) (post : SaltedBatches.Post Poseidon.permute m fp)
    (start : r.challenges = []) :
    (p.finalState r).2.1.challenges = efs m (fp + 10) 22 := by
  have head : r.challenges = efs m (fp + 10) (before 0) := start
  exact batch_point (batch_of post (by decide : 4 ≤ 4)) (by decide)
    (p.d.copied post (by decide) (p.c.copied post (by decide)
      (p.b.copied post (by decide) (p.a.copied post (by decide) head))))

theorem to_base (zeros : cells m 8 8 = List.replicate 8 0)
    (post : SaltedBatches.Post Poseidon.permute m fp) (start : r.challenges = [])
    (claim : r.target = ef m (slot m fp 4)) :
    ∃ p : Saved m fp, WithPaths m (slot m fp 2) (slot m fp 316) false false 576
      (toBase (cells m (slot m fp 3) 8) r) (p.finalState r) := by
  obtain ⟨_, root, _, mask⟩ := post.1
  have first := batch_read (b := true) (rel := r) zeros (batch_of post (i := 0) (by decide)) (by decide) claim
  have empty : r.challenges = efs m (fp + 10) (before 0) := start
  obtain ⟨a, ra⟩ := run_turn zeros post (by decide) empty
  obtain ⟨b, rb⟩ := run_turn zeros post (by decide) (a.copied post (by decide) empty)
  have p2 := b.copied post (by decide) (a.copied post (by decide) empty)
  obtain ⟨c, rc⟩ := run_turn zeros post (by decide) p2
  obtain ⟨d, rd⟩ := run_turn zeros post (by decide) (c.copied post (by decide) p2)
  refine ⟨⟨a, b, c, d⟩, ?_⟩
  rw [toBase, ← root]
  refine (block_span (b := false) mask.1).withPaths.bind (k := 568) ?_
  refine first.withPaths.bind (k := 416) ?_
  rw [List.range'_succ, List.forIn_cons]
  refine ra.bind (k := 312) ?_
  dsimp only
  rw [List.range'_succ, List.forIn_cons]
  refine rb.bind (k := 208) ?_
  dsimp only
  rw [List.range'_succ, List.forIn_cons]
  refine rc.bind (k := 104) ?_
  dsimp only
  rw [List.range'_succ, List.forIn_cons]
  refine rd.bind (k := 0) ?_
  dsimp only
  rw [List.range'_zero, List.forIn_nil]
  exact (Span.result _).withPaths

end ZkGuest.Reader.Masked
