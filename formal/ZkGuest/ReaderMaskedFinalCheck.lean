module

public import ZkGuest.ReaderMaskedPoint

@[expose] public section

/-! Evaluate the last three rounds starting from the actual unmasked residual. The caller's return equation supplies the check of the new target. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

variable {m : Memory} {fp : F} {r : Relation}

def afterMasks (p : Saved m fp) (r : Relation) :=
  finalCheck stepConfig (p.finalState r) (blindClaim m fp) (blindScalar m fp)
    (message m fp) (members m fp Reveals.plan)

theorem Saved.last_read (p : Saved m fp) (zero : cells m 8 8 = List.replicate 8 0)
    (batches : SaltedBatches.Post Poseidon.permute m fp) (dir : Reveals.Directory m fp)
    (post : RevealSums.Post m fp) (h : RevealWeights.Sum.Post Poseidon.permute m fp)
    (weights : RevealWeights.Post m fp)
    (init : r.challenges = []) (empty : r.masks = []) (eq : ReturnEq m fp r) :
    Span m (slot m fp 1416) (slot m fp 5) false false 48 (afterMasks p r) (fullPoint m fp) := by
  have sc := plain_span zero (n := 3) (by decide) h.1
  rw [afterMasks, finalCheck, p.residual_eq dir post empty]
  refine sc.bind (k := 0) ?_
  have check := p.equation batches post.1 weights h init eq
  rw [tW] at check
  change ef m (slot m fp 1420) = evalMultilinearByCoeffs
    ((message m fp).take 8) (efs m (slot m fp 1419) 3).reverse *
      ((p.finalState r).2.1.terms.map fun t =>
        t.evaluate (((p.finalState r).2.1.challenges ++ efs m (slot m fp 1419) 3).drop t.skip)).sum at check
  simp only [show 2 ^ ((stepConfig.oracle stepConfig.nRounds).vars -
    (stepConfig.oracle stepConfig.nRounds).fold) = 8 from rfl, sum_eq, check, beq_self_eq_true,
    require, ↓reduceIte, pure_bind]
  rw [← point_eq p batches h init]
  exact Span.result _

end ZkGuest.Reader.Masked
