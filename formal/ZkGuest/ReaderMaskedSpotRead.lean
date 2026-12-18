module

public import ZkGuest.ReaderMaskedCarry

@[expose] public section

/-! The two duplex operations and all six Merkle batches use the guest's saved sponge state. No new transcript cell is consumed by this part of the verifier. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

variable {m : Memory} {fp : F} {r : Relation} {p : Saved m fp}

theorem Saved.mask_count (p : Saved m fp) (empty : r.masks = []) :
    (p.finalState r).2.1.masks.length = 26 := by
  have eq := congrArg List.length (p.mask_lengths empty)
  rw [List.length_map, List.length_map] at eq
  exact eq

set_option maxHeartbeats 600000 in
theorem spots_read {dst : F} {out : List EF}
    (one : ef m 32 = 1) (zero : ef m 8 = 0) (zeros : cells m 8 8 = List.replicate 8 0)
    (roots : slot m fp 140 = fp + 141) (dir : Reveals.Directory m fp)
    (call : SpotChecks.Call Poseidon.permute m fp) (empty : r.masks = [])
    (tail : Span m (slot m fp 1416) dst false false 48 (afterMasks p r) out) :
    WithPaths m (slot m fp 1349) dst false false 48 (afterFresh p r) out := by
  dsimp only [SpotChecks.Call, SpotChecks.Post] at call
  obtain ⟨input, trees, blind, short, long, scalar, ⟨first, cursor, power, second, cursor',
    sample, opened, masks, combined, check⟩, ret⟩ := call
  rw [input] at first cursor
  rw [trees, roots] at opened
  rw [blind] at masks
  rw [short] at combined
  rw [scalar, long] at check
  rw [ret] at sample
  let a := slot m (slot m fp 1417)
  have ok : Authenticated m fp (a 78) (a 82) := by
    intro i hi
    have paths := paths_of (nq := 38) (by decide) (by decide +kernel) (opened i hi)
    rw [add_assoc] at paths
    refine ⟨a (127 + 80 * i), ?_⟩
    simpa only [a, slot, natToF_add, show natToF 141 = 141 from rfl] using paths
  have auth := paths_of (nq := 38) (by decide) (by decide +kernel) masks
  have reads := auth.read (be := false) (width := 26) (by decide) (by decide)
  rw [afterFresh, maskChecks, p.mask_count empty]
  refine (advanceSpan zeros (pos_duplex _ _ first) cursor).withPaths.start (squeeze.withPaths.start ?_)
  refine (advanceSpan zeros (pos_duplex _ _ second) cursor').withPaths.start ?_
  rw [show (require (decide (stepConfig.maskLogDomain ≤ 24)) : VerifierM Id Unit) =
    pure () from rfl, pure_bind]
  refine (indices_span (n := 38) zeros (by decide) sample 14).withPaths.start ?_
  refine (ok.carry p r).withPaths.start (reads.withPaths.start ?_)
  rw [indices, leafRows, zipped_checks, pure_bind]
  · exact tail.withPaths
  intro j hj
  have lt := List.mem_range.mp hj
  rw [show stepConfig.maskLogDomain = 14 from rfl, auth.at_point _ lt]
  exact beq_iff_eq.mpr (spot_eq one zero dir power combined (check j lt))

end ZkGuest.Reader.Masked
