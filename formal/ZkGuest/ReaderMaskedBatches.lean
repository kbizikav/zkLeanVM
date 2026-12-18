module

public import ZkGuest.ReaderMaskedSwitch
public import ZkGuest.SaltedBatches
public import ZkGuest.ReaderFolding
public import ZkGuest.ReaderCoeff

@[expose] public section

/-! Each batch absorbs the mask sum and samples its scalar before folding. Only inherited masks carry the additional inverse power of two. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

variable {m : Memory} {i : ℕ} {fp : F} {rel : Relation}

def epsilon (m : Memory) (fp : F) (i : ℕ) := ef m (slot m fp (146 + i))
def gammas (m : Memory) (fp : F) (i : ℕ) := efs m (slot m fp (151 + i)) (width i)
def maskScale (m : Memory) (fp : F) (i : ℕ) :=
  epsilon m fp i * ((EF.ofBase 2).pow (width i)).inv

def batchRel (m : Memory) (fp : F) (i : ℕ) (r : Relation) : Relation :=
  { target := ef m (afterClaim m fp i)
    terms := r.terms.map fun t => { t with coeff := t.coeff * epsilon m fp i }
    masks := r.masks.map (·.map (· * maskScale m fp i)) ++ (gammas m fp i).map (powers · zkWhirEll)
    challenges := r.challenges ++ gammas m fp i }

def batchSize (i : ℕ) := 8 + foldCells (width i) (grind i)

theorem batch_of (post : SaltedBatches.Post Poseidon.permute m fp) (hi : i ≤ 4) :
    SaltedBatches.Batch Poseidon.permute m fp i := by
  obtain ⟨_, ⟨_, a, _⟩, ⟨_, b, _⟩, ⟨_, c, _⟩, ⟨_, d, _⟩, e⟩ := post
  interval_cases i <;> assumption

theorem turn_of (post : SaltedBatches.Post Poseidon.permute m fp) (hi : i < 4) :
    Turn.Post Poseidon.permute m i fp := by
  obtain ⟨_, a, b, c, d, _⟩ := post
  interval_cases i <;> assumption

theorem batch_read {b : Bool} (zeros : cells m 8 8 = List.replicate 8 0)
    (h : SaltedBatches.Batch Poseidon.permute m fp i) (hi : i ≤ 4)
    (target : rel.target = ef m (SaltedBatches.claimAt m fp i)) :
    Span m (stateAt m fp i) (afterState m fp i) b false (batchSize i)
      (replayBatch Poseidon.permute rel (width i) (grind i)) (batchRel m fp i rel) := by
  obtain ⟨mid, v, start, receipt, x, y, z, addr, claim, rounds, _⟩ := h
  have small : width i < P := by interval_cases i <;> decide +kernel
  have check := folding_span (bits := grind i) zeros (fun h => h) small rounds
  rw [claim, addr, ← target] at check
  rw [replayBatch, batchSize]
  refine (single (b := b) receipt x y z).bind (squeeze.start ?_)
  refine check.bind (k := 0) ?_
  rw [batchRel, maskScale, epsilon, addr]
  exact Span.result _

theorem batch_copy (h : SaltedBatches.Batch Poseidon.permute m fp i) :
    gammas m fp i = efs m (fp + 10 + natToF (5 * before i)) (width i) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, copied⟩ := h
  refine List.map_congr_left fun j hj => ?_
  have eq := copied j (List.mem_range.mp hj)
  rw [Nat.mul_add, natToF_add, natToF_add, ← add_assoc, ← add_assoc] at eq
  exact eq.symm

theorem last_gammas (m : Memory) (fp : F) (i : ℕ) (r : Relation) :
    lastN (batchRel m fp i r).challenges (width i) = gammas m fp i := by
  have val := lastN_append r.challenges (gammas m fp i)
  rw [gammas, length_efs] at val
  exact val

theorem batch_point (h : SaltedBatches.Batch Poseidon.permute m fp i) (hi : i ≤ 4)
    (prev : rel.challenges = efs m (fp + 10) (before i)) :
    (batchRel m fp i rel).challenges = efs m (fp + 10) (before (i + 1)) := by
  have inc : before (i + 1) = before i + width i := by interval_cases i <;> rfl
  rw [inc, efs_add]
  exact congrArg₂ (· ++ ·) prev (batch_copy h)

end ZkGuest.Reader.Masked
