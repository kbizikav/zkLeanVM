module

public import LeanVM.ZeroKnowledge.Base
public import LeanVM.Whir.ZkSteps

@[expose] public section

/-!
# Recover the public linear relation from the field messages

Use the same relation updates as the interactive verifier. No private polynomial or pad
is an input. The challenge tape is fixed, including all query positions.
-/

namespace LeanVM.ZeroKnowledge

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir

namespace Batch

def rounds {n d : ℕ} (tails : Tails n d EF) (ch : Vec n EF) : List (List EF × EF) :=
  List.ofFn fun j => (List.ofFn (tails j), ch j)

/-- Restore the constant using a shared inverse of two across all rounds. -/
def restore (target : EF) (tail : List EF) : List EF :=
  (target - Verifier.sum tail) * (2 : EF)⁻¹ :: tail

def replay (target : EF) : List (List EF × EF) → List (List EF × EF) × EF
  | [] => ([], target)
  | (tail, x) :: rest =>
    let coeffs := restore target tail
    let (rounds, last) := replay (evalUnivariate coeffs x) rest
    ((coeffs, x) :: rounds, last)

theorem replay_checked (target : EF) (rs : List (List EF × EF)) :
    sumcheckClaim target (replay target rs).1 = some (replay target rs).2 := by
  induction rs generalizing target with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨tail, x⟩ := a
    have h : (restore target tail).headD 0 + Verifier.sum (restore target tail) = target := by
      have h2 : (2 : EF) ≠ 0 := by simpa using Whir.two_pow_ne_zero_EF 1
      simp only [restore, List.headD_cons, sum_eq, List.sum_cons]
      field_simp
      ring
    rw [replay, sumcheckClaim, ite_eq_left h]
    exact ih _

def finish {n : ℕ} (rel : Relation) (eps : EF) (xs : Vec n EF) (sent : View n 2) : Relation :=
  batchRel rel eps n (List.ofFn xs)
    (replay (eps * rel.target + sent.2) (rounds sent.1 xs)).2

end Batch

namespace Opening

/-- Draws other than the OOD points, which are averaged separately. -/
structure Draws (c : WhirConfig) where
  positions : Positions c
  eps : Round c → EF
  gammas : ∀ i : Round c, Vec (c.oracle i.val).fold EF
  nu : Switch c → EF
  gamma : EF

/-- Sent before the base case, plus the last oracle's opened rows, in column order. -/
structure Prefix (c : WhirConfig) where
  first : Initial c
  next : Later c
  answers : OOD c
  batches : Batches c

variable {c : WhirConfig}

def replayBatch (d : Draws c) (v : Prefix c) (rel : Relation) (i : Round c) : Relation :=
  Batch.finish rel (d.eps i) (d.gammas i) (v.batches i)

def answers (d : Draws c) (rho : OOD c) (v : Prefix c) (i : Switch c) : List (EF × EF × ℕ) :=
  let old := c.oracle i.val
  let slots := old.randomness + oodCount c i
  let vals := folded i.castSucc (d.gammas i.castSucc) v.first v.next
  swAnswers old.logHeight slots old.randomness (List.ofFn (rho i))
    (List.ofFn (v.answers i)) (List.ofFn (d.positions.oracle i.castSucc)) (List.ofFn vals)

def switchRel (d : Draws c) (rho : OOD c) (v : Prefix c) (rel : Relation)
    (i : Switch c) : Relation :=
  let slots := (c.oracle i.val).randomness + oodCount c i
  let sw := (answers d rho v i).foldl
    (swStep (c.oracle (i.val + 1)).vars slots rel.challenges.length (d.nu i))
    (List.replicate slots 0, [], rel.target, d.nu i)
  swRel rel sw

def replaySwitch (d : Draws c) (rho : OOD c) (v : Prefix c) (rel : Relation)
    (i : Switch c) : Relation :=
  replayBatch d v (switchRel d rho v rel i) i.succ

/-- The initial relation is `Whir.startRel` on the public statement and pad claim. -/
def relation (d : Draws c) (rho : OOD c) (start : Relation) (v : Prefix c) : Relation :=
  (List.finRange c.nRounds).foldl (replaySwitch d rho v) (replayBatch d v start 0)

def lastFold (d : Draws c) (b : Initial c) (e : Later c) : Base.Last c :=
  folded (Fin.last _) (d.gammas (Fin.last _)) b e

end Opening
end LeanVM.ZeroKnowledge
