module

public import ZkSolidity.Transcript
import ZkLeanVM.Poly

@[expose] public section

namespace ZkSolidity.Polynomial

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

def horner (coefficients : List EF) (x : EF) : EF :=
  coefficients.reverse.foldl (fun acc c => acc * x + c) 0

def sumcheck (hash : Hash) (initial : EF) (rounds degree powBits : Nat) :
    Action (List EF × EF) := do
  let mut target := initial
  let mut point := []
  for _ in [0:rounds] do
    let cs ← readExtension (degree + 1)
    expect (cs.foldl (· + ·) (cs.headD 0) == target)
    grinding hash powBits
    let challenge ← sample hash
    point := point ++ [challenge]
    target := horner cs challenge
  pure (point, target)

theorem horner_eq (cs : List EF) (x : EF) : horner cs x = evalUnivariate cs x := by
  rw [horner, List.foldl_reverse]
  rfl

/-- Starting with the constant term counts it twice, once at zero and once at one. -/
theorem sum_eq (cs : List EF) (c : EF) : cs.foldl (· + ·) c = c + sum cs := by
  rw [ZkLeanVM.sum_eq]
  induction cs generalizing c with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

theorem sumcheck_sim (hash : Hash) (target : EF) (n degree bits : Nat) :
    Sim (sumcheck hash target n degree bits)
      (ZkLeanVM.Terminal.sumcheck (hashK hash) target n degree bits) := by
  unfold sumcheck ZkLeanVM.Terminal.sumcheck
  apply Sim.bind _ (fun _ => Sim.pure _)
  apply Sim.range
  intro _ _ acc
  apply (readExtension_sim (degree + 1)).bind
  intro cs
  rw [sum_eq]
  apply (Sim.check _).bind
  intro _
  apply (grinding_sim _ _).bind
  intro _
  apply (sample_sim _).bind
  intro x
  rw [horner_eq]
  exact Sim.pure _

end ZkSolidity.Polynomial
