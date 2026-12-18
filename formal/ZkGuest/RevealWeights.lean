module

public import ZkGuest.RevealSums

@[expose] public section

/-! Each switch weight uses the suffix of the collected point that starts just after its own batch. The return identities are multiplicative, so they also cover zero challenges. -/

namespace ZkGuest.RevealWeights

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Reader Reader.Masked SaltedBatches

variable (m : Memory)

theorem combined (n d : ℕ) (pos : 0 < d) (bound : d < 33)
    {rho pts pw p sq eq first q dst : F}
    (powers : SquaresE m d rho sq) (out : ef m eq = extVal m .eq false sq p 0 d)
    (head : ef m first = ef m eq * ef m pw)
    (body : ef m q = Verifier.dotProduct (efs m (pw + 5) n)
      ((cells m pts n).map fun x => factor (EF.ofBase x) d (efs m p d)))
    (total : ef m dst = ef m first + ef m q) :
    ef m dst = mix m n rho pts pw fun x _ => factor x d (efs m p d) := by
  have ext : Weight m (natToF d) rho p eq :=
    ⟨d, sq, rfl, bound, powers, eqProd_of m pos out⟩
  rw [total, head, extension_factor (by unfold P; omega) ext, mul_comm, body]
  rfl

variable (fp : F)

def point (i : ℕ) := slot m fp (224 + 32 * i)

def value (i : ℕ) :=
  let d := (stepConfig.oracle (i + 1)).vars
  mix m (SaltedSwitch.count i) (slot m fp (156 + i)) (slot m fp (160 + i))
    (slot m fp (164 + i)) fun x _ => factor x d (efs m (point m fp i) d)

def weighted (i : ℕ) := RevealSums.suffix m fp i * value m fp i

def scale := RevealSums.suffix m fp 0 * ef m (slot m fp 146)

def Post : Prop :=
  ef m (slot m fp 479) + weighted m fp 0 + weighted m fp 1 + weighted m fp 2 + weighted m fp 3 =
      scale m fp * ef m (slot m fp 7) ∧
    ef m (slot m fp 1420) = scale m fp * ef m (slot m fp 9)

def Sum.Post (π : List F → List F) (m : Memory) (fp : F) : Prop :=
  let a := slot m fp
  Summed m (Round π m 2) 3 (a 1416) (a 1313) (a 5) (a 1420) (a 1419) ∧
  ef m (fp + 120) = ef m (a 1419) ∧
  ef m (fp + 125) = ef m (a 1419 + 5) ∧
  ef m (fp + 130) = ef m (a 1419 + 10) ∧
  CoeffEval m 3 (a 333) (a 1419) (a 8)

end ZkGuest.RevealWeights
