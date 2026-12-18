module

public import ZkGuest.SaltedFold
public import ZkGuest.Parameters
public import ZkGuest.Merkle

@[expose] public section

/-! A code switch authenticates the old rows, returns two roots and uses one power sequence for both contributions to the new claim. -/

namespace ZkGuest.SaltedSwitch

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open ZkGuest.Reader

def count (i : ℕ) := (stepConfig.oracle i).randomness
def height (i : ℕ) := (stepConfig.oracle i).logHeight
def bits (i : ℕ) := (stepConfig.rounds.getD i default).queryPowBits
def chunks (i : ℕ) :=
  leafWidth (if i == 0 then 2 ^ (stepConfig.oracle i).fold else 5 * 2 ^ (stepConfig.oracle i).fold) / 8

variable (π : List F → List F) (m : Memory) (i : ℕ)

def Post (fp : F) : Prop :=
  let a := fun k => cell m (fp + k)
  Receipt π m 2 (a 2) (a 13) (a 8) ∧
  Sampled π m 1 (a 13) (a 16) (a 10) ∧
  Receipt π m 1 (a 16) (a 18) (a 19) ∧
  cell m (a 19 + 5) = 0 ∧ cell m (a 19 + 6) = 0 ∧ cell m (a 19 + 7) = 0 ∧
  Ground π m (bits i) (a 18) (a 20) ∧
  Sampled π m ((count i + 7) / 8) (a 20) (a 50) (a 51) ∧
  Pos π m (a 50) 8 (a 6) false none true ∧
  cell m (a 6 + 16) = cell m (a 50 + 16) ∧
  a 9 = a 8 + 8 ∧
  ∃ w out p, w = twoAdicGenerator (height i) ∧
    Batch π m (height i) (chunks i) w (natToF (count i)) (a 51) (a 4) (a 11) (a 55) ∧
    SaltedFold.Folded m (i == 0) (stepConfig.oracle i).fold (count i) (a 55) (a 5) out ∧
    Powers m (count i + 2) (a 6 + 8) p ∧ a 12 = p + 5 ∧
    ef m (a 7) = ef m (a 3) + (ef m (a 19) * ef m (a 12) +
      dotSum m false out (a 12 + 5) (count i))

theorem target {a b c d e f g h j k l : F} {n : ℕ} (pos : 0 < n)
    (prod : ef m a = ef m b * ef m c)
    (ptr : d = c + 5)
    (dot : ef m e = extVal m .dotProduct false f d 0 n)
    (subptr : g = h)
    (sum : ef m h = ef m a + ef m e)
    (dst : j = k)
    (total : ef m k = ef m l + ef m g) :
    ef m j = ef m l + (ef m b * ef m c + dotSum m false f (c + 5) n) := by
  rw [dst, total, subptr, sum, prod, dotSum_of m pos dot, ptr]

theorem cursor {a b s t v : F} (frame : a = b + s)
    (next : cell m (t + 16) = v)
    (same : cell m (b + (s + 16)) = v) :
    cell m (a + 16) = cell m (t + 16) := by rw [frame, add_assoc, same, next]

end ZkGuest.SaltedSwitch
