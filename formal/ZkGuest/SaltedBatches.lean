module

public import ZkGuest.SaltedSwitch
public import ZkGuest.Sumloop

@[expose] public section

/-! WHIR keeps the mask roots, batch scalars, folding points and switch data in parallel arrays. The last batch has no code switch. -/

namespace ZkGuest.SaltedBatches

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open ZkGuest.Reader

def width (i : ℕ) := (stepConfig.oracle i).fold
def before (i : ℕ) := stepConfig.numVariables - (stepConfig.oracle i).vars
def grind (i : ℕ) := (stepConfig.rounds.getD i default).foldingPowBits
def slot (m : Memory) (fp : F) (j : ℕ) := cell m (fp + natToF j)

def stateAt (m : Memory) (fp : F) (i : ℕ) :=
  slot m fp (if i = 0 then 168 else 164 + 32 * i)

def claimAt (m : Memory) (fp : F) (i : ℕ) :=
  slot m fp (if i = 0 then 4 else 165 + 32 * i)

def afterState (m : Memory) (fp : F) (i : ℕ) :=
  slot m fp (if i = 0 then 187 else 188 + 32 * i)

def afterClaim (m : Memory) (fp : F) (i : ℕ) :=
  slot m fp (if i = 0 then 188 else 189 + 32 * i)

variable (π : List F → List F) (m : Memory)

def Start.Post (fp : F) : Prop :=
  let a := slot m fp
  a 6 = fp + 10 ∧ a 135 = a 3 ∧ a 140 = fp + 141 ∧
  Receipt π m 1 (a 2) (stateAt m fp 0) (a 141)

def Batch (fp : F) (i : ℕ) : Prop :=
  let a := slot m fp
  ∃ mid v start, Receipt π m 1 (stateAt m fp i) mid v ∧
    cell m (v + 5) = 0 ∧ cell m (v + 6) = 0 ∧ cell m (v + 7) = 0 ∧
    a (146 + i) = mid + 8 ∧
    ef m start = ef m (a (146 + i)) * ef m (claimAt m fp i) + ef m v ∧
    Summed m (GRound π m 2 (grind i)) (natToF (width i)) mid start
      (afterState m fp i) (afterClaim m fp i) (a (151 + i)) ∧
    (i ≠ 0 → a (192 + 32 * i) = a 6 + natToF (5 * before i)) ∧
    ∀ j < width i, ef m (fp + natToF (10 + 5 * (before i + j))) =
      ef m (a (151 + i) + natToF (5 * j))

def Turn.Post (i : ℕ) (fp : F) : Prop :=
  let a := slot m fp
  ∃ f, Batch π m fp i ∧ SaltedSwitch.Post π m i f ∧
    cell m (f + 2) = afterState m fp i ∧ cell m (f + 3) = afterClaim m fp i ∧
    cell m (f + 4) = a (135 + i) ∧
    cell m (f + 5) = a (151 + i) ∧ cell m (f + 6) = stateAt m fp (i + 1) ∧
    cell m (f + 7) = claimAt m fp (i + 1) ∧ cell m (f + 8) = a (135 + (i + 1)) ∧
    cell m (f + 9) = a (141 + (i + 1)) ∧ cell m (f + 10) = a (156 + i) ∧
    cell m (f + 11) = a (160 + i) ∧ cell m (f + 12) = a (164 + i)

def Last.Post (fp : F) : Prop := Batch π m fp 4

def Post (fp : F) : Prop :=
  Start.Post π m fp ∧ Turn.Post π m 0 fp ∧ Turn.Post π m 1 fp ∧ Turn.Post π m 2 fp ∧
  Turn.Post π m 3 fp ∧ Last.Post π m fp

theorem firstCopy {x y : F} (one : ef m 32 = 1) (eq : ef m x = ef m y * ef m 32) :
    ef m x = ef m (y + natToF (5 * 0)) := by
  rw [eq, one, mul_one, Nat.mul_zero, natToF_zero, add_zero]

theorem copy {x y t j : F} (one : ef m 32 = 1) (ptr : t = y + j)
    (eq : ef m x = ef m t * ef m 32) : ef m x = ef m (y + j) := by rw [eq, ptr, one, mul_one]

end ZkGuest.SaltedBatches
