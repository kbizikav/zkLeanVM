module

public import ZkGuest.SaltedBatches

@[expose] public section

/-! Rows hold 38 extra coefficients. Each switch row sits after its own sumcheck masks and before any masks from the following batch. -/

namespace ZkGuest.Reveals

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open ZkGuest.Reader SaltedBatches

def start (i : ℕ) := if i = 0 then 346 else 354 + 20 * i
def short (i : ℕ) := (List.range (width i)).map fun j => (start i + j, zkWhirEll)
def long (i : ℕ) := (341 + i, SaltedSwitch.count i + 1)

def plan :=
  short 0 ++ [long 0] ++ short 1 ++ [long 1] ++ short 2 ++ [long 2] ++ short 3 ++ [long 3] ++ short 4

def chunks (n : ℕ) := (5 * n + 7) / 8
def rowSize (n : ℕ) := n + stepConfig.maskQueries

variable (π : List F → List F) (m : Memory)

def Read (n : ℕ) (fs dst ptr : F) : Prop :=
  Received π m (chunks n) fs dst ptr ∧
    ∀ j, 5 * n ≤ j → j < 8 * chunks n → cell m (ptr + natToF j) = 0

inductive Rows (fp : F) : F → F → List (ℕ × ℕ) → Prop
  | nil {fs : F} : Rows fp fs fs []
  | cons {fs mid dst : F} {j n : ℕ} {xs : List (ℕ × ℕ)} :
      Read π m (rowSize n) fs mid (slot m fp j) →
      Rows fp mid dst xs → Rows fp fs dst ((j, n) :: xs)

def Directory (fp : F) : Prop :=
  slot m fp 334 = fp + 335 ∧ slot m fp 340 = fp + 341 ∧
    ∀ i < 5, slot m fp (335 + i) = fp + natToF (start i)

def Post (fp : F) : Prop :=
  let a := slot m fp
  Receipt π m 2 (a 316) (a 324) (a 326) ∧
  Receipt π m 1 (a 324) (a 328) (a 329) ∧
  cell m (a 329 + 5) = 0 ∧ cell m (a 329 + 6) = 0 ∧ cell m (a 329 + 7) = 0 ∧
  a 330 = a 328 + 8 ∧
  Read π m 21 (a 328) (a 331) (a 333) ∧
  Directory m fp ∧ Rows π m fp (a 331) (a 447) plan

end ZkGuest.Reveals
