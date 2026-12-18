module

public import ZkGuest.Reveals
public import ZkGuest.SwitchSums

@[expose] public section

/-! The five groups are accumulated left to right. Each scaling factor accounts for the folds that still follow this group. -/

namespace ZkGuest.RevealSums

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Reader Reader.Masked SaltedBatches

variable (m : Memory) (fp : F)

def suffix (i : ℕ) := ef m (slot m fp (450 + i))

def Suffix.Post : Prop :=
  ef m (slot m fp 479) = 0 ∧ suffix m fp 4 = 1 ∧ ∀ i < 4, suffix m fp i = suffix m fp (i + 1) * ef m (slot m fp (147 + i))

def row (i j : ℕ) :=
  evalUnivariate (efs m (cell m (slot m fp (335 + i) + natToF j)) 3)
    (ef m (slot m fp (151 + i) + natToF (5 * j)))

def subtotal (i n : ℕ) := ((List.range n).map (row m fp i)).sum

theorem zero (i : ℕ) : subtotal m fp i 0 = 0 := rfl

theorem next (i j : ℕ) {v w : EF}
    (prev : v = subtotal m fp i j)
    (step : w = v + row m fp i j) : w = subtotal m fp i (j + 1) := by
  rw [step, prev, subtotal, subtotal, List.range_succ, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

theorem horner (p x : F) :
    evalUnivariate (efs m p 3) (ef m x) =
      (ef m (p + 10) * ef m x + ef m (p + 5)) * ef m x + ef m p := by
  rw [efs_cons, efs_cons, efs_cons, show efs m (p + 5 + 5 + 5) 0 = [] from rfl, add_assoc,
    show (5 : F) + 5 = 10 from rfl]
  simp [evalUnivariate]

def switched (i : ℕ) :=
  let n := SaltedSwitch.count i
  mix m n (slot m fp (156 + i)) (slot m fp (160 + i)) (slot m fp (164 + i))
    (maskValue (stepConfig.oracle (i + 1)).vars
      (efs m (slot m fp (341 + i)) (n + 1 + stepConfig.maskQueries)))

def group (i : ℕ) :=
  let total := subtotal m fp i (width i)
  if i < 4 then total + switched m fp i else total

def normalizer : ℕ → F
  | 0 => 2130673921
  | 1 => 2130186241
  | 2 => 2122383361
  | 3 => 1997537281
  | _ => 1

def running : ℕ → EF
  | 0 => 0
  | 5 => ef m (fp + 1297)
  | i + 1 => ef m (fp + natToF (693 + 153 * i))

def Group.Post (m : Memory) (i : ℕ) (fp : F) : Prop :=
  ef m (slot m fp 479) = 0 →
  running m fp (i + 1) = running m fp i +
    (EF.ofBase (normalizer i) * suffix m fp i) * group m fp i

def Balance.Post : Prop :=
  Group.Post m 4 fp ∧
  ef m (slot m fp 329) + ef m (slot m fp 330) * ef m (slot m fp 317) =
    running m fp 5 + ef m (slot m fp 1313)

def Post : Prop :=
  Suffix.Post m fp ∧ Group.Post m 0 fp ∧ Group.Post m 1 fp ∧
    Group.Post m 2 fp ∧ Group.Post m 3 fp ∧ Balance.Post m fp

end ZkGuest.RevealSums
