module

public import ZkGuest.ReaderMaskedWeights

@[expose] public section

/-! A first use installs the data pointer and the corresponding pad pointer in the guest's two 330-slot directories. Repeated uses do not advance the pad counter. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def wired (m : Memory) (fp : F) (t : EF) (key : ℕ) :=
  fieldAt m fp key - t * fieldAt m fp (key + 330)

inductive Assigned (m : Memory) (fp : F) : F → F → List ℕ → List ℕ → Prop where
  | nil {i} : Assigned m fp i i [] []
  | cons {i j slot key slots keys}
      (constant : cell m (fp + natToF key) = cell m (fp + natToF slot))
      (weight : cell m (fp + natToF (key + 330)) = cell m (fp + 123) + 5 * i)
      (tail : Assigned m fp (i + 1) j slots keys) :
      Assigned m fp i j (slot :: slots) (key :: keys)

namespace Assigned

variable {m : Memory} {fp i j k : F} {slots keys xs ys : List ℕ}

theorem append (a : Assigned m fp i j slots keys) (b : Assigned m fp j k xs ys) :
    Assigned m fp i k (slots ++ xs) (keys ++ ys) := by
  induction a with
  | nil => exact b
  | cons c w _ ih => exact .cons c w (ih b)

theorem counter (a : Assigned m fp i j slots keys) : j = i + natToF slots.length := by
  induction a with
  | nil => rw [List.length_nil, natToF_zero, add_zero]
  | cons _ _ _ ih =>
    rw [ih, List.length_cons, Nat.add_comm, natToF_add, add_assoc]
    rfl

theorem agrees (a : Assigned m fp i j slots keys) (t : EF) (n : ℕ) (start : i = natToF n) :
    (values n 1 (MaskedInput.values m fp slots)).map
        (LinearSem.pads (scale m fp t)).sem = keys.map (wired m fp t) := by
  induction a generalizing n with
  | nil => rfl
  | @cons i j slot key slots keys c w _ ih =>
    have inc : i + 1 = natToF (n + 1) := by rw [natToF_add, start]; rfl
    change (values n 1 ([fieldAt m fp slot] ++ MaskedInput.values m fp slots)).map _ = _
    rw [values_append, List.map_append, List.length_singleton, List.map_cons, ← ih _ inc]
    change (LinearSem.pads _).sem (sealedAt m fp n slot) :: _ = wired _ _ _ _ :: _
    rw [sample_eval, wired, sample, scale, fieldAt, fieldAt, fieldAt, c, w, start, pad, natToF_mul]
    rfl

end Assigned

end ZkGuest.Reader.Masked
