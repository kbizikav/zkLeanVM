module

public import ZkGuest.ReaderWhirStart

@[expose] public section

/-! Frame pointers in column order, including the shared address column of each multi-cell lookup. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

theorem ptr_head {a b : F} {xs ys : List EF}
    (h : cell m a = b) (tail : xs = ys) :
    ef m (cell m a) :: xs = ef m (b + natToF 0) :: ys := by
  rw [h, natToF_zero, add_zero, tail]

theorem ptr_next {a b : F} {xs ys : List EF}
    (h : cell m a = b) (tail : xs = ys) :
    ef m (cell m a) :: xs = ef m b :: ys := by rw [h, tail]

/-- Consecutive register assignments record a vector of extension elements.
Only the first address is copied without a stride in the guest code. -/
scoped macro "ptrRow " h:ident start:num n:num : term => do
  let mut facts : Lean.Term ← `(afterFacts $h $start)
  let mut refs : Array Lean.Term := #[]
  for _ in [:n.getNat] do
    refs := refs.push (← `(($facts).1))
    facts ← `(($facts).2)
  let mut r : Lean.Term ← `(Eq.refl ([] : List EF))
  for a in refs[1:].toArray.reverse do
    r ← `(ptr_next $a $r)
  let first := refs[0]!
  `(ptr_head $first $r)

def slots (m : Memory) (fp : F) (start n : ℕ) :=
  (List.range' start n).map (fieldAt m fp)

set_option maxRecDepth 4500 in
theorem execution_slots (p14 : Rec14.Post Poseidon.permute m fp) :
    slots m fp 688 20 = efs m (cell m (fp + 4731)) 20 ∧
    slots m fp 1018 2 = efs m (cell m (fp + 4731) + natToF (5 * 20)) 2 := by
  constructor
  · exact ptrRow p14 122 20
  · rw [show natToF (5 * 20) = 100 from rfl, ← (afterFacts p14 142).1]
    exact ptrRow p14 143 2

set_option maxRecDepth 4500 in
theorem extension_slots (p15 : Rec15.Post Poseidon.permute m fp) :
    slots m fp 798 29 = efs m (cell m (fp + 4759)) 29 ∧
    slots m fp 1128 13 = efs m (cell m (fp + 4759) + natToF (5 * 29)) 13 := by
  constructor
  · exact ptrRow p15 28 29
  · rw [show natToF (5 * 29) = 145 from rfl, ← (afterFacts p15 57).1]
    exact ptrRow p15 58 13

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2600000 in
theorem poseidon_slots (p15 : Rec15.Post Poseidon.permute m fp) :
    slots m fp 908 110 = efs m (cell m (fp + 4786)) 110 := by
  exact ptrRow p15 98 110

end ZkGuest.Reader
