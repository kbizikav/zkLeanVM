module

public import ZkGuest.ReaderWhirValues
public import ZkGuest.ClaimReduction

@[expose] public section

/-! Each unrolled multiply-add advances the coefficient pointer by one extension element. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {opened : F → Prop}

def Remaining (m : Memory) (ptr : F) (a : EF) (xs : List EF) (out : EF) : Prop :=
  out = a + Verifier.dotProduct (efs m (ptr + 5) xs.length) xs

namespace Remaining

variable {a t b x out : EF} {p q : F} {xs : List EF}

theorem done : Remaining m p a [] a := by
  rw [Remaining, Air.dotProduct_nil_right, add_zero]

theorem step (move : q = p + 5) (mul : t = x * ef m q) (add : b = t + a)
    (rest : Remaining m q b xs out) : Remaining m p a (x :: xs) out := by
  unfold Remaining at *
  rw [List.length_cons, first_ef, Air.dotProduct_cons, ← move, rest, add, mul]
  ring

theorem advance {P : Prop} (facts : q = p + 5 ∧ t = x * ef m q ∧ b = t + a ∧ P)
    (rest : P → Remaining m q b xs out) : Remaining m p a (x :: xs) out :=
  step facts.1 facts.2.1 facts.2.2.1 (rest facts.2.2.2)

-- The last addition also records the pointer passed to the opening routine.
theorem finish {P : Prop} {r s : F}
    (facts : q = p + 5 ∧ t = x * ef m q ∧ r = s ∧ ef m s = t + a ∧ P) :
    Remaining m p a [x] (ef m r) := by
  rw [facts.2.2.1]
  exact step facts.1 facts.2.1 facts.2.2.2.1 done

end Remaining

/-- Consume a contiguous block of triples from the generated postcondition. -/
scoped macro "products " h:term:arg n:num : term => do
  let mut chain : Lean.Term ← `(Remaining.finish)
  for _ in [:n.getNat - 2] do
    chain ← `(fun more => Remaining.advance more $chain)
  `(Remaining.advance $h $chain)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3400000 in
theorem register_sum (p18 : Rec18.Post Poseidon.permute m opened fp) :
    Remaining m (cell m (fp + 4924)) (ef m (fp + 4936)) (registerValues m fp)
      (fieldAt m fp 7653) := by
  exact products (afterFacts p18 37) 247

end ZkGuest.Reader
