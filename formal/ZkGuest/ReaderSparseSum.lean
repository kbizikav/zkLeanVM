module

public import ZkGuest.ReaderSubtotal

@[expose] public section

/-! Sparse rows are unrolled in the guest. Execution reuses coefficient addresses computed in the initial combination. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

namespace Subtotal

variable {m : Memory} {p q r v u z w : F} {a b c t : EF} {xs : List EF} {P M N T : Prop}

theorem unrolled (addr : u = z) (mul : t = ef m p * ef m u) (add : b = a + t)
    (move : q = p + 5) (rest : Subtotal m q r b c xs) :
    Subtotal m p r a c (ef m z :: xs) := by
  subst u
  exact step move mul add rest

theorem row (h : u = z ∧ t = ef m p * ef m u ∧ b = a + t ∧ q = p + 5 ∧ P)
    (rest : P → Subtotal m q r b c xs) : Subtotal m p r a c (ef m z :: xs) :=
  unrolled h.1 h.2.1 h.2.2.1 h.2.2.2.1 (rest h.2.2.2.2)

theorem rowEnd (h : u = z ∧ t = ef m p * ef m u ∧ v = w ∧ ef m w = a + t ∧ q = p + 5 ∧ P) :
    Subtotal m p q a (ef m v) [ef m z] := by
  rw [h.2.2.1]
  exact unrolled h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1 nil

theorem reused (h : u = z ∧ t = ef m p * ef m u ∧ b = a + t ∧ P)
    (g : q = p + 5 ∧ M ∧ N ∧ T)
    (rest : P → T → Subtotal m q r b c xs) : Subtotal m p r a c (ef m z :: xs) :=
  unrolled h.1 h.2.1 h.2.2.1 g.1 (rest h.2.2.2 g.2.2.2)

theorem reusedEnd (h : u = z ∧ t = ef m p * ef m u ∧ v = w ∧ ef m w = a + t ∧ P)
    (g : q = p + 5 ∧ T) : Subtotal m p q a (ef m v) [ef m z] := by
  rw [h.2.2.1]
  exact unrolled h.1 h.2.1 h.2.2.2.1 g.1 nil

end Subtotal

scoped macro "sparseRows " h:term:arg n:num : term => do
  let mut result : Lean.Term ← `(Subtotal.rowEnd)
  for _ in [:n.getNat - 2] do
    result ← `(fun more => Subtotal.row more $result)
  `(Subtotal.row $h $result)

scoped macro "reusedRows " h:term:arg g:term:arg n:num : term => do
  let mut result : Lean.Term ← `(Subtotal.reusedEnd)
  for _ in [:n.getNat - 2] do
    result ← `(fun more moves => Subtotal.reused more moves $result)
  `(Subtotal.reused $h $g $result)

variable {m : Memory} {fp : F} {opened : F → Prop}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem sparse_exec (p18 : Rec18.Post Poseidon.permute m opened fp)
    (p19 : Rec19.Post Poseidon.permute m fp) :
    Subtotal m (cell m (fp + 4941)) (cell m (fp + 5150)) (fieldAt m fp 28)
      (fieldAt m fp 8000) (samples m (cell m (fp + 7792)) execIndices) := by
  obtain ⟨ptr, mul, add, rest⟩ := afterFacts p19 88
  obtain ⟨move, _, _, moves⟩ := afterFacts p18 40
  rw [ptr] at add
  rw [samples, execIndices, List.map_cons, Nat.mul_zero, natToF_zero, add_zero]
  exact Subtotal.step move mul add (reusedRows rest moves 18)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem sparse_ext (p20 : Rec20.Post Poseidon.permute m fp) :
    Subtotal m (cell m (fp + 8053)) (cell m (fp + 8275)) (fieldAt m fp 28)
      (fieldAt m fp 8269) (samples m (cell m (fp + 8055)) extIndices) := by
  obtain ⟨addr, ptr, mul, add, move, rest⟩ := afterFacts p20 26
  rw [ptr] at add
  exact Subtotal.unrolled addr mul add move (sparseRows rest 17)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem sparse_perm (p20 : Rec20.Post Poseidon.permute m fp) :
    Subtotal m (cell m (fp + 8323)) (cell m (fp + 8762)) (fieldAt m fp 28)
      (fieldAt m fp 8756) (samples m (cell m (fp + 8325)) permIndices) := by
  obtain ⟨addr, ptr, mul, add, move, rest⟩ := afterFacts p20 133
  rw [ptr] at add
  exact Subtotal.unrolled addr mul add move (sparseRows rest 35)

end ZkGuest.Reader
