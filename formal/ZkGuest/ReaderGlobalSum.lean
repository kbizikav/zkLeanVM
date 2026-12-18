module

public import ZkGuest.ReaderGlobalTerms

@[expose] public section

/-! The guest starts at the carry from opening and skips exactly one out-of-domain coefficient. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {opened : F → Prop}

set_option maxRecDepth 6000 in
theorem global_sum (p1 : Rec1.Post Poseidon.permute m fp)
    (p18 : Rec18.Post Poseidon.permute m opened fp) (p19 : Rec19.Post Poseidon.permute m fp) :
    Subtotal m (cell m (fp + 4851) + 5) (cell m (fp + 4941)) (fieldAt m fp 7660)
      (ef m (fp + 7786))
      (globals (efs m (cell m (fp + 7659)) 24) (busClaims m fp).2.1 (publicPoint m fp)) := by
  obtain ⟨stride, first, _, _, n2, _, _, n3, _, _, n4, _, _, n5, _⟩ := afterFacts p18 6
  have n6 := (afterFacts p18 28).1
  have n7 := (afterFacts p18 37).1
  obtain ⟨a, m1, b, w1, s1, _⟩ := afterFacts p19 16
  obtain ⟨c, m2, w2, s2, _⟩ := afterFacts p19 26
  obtain ⟨m3, w3, s3, _⟩ := afterFacts p19 37
  obtain ⟨m4, w4, s4, _⟩ := afterFacts p19 51
  obtain ⟨m5, s5, _⟩ := afterFacts p19 63
  obtain ⟨m6, s6, _⟩ := afterFacts p19 75
  rw [stride, ood_count p1, mul_one] at first
  rw [a, m1, mul_assoc] at w1
  rw [b] at s1
  rw [c, m2, mul_assoc] at w2
  rw [m3, mul_assoc] at w3
  rw [m4, mul_assoc] at w4
  rw [global_cells p1 p19, ← first]
  exact Subtotal.step n2 w1 s1 (Subtotal.step n3 w2 s2 (Subtotal.step n4 w3 s3
    (Subtotal.step n5 w4 s4 (Subtotal.step n6 m5 s5 (Subtotal.step n7 m6 s6 Subtotal.nil)))))

end ZkGuest.Reader
