module

public import ZkGuest.ReaderWhirDot

@[expose] public section

/-! The first combined target, including the program counter endpoints, is the input to the opening routine. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {opened : F → Prop} {x : List F}

theorem constant_field {p a v : F} (ptr : p = fp + a) (base : v = cell m (fp + a))
    (z1 : 0 = cell m (fp + (a + 1))) (z2 : 0 = cell m (fp + (a + 2)))
    (z3 : 0 = cell m (fp + (a + 3))) (z4 : 0 = cell m (fp + (a + 4))) :
    ef m p = EF.ofBase v := by
  rw [ptr]
  rw [← add_assoc] at z1 z2 z3 z4
  exact Zeros.ef_base base.symm z1.symm z2.symm z3.symm z4.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem initial_sum (p1 : Rec1.Post Poseidon.permute m fp)
    (p18 : Rec18.Post Poseidon.permute m opened fp) :
    Verifier.dotProduct (efs m (cell m (fp + 4851)) 254)
        (fixedValues m fp ++ registerValues m fp) = fieldAt m fp 7653 := by
  have tail := register_sum p18
  obtain ⟨dst, inA, inB, inC, len, spec, stride, move, m1, a1, n2, m2, a2, n3, m3, a3,
    n4, m4, a4, n5, v, b, z1, z2, z3, z4, m5, a5, n6, w, d, y1, y2, y3, y4, m6, a6, _⟩ := p18
  rw [ood_count p1] at len stride
  rw [stride, mul_one] at move
  have seed := ClaimReduction.dot m (k := 1) (by decide) len spec
  rw [inA, inB, inC, dst] at seed
  simp only [dotSum, List.range_one, List.map_cons, List.map_nil, List.sum_singleton,
    extA, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, natToF_zero, add_zero,
    ExtensionOp.term] at seed
  rw [constant_field v b z1 z2 z3 z4] at m5
  rw [constant_field w d y1 y2 y3 y4] at m6
  have all := Remaining.step move m1 a1 (Remaining.step n2 m2 a2 (Remaining.step n3 m3 a3
    (Remaining.step n4 m4 a4 (Remaining.step n5 m5 a5 (Remaining.step n6 m6 a6 tail)))))
  rw [first_ef _ _ 253]
  change Verifier.dotProduct (_ :: _) (ef m (cell m (fp + 44)) :: _) = _
  rw [Air.dotProduct_cons, mul_comm, ← seed]
  unfold Remaining at all
  exact all.symm

theorem first_batch (post : Rec.Spec Poseidon.permute m opened fp)
    (input : cells m (cell m (fp + 2)) 8 = x) :
    combineWhirConstraints 0 (initialBatch m fp x) (whirGamma m fp) false =
      (fieldAt m fp 7653, efs m (cell m (fp + 4851)) 254) := by
  have vals := batch_values post input
  obtain ⟨p1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p17, p18, _⟩ := post
  have len : (fixedValues m fp ++ registerValues m fp).length = 254 := by
    simp only [fixedValues, counters, registerValues, slots, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_range']
  unfold combineWhirConstraints
  unfold flatten values at vals
  simp only [vals, len, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.drop_zero, zero_add,
    ← whir_powers p1 p17, initial_sum p1 p18]

end ZkGuest.Reader
