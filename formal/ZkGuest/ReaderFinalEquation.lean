module

public import ZkGuest.ReaderGlobalSum
public import ZkGuest.ReaderWeightOutput

@[expose] public section

/-! The caller checks the complete WHIR equation after accumulating the 253 statement weights. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {opened : F → Prop} {x : List F}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1400000 in
theorem caller_sum (post : Rec.Spec Poseidon.permute m opened fp)
    (zero : ef m 8 = 0) (x : List F) :
    ef m (fp + 8787) = stackWeight m fp x + fieldAt m fp 7660 := by
  have shape := stack_terms post (efs m (cell m (fp + 7659)) 24) x
  obtain ⟨p1, p2, p3, _, _, p6, _, _, _, _, _, _, _, _, _, _, _, p18, p19, p20, p21⟩ := post
  have parts := (((global_sum p1 p18 p19).append
    (execution_weights p1 p2 p18 p19 p20 zero)).append
      (extension_weights p1 p3 p19 p20 zero)).append (poseidon_weights p1 p6 p20 p21 zero)
  have point := p19.2.1
  rw [stackWeight, openingPoint, openingFrame, point, add_comm _ (fieldAt m fp 7660)]
  have size : (terms (efs m (cell m (fp + 7659)) 24) (stack m fp x)).length = 253 := by
    simp only [shape, globals, endpoints, tableWeights, weighted, prefixWeights, execIndices,
      extIndices, permIndices, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_range, List.length_range']
  have value := parts.2
  unfold rowWeights at value
  rw [← shape, size] at value
  exact value

theorem final_equation (post : Rec.Spec Poseidon.permute m opened fp)
    (zero : ef m 8 = 0) (one : ef m 32 = 1) (x : List F) : FinalEquation m fp x := by
  have total := caller_sum post zero x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p19, _, p21⟩ := post
  obtain ⟨_, _, init, val, target, _⟩ := p19
  obtain ⟨_, _, _, _, ptr, _, out, mul, last⟩ := p21
  rw [FinalEquation, openingFrame, target, last, one, mul_one, out, mul, ptr, total, init, val]
  rfl

end ZkGuest.Reader
