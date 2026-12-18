module

public import ZkGuest.ReaderMaskedTableSums
public import ZkGuest.ReaderMaskedGlobalTerms

@[expose] public section

/-! The caller combines the original 253 terms and the pads with the contribution of later WHIR rounds. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir

variable {m : Memory} {fp : F} {l : Ledger}

def stackWeight (m : Memory) (fp : F) :=
  Verifier.dotProduct (terms (foldPoint m fp) (constants m fp)) (powers (openingAlpha m fp) 253)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1100000 in
theorem caller_sum (b : Blocks m fp) (dir : Directories m fp)
    (h : MaskedEnd.Checked Poseidon.permute m fp) :
    ef m (fp + 18949) = fieldAt m fp 17874 + fieldAt m fp 17867 + stackWeight m fp := by
  have start := global_sum b h
  change Subtotal m _ _ _ _ (globals (foldPoint m fp) _ _) at start
  have value := (((start.append (exec_weights b dir h)).append (ext_weights b dir h)).append
    (perm_weights b dir h)).2
  have size : (terms (foldPoint m fp) (constants m fp)).length = 253 := by
    simp only [stack_terms b, globals, endpoints, tableWeights, weighted, prefixWeights, execIndices,
      extIndices, permIndices, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_range, List.length_range']
  have pw : Powers m 253 (cell m (fp + 16050) + 8) (cell m (fp + 16071)) :=
    fun i hi => opening_powers h.inputs.start i (by omega)
  have call := h.call
  rw [← stack_terms b, size, powers_efs pw, afterFacts call 13] at value
  exact value

theorem statement_sum (b : Blocks m fp) :
    tW (List.zipWith stmtTerm (valuesOf (constants m fp)) (powers (openingAlpha m fp) 253))
      (foldPoint m fp) = stackWeight m fp := by
  obtain ⟨valid, _⟩ := checks b
  simp only [validInitialStatement, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at valid
  rw [tW_stmt _ _ _ fun x hx => by
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    rw [foldPoint, length_efs]
    exact (valid.2 s hs).1.1.1]
  simp [stackWeight, terms, valuesOf, List.map_flatMap, Function.comp_def]

theorem caller_equation (b : Blocks m fp) (dir : Directories m fp)
    (h : MaskedEnd.Checked Poseidon.permute m fp) (one : ef m 32 = 1) :
    fieldAt m fp 17876 = fieldAt m fp 17875 *
      (fieldAt m fp 17874 + (stackWeight m fp + fieldAt m fp 17867)) := by
  have perm := h.perm
  obtain ⟨ptr, _, out, mul, last⟩ := afterFacts perm 23
  change ef m (cell m (fp + 17876)) = _
  rw [last, one, mul_one, out, mul, ptr, caller_sum b dir h, add_assoc, mul_comm,
    add_comm (fieldAt m fp 17867)]
  rfl

end ZkGuest.Reader.Masked
