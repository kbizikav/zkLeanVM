module

public import ZkGuest.ReaderMaskedCorrections

@[expose] public section

/-! Subtracting the batched pad contribution from the target recovers the original evaluations with their masks removed. This fixes the sign at both caller outputs. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir

variable {m : Memory} {fp : F} {l : Ledger}

def startRelation (m : Memory) (fp : F) (l : Ledger) (a : EF) :=
  startRel (constants m fp) (some (padClaim m fp l)) 25 a

theorem statement_eval {ss : List (Statement Affine)} (p : ℕ → EF)
    (single : ∀ st ∈ ss, ∀ v ∈ st.values, Single 1768 v.2) :
    List.zipWith (· + ·) (flatten (ss.map (stmtSem (LinearSem.pads p))))
      ((statementCorrections ss).map (corrVal p)) = flatten (ss.map Statement.constants) := by
  let vs := ss.flatMap fun st => st.values.map Prod.snd
  have left : flatten (ss.map (stmtSem (LinearSem.pads p))) = vs.map (padEval p) := by
    simp [flatten, Reader.values, vs, List.flatMap_map, stmtSem, LinearSem.pads, List.map_flatMap, Function.comp_def]
  have right : flatten (ss.map Statement.constants) = vs.map Affine.constant := by
    simp [flatten, Reader.values, vs, List.flatMap_map, Statement.constants, List.map_flatMap, Function.comp_def]
  have corr : statementCorrections ss = vs.map Fs.correctionOf := by
    simp only [vs, statementCorrections, List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  rw [left, right, corr, List.map_map, List.zipWith_map, List.zipWith_self]
  apply List.map_congr_left
  intro v hv
  obtain ⟨st, hs, e⟩ := List.mem_flatMap.mp hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp e
  have len := (single st hs q hq).1
  simp only [Function.comp_def, padEval, Fs.correctionOf]
  match h : q.2.pads with
  | [] => simp [corrVal]
  | [(i, w)] => simp [corrVal]
  | _ :: _ :: _ => rw [h] at len; simp at len

theorem correction_eval (a t : EF) :
    evalUnivariate (flatten (sparse m fp t)) a +
      evalUnivariate ((statementCorrections (statements m fp)).map (corrVal (scale m fp t))) a =
      evalUnivariate (flatten (constants m fp)) a := by
  have eq := statement_eval (scale m fp t) (form_bounds (m := m) (fp := fp))
  rw [← evalUnivariate_zipWith_add]
  · exact congrArg (fun xs => evalUnivariate xs a) eq
  · simp [sparse, statementCorrections, flatten, Reader.values, stmtSem,
      List.length_flatMap, Function.comp_def]

theorem batch_values (pc : PadClaim) (p : ℕ → EF) (a : EF)
    (bounds : ∀ i s, some (i, s) ∈ pc.corrections → i < pc.covector.length) :
    (pc.batched a).2 = a ^ pc.corrections.length * pc.target ∧
    ldot p 0 (pc.batched a).1 =
      evalUnivariate (pc.corrections.map (corrVal p)) a +
      a ^ pc.corrections.length * ldot p 0 pc.covector := by
  obtain ⟨size, coef, eval⟩ := bfold p a pc.corrections (Array.replicate pc.covector.length 0, 1)
    fun i s hi => by simpa using bounds i s hi
  have zero : padDot p (Array.replicate pc.covector.length 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Array.getElem?_replicate]
    split <;> simp
  simp only [zero, zero_add, one_mul, Array.size_replicate] at eval coef size
  simp only [batched_eq, coef, true_and]
  rw [ldot_zipWith, ldot_toArray, Array.toArray_toList, eval]
  rw [Array.length_toList, size]

theorem scaled_dot (t : EF) (v : Array EF) :
    padDot (scale m fp t) v = t * padDot (pad m (cell m (fp + 123))) v := by
  simp only [padDot, scale, mul_assoc, Finset.mul_sum]

theorem start_target (ss : List SparseStatement) (pc : PadClaim) (a : EF) :
    (startRel ss (some pc) 25 a).target =
      evalUnivariate (flatten ss) a + (pc.batched a).2 := by
  simp only [startRel]
  rw [dotProduct_powers _ _ _ (by rw [List.length_map]), values_rhs]
  rfl

theorem correction_count (b : Blocks m fp) (l : Ledger) :
    (padClaim m fp l).corrections.length = 253 := by
  simp only [padClaim, correction_lengths, ← show constants m fp = (statements m fp).map Statement.constants from rfl]
  exact (checks b).2

theorem start_balance (ss corr cs x y a w : EF) (h : ss + corr = cs) :
    cs + a * x - (corr + a * (w * y)) = ss + a * (x - w * y) := by rw [← h]; ring

theorem start_eval (b : Blocks m fp) (h : MaskedAir.Batch.Post Poseidon.permute m fp)
    (state : LedgerAt m fp 43 1768 l) (a t : EF) :
    (startRelation m fp l a).target -
        ldot (scale m fp t) 0 ((padClaim m fp l).batched a).1 =
      evalUnivariate (flatten (sparse m fp t)) a + a ^ 253 *
        ((0 - fieldAt m fp 16038) - t * (0 - fieldAt m fp 16044)) := by
  obtain ⟨len, _, dot⟩ := finish_values h state
  have count := correction_count b l
  have ok : ∀ i s, some (i, s) ∈ (padClaim m fp l).corrections →
      i < (padClaim m fp l).covector.length := by
    intro i s hi
    change i < (finishOut l (eta m fp)).1.toList.length
    rw [Array.length_toList, len]
    simp only [padClaim] at hi
    exact correction_limit (m := m) (fp := fp) hi
  obtain ⟨target, cov⟩ := batch_values (padClaim m fp l) (scale m fp t) a ok
  have total : ldot (scale m fp t) 0 (padClaim m fp l).covector = t * (0 - fieldAt m fp 16044) := by
    rw [ldot_toArray, padClaim, Array.toArray_toList, scaled_dot, dot]
  rw [startRelation, start_target, target, cov, count, total]
  simp only [padClaim]
  exact start_balance _ _ _ _ _ _ _ (correction_eval a t)

end ZkGuest.Reader.Masked
