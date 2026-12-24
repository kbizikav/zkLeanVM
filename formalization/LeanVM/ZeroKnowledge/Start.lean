module

public import LeanVM.ZeroKnowledge.Honest

@[expose] public section

/-!
# The initial relation of an honest opening

Use the statement's `ZkHoldsW`: each linear query is correct up to its pad
correction, and the pad ledger equation holds. The batched equality follows
for every batching challenge.
-/

namespace LeanVM.ZeroKnowledge.Opening

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs LeanVM.Whir

private theorem zip_values {A B : Type} (f g : A → EF) (u : B → EF) :
    ∀ (as : List A) (bs : List B), bs.length = as.length →
    (∀ p ∈ as.zip bs, f p.1 = g p.1 + u p.2) →
    as.map f = List.zipWith (· + ·) (as.map g) (bs.map u)
  | [], _, _, _ => by simp
  | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, h, hp => by
    rw [List.zip_cons_cons] at hp
    rw [List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons, hp _ List.mem_cons_self,
      zip_values f g u as bs (by simpa using h) (fun p h => hp p (List.mem_cons_of_mem _ h))]

/-- The completeness direction for the opening's batching step. -/
theorem start_valid {n : ℕ} {stm : List SparseStatement} {pc : PadClaim} {T : List EF}
    (hn : ∀ s ∈ stm, s.totalNumVariables = n) (hfit : pc.fits stm n = true)
    (h : ZkHoldsW T n stm pc) (α : EF) :
    RelAt n (startRel stm (some pc) n α) T [] := by
  let pad := padAt pc.firstCell pc.zeta n T
  have hlen := length_lhsVals n T stm
  have hN := length_valuesOf stm
  simp only [PadClaim.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hfit
  obtain ⟨⟨⟨hcl, _⟩, _⟩, hall⟩ := hfit
  have hcl' : pc.corrections.length = (valuesOf stm).length := by
    rw [hcl, foldl_add_eq_sum, Nat.zero_add, valuesOf, List.length_flatMap]
    simp
  have hvals : rhsVals stm =
      List.zipWith (· + ·) (lhsVals n T stm) (pc.corrections.map (corrVal pad)) := by
    have hl : lhsVals n T stm = (valuesOf stm).map fun x =>
        cubeSum n fun y => weightAt x.1 x.2.1 y * evalMultilinearByEvals T y := by
      simp [lhsVals, weightFns, valuesOf, List.map_flatMap, Function.comp_def]
    rw [← values_rhs, hl]
    apply zip_values _ _ _ _ _ hcl'
    intro p hp
    have hs : p.1.1 ∈ stm := by
      obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp (List.of_mem_zip hp).1
      obtain ⟨_, _, hv⟩ := List.mem_map.mp hx
      rw [← hv]
      exact hs
    have he := h.1 p hp
    rw [hn _ hs] at he
    exact he
  obtain ⟨h1, h2, h3⟩ := bfold pad α pc.corrections (Array.replicate pc.covector.length 0, 1)
    fun p s hm => by simpa using hall _ hm
  have hz : padDot pad (Array.replicate pc.covector.length (0 : EF)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j < pc.covector.length := by simpa using hj
    simp [hj']
  have hp : padDot pad pc.covector.toArray = pc.target := h.2
  unfold RelAt startRel
  simp only [List.nil_append, mdot_nil_right, add_zero, tW_append, add_mul, cubeSum_add]
  rw [cubeSum_stmt hn, cubeSum_padTerms, batched_eq,
    ldot_zipWith _ _ _ _ _ (by rw [Array.length_toList, h1]; simp),
    ldot_toArray, ldot_toArray, Array.toArray_toList, h3, h2, hz, hp, values_rhs,
    dotProduct_powers _ _ _ (by rw [hlen, hN]), dotProduct_powers _ _ _ hN.ge,
    hvals, evalUnivariate_zipWith_add _ _ _ (by rw [List.length_map, hlen, hcl', hN])]
  ring

theorem honest_of_holds {c : WhirConfig} {stm : List SparseStatement} {pc : PadClaim}
    {t : List F} (d : Draws c) (rho : OOD c) (α : EF) (hc : Fits c)
    (ht : t.length = 2 ^ c.numVariables)
    (hn : ∀ s ∈ stm, s.totalNumVariables = c.numVariables) (hfit : pc.fits stm c.numVariables = true)
    (h : ZkHoldsW (t.map EF.ofBase) c.numVariables stm pc) :
    let start := startRel stm (some pc) c.numVariables α
    Correct d rho start (honest d rho start t) :=
  honest_correct d rho hc ht rfl (aff_startRel hn (some pc) α) (start_valid hn hfit h α)

end LeanVM.ZeroKnowledge.Opening
