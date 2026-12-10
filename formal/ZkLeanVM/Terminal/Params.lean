module

public import ZkLeanVM.Terminal.Opening
public import ZkLeanVM.Whir.Base

@[expose] public section

/-!
# The terminal opening's parameters, from the codes' theorems

What `MParams` asks of the first round's trees combined (`MParams.batch`), at a tree's points
up to the Johnson radius (`batch_domPt`, from `batch_johnson`). A round's code is
`Whir.roundCode_domPt`.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Whir

open ReedSolomon.HiddenDerivative in
/-- **The combination of `n` trees, at a tree's points, up to the Johnson radius**: outside
`2 (n - 1)` times the Johnson count of values of `λ`, every polynomial close to the trees'
combined leaves is the combination of polynomials each close to its tree. -/
theorem batch_domPt {lh m a e n : ℕ} {η : ℝ} (hlh : lh ≤ 24) (hn : 0 < n) (hm : 1 ≤ m)
    (hN : 2 ^ m + 1 ≤ 2 ^ lh) (hη : 0 < η)
    (ha : johnsonAgreement (2 ^ lh) (2 ^ m - 1) η * (2 ^ lh : ℕ) ≤ a) (ha' : 2 ^ m ≤ a)
    (he : 2 * (n - 1) * johnsonExceptionCount (2 ^ lh) (2 ^ m - 1) a η ≤ e) (s : ℕ)
    (us : List (ℕ → List EF)) (hl : us.length = n)
    (hu : ∀ u ∈ us, ∀ j, (u j).length = 2 ^ s) :
    ∃ bad : Finset EF, bad.card ≤ e ∧ ∀ lam ∉ bad, ∀ Q,
      Close (2 ^ lh) m s (domPt lh) a (fun j => comb lam (us.map (· j))) Q →
      ∃ Ps : List (List EF), List.Forall₂ (fun u P =>
        Close (2 ^ lh) m s (domPt lh) a u P) us Ps ∧ comb lam Ps = Q := by
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨bad, hb, h⟩ := batch_johnson (ℓ := ℓ) (domPt_inj hlh) hm hN hη ha ha'
    (by simpa using he) s (fun t => us.get (t.cast hl.symm))
    (fun t j _ => hu _ (List.get_mem _ _) j)
  refine ⟨bad, hb, fun lam hlam Q hQ => ?_⟩
  have e1 : ∀ j, us.map (· j)
      = List.ofFn fun t : Fin (ℓ + 1) => us.get (t.cast hl.symm) j := fun j =>
    List.ext_getElem (by simp [hl]) fun i h1 h2 => by
      rw [List.getElem_map, List.getElem_ofFn]
      rfl
  obtain ⟨Ps, hPs, hc⟩ := h lam hlam Q (by simpa only [e1] using hQ)
  refine ⟨List.ofFn Ps, List.forall₂_iff_get.mpr ⟨by simp [hl], fun i h1 h2 => ?_⟩, hc⟩
  have := hPs ⟨i, by simpa using h2⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn]
  exact this

end ZkLeanVM.Terminal
