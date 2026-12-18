module

public import ZkLeanVM.Chain.Binding
public import ZkLeanVM.Chain.Log
public import ZkLeanVM.Fs.Verify

@[expose] public section

/-!
# A fixed record hash cannot stand in for an independent permutation

Even an adaptively chosen record is unlikely to have the same digest
under a fixed function and the game's permutation. Treat each record
as a session that checks the last rate against that function. This
also covers inverse queries and does not assume the record is fixed.
-/

namespace ZkLeanVM.Chain.InfoHash

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier ZkLeanVM.Fs

noncomputable def matchError : ℚ := 1 / (Fintype.card Rate : ℚ)

private structure Record where
  tag : List F
  info : StepInfo BClaim
  width : info.claim.1.length = 21
  cap : info.cap.length = 8
  statement : info.statement.length = 8

private def Record.body (s : Record) :=
  flatClaim s.info.claim ++ s.info.cap ++ s.info.statement

private theorem Record.size (s : Record) : s.body.length = 128 := by
  rw [body, List.length_append, List.length_append, flatClaim_length s.width, s.cap, s.statement]

private def test (d : List F) : VP Bool := .sample fun r => .ret (r == d)

private theorem fixed_root (d : List F) : Doomed matchError (fun _ => True) [] (test d) := by
  rw [doomed_iff, Eavg, avg, matchError]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (Finset.sum_le_sum ?_)
    (sum_ind_le_one (fun r : Rate => List.ofFn r) List.ofFn_injective d)
  intro r _
  simp only [test, E, View.permuted, endK, ↓reduceIte, beq_iff_eq]
  split_ifs <;> exact le_rfl

variable (H : StepInfo BClaim → List F)

private noncomputable def fixedFamily : Family Record where
  prog s := test (H s.info)
  ε := matchError
  ε_nonneg := by unfold matchError; positivity
  B _ _ := True
  root _ := fixed_root _
  opens _ := opens_of_wp (p := test _) (by intro; trivial)
  iv _ := [136, 0, 0, 0, 0, 0, 0, 0]
  c₀ := Record.tag
  steps s := (chunks8 s.body).reverse.map absStep
  iv_form _ := ⟨136, rfl⟩
  iv_ne _ := by decide
  left _ _ h := by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
  sep s t _ _ _ hc h := by
    have he := info_encoded_inj s.width t.width (s.cap.trans t.cap.symm)
      (encoded_inj (s.size.trans t.size.symm) h)
    cases s; cases t; congr

/-- The digest function is chosen before the game. The record and its
header may be chosen after all calls have been answered. -/
theorem pr_match {α : Type} (game : Comp α) {N : ℕ}
    (hN : N < stateCount) (hc : game.QueryCostAtMost permutationCallCost N) :
    Pr ((game.interp lazyPermutation).run [])
      (fun a => ∃ tag s, InfoHash a.2 tag s (H s)) ≤ N * fsDelta matchError N := by
  have h := pr_not_reliable (fixedFamily H) (Equiv.refl _) game hN hc
  simp only [relabel_refl] at h
  refine le_trans (Terminal.pr_mono _ ?_) h
  rintro a ⟨tag, info, hw, hc, hs, e, hseed, hd⟩ hg
  let s : Record := ⟨tag, info, hw, hc, hs⟩
  refine hg.2 ⟨s, e, _, .seed hseed, ?_, trivial⟩
  change VP.ret (rateY e == H info) = VP.ret true
  rw [beq_iff_eq.mpr hd]

end ZkLeanVM.Chain.InfoHash
