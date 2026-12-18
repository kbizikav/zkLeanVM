module

public import ZkLeanVM.Chain.Binding
public import ZkLeanVM.Chain.Claims
public import ZkLeanVM.Chain.Log
public import ZkLeanVM.Fs.Kept
public import ZkLeanVM.Fs.Verify

@[expose] public section

/-!
# Fiat–Shamir for the reduction of bytecode claims

For each fixed table the sessions are the *input* claims. The output
is not chosen in advance. An acceptance in the session means that the
last sumcheck value equals the product of the true table value and the
batching weight, both evaluated at the challenges in draw order.
-/

namespace ZkLeanVM.Chain.Reduction

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM.Fs

/-- A node or lift reduces two claims. A step with two children reduces four. -/
structure Batch (n : ℕ) where
  claims : List BClaim
  nonce : Fin 7 → F
  count : claims.length ≤ 4
  width : ∀ c ∈ claims, c.1.length = n

variable {n : ℕ}

def Batch.points (s : Batch n) := s.claims.map Prod.fst
def Batch.values (s : Batch n) := s.claims.map Prod.snd

theorem Batch.points_length (s : Batch n) : ∀ p ∈ s.points, p.length = n := by
  intro p hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  exact s.width c hc

def Wrong (B : List EF) (s : Batch n) : Prop :=
  s.values ≠ s.points.map (evalMultilinearByEvals B)

/-- Each challenge can hide at most three roots for the batch, or two
for a quadratic sumcheck round. The permutation bound charges per query. -/
noncomputable def error : ℚ := 3 / (Fintype.card EF : ℚ)

def program (B : List EF) (s : Batch n) : VP Bool :=
  sampleEFP.bind fun a =>
    (verifySumcheckP (evalUnivariate s.values a) n 2 0).bind fun result =>
      .ret (result.2 == claimsSummand a s.points B result.1)

private theorem batch_bad (B : List EF) (s : Batch n) :
    (coeffsBad s.values (s.points.map (evalMultilinearByEvals B))).card ≤ 3 :=
  card_coeffsBad_le (by simpa [Batch.values] using s.count)
    (by simpa [Batch.points] using s.count)

/-- The guest writes the point in draw order. The generic sumcheck lemma
binds the last coordinate first, so its summand uses reversed coordinates. -/
theorem final_ne (B : List EF) (s : Batch n) (hw : Wrong B s)
    {a : EF} (ha : a ∉ coeffsBad s.values (s.points.map (evalMultilinearByEvals B)))
    {rs : List (List EF × EF)} {v : EF} (hr : rs.length = n)
    (hclaim : sumcheckClaim (evalUnivariate s.values a) rs = some v)
    (hgood : SumcheckAvoids 2 (fun y => claimsSummand a s.points B y.reverse) [] rs) :
    v ≠ claimsSummand a s.points B (rs.map Prod.snd) := by
  have h := sumcheck_sound (degLE_claimsSummand a s.points B).reverse rs [] _ _
    (by
      simp only [List.append_nil]
      rw [cubeSum_reverse, hr, cubeSum_claimsSummand a B _ s.points_length]
      exact evalUnivariate_ne (by simp [Batch.values, Batch.points]) hw ha)
    hclaim hgood
  simpa only [List.append_nil, sumcheckPoint, List.reverse_reverse] using h

theorem root (B : List EF) (s : Batch n) :
    Doomed error (fun _ => Wrong B s) [] (program B s) := by
  classical
  rw [doomed_iff, Eavg]
  have end_le : ∀ b h v, endK (fun _ => Wrong B s) b h v ≤ 1 := by
    intros; unfold endK; split_ifs <;> norm_num
  refine le_trans (avg_le_of_efOf (coeffsBad s.values (s.points.map (evalMultilinearByEvals B)))
    (κ := 0) le_rfl (fun _ => E_le_one _ end_le _ _) fun r hr => ?_) ?_
  · rw [program, E_bind, show View.permuted (List.ofFn r) = ⟨List.ofFn r, false, true⟩ from rfl,
      E_sampleEFP, E_bind]
    let g := fun y : List EF => claimsSummand (efOf r) s.points B y.reverse
    refine E_verifySumcheckP (SumcheckKept 2 g n) 2 _ le_rfl ?_ ?_
      (fun _ _ _ => E_le_one _ end_le _ _) n _ _ (sumcheckKept_nil _ _ _) ?_
    · rw [zero_add]
      exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    · intro pre coeffs hp hc
      exact ⟨_, card_sumcheckBad_le g (n - pre.length - 1) (sumcheckPoint pre) hc.le,
        fun _ h => sumcheckKept_snoc hp h⟩
    · intro rs v h v' _ hk hc hl _
      simp only [E, endK]
      split
      · next he =>
        rw [ite_eq_right (fun hw =>
          final_ne B s hw hr hl hc (sumcheckKept_done hk hl) (beq_iff_eq.mp he))]
      · exact le_rfl
  · rw [zero_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast batch_bad B s) (Nat.cast_nonneg _)

private theorem flat_claims {xs ys : List BClaim} (hl : xs.length = ys.length)
    (hx : ∀ c ∈ xs, c.1.length = n) (hy : ∀ c ∈ ys, c.1.length = n) :
    (xs.flatMap flatClaim).length = (ys.flatMap flatClaim).length ∧
      (xs.flatMap flatClaim = ys.flatMap flatClaim → xs = ys) := by
  induction xs generalizing ys with
  | nil => rw [List.length_eq_zero_iff.mp hl.symm]; simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.forall_mem_cons] at hx hy
      obtain ⟨ht, he⟩ := ih (by simpa using hl) hx.2 hy.2
      have hf : (flatClaim x).length = (flatClaim y).length := by
        rw [flatClaim_length hx.1, flatClaim_length hy.1]
      rw [List.flatMap_cons, List.flatMap_cons]
      refine ⟨by rw [List.length_append, List.length_append, hf, ht], fun h => ?_⟩
      obtain ⟨hc, ht'⟩ := List.append_inj h hf
      rw [flatClaim_inj (hx.1.trans hy.1.symm) hc, he ht']

/-- The seven cells are chosen before the batching challenge. Soundness
does not require the prover to draw them uniformly or to keep them secret. -/
def Batch.countBlock (s : Batch n) := natToF s.claims.length :: List.ofFn s.nonce

def Batch.chunks (s : Batch n) := chunks8 (s.claims.flatMap flatClaim)

private theorem seed_inj (s t : Batch n) (l l' : List (List F)) (hc : s.countBlock = t.countBlock)
    (hs : l.map absStep ++ s.chunks.reverse.map absStep =
      l'.map absStep ++ t.chunks.reverse.map absStep) : s = t := by
  have hl := Terminal.natToF_inj_lt (lt_of_le_of_lt s.count (by decide))
    (lt_of_le_of_lt t.count (by decide)) (List.cons.inj hc).1
  obtain ⟨hf, he⟩ := flat_claims hl s.width t.width
  have hclaims := he (encoded_inj hf hs)
  have hnonce : s.nonce = t.nonce := List.ofFn_injective (List.cons.inj hc).2
  cases s; cases t; congr

noncomputable def family (B : List EF) (n : ℕ) : Family (Batch n) where
  prog := program B
  ε := error
  ε_nonneg := by unfold error; positivity
  B s _ := Wrong B s
  root := root B
  opens s := by
    intro h r lh i pre k v hs
    refine opens_of_wp ?_ hs
    rw [program, VP.wp_bind]
    refine VP.wp_mono (fun a R _ => ?_) _ _
      ((Reified.sampleEF (N := [])).safe _ (by simp))
    rw [VP.wp_bind]
    exact VP.wp_mono (fun _ _ _ => trivial) _ _
      ((Reified.verifySumcheck (N := []) _ _ _ _).safe R (by simp))
  iv _ := 1 :: List.replicate 7 0
  c₀ := Batch.countBlock
  steps s := s.chunks.reverse.map absStep
  iv_form _ := ⟨1, rfl⟩
  iv_ne _ := by decide
  left _ _ h := by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
  sep s t l l' _ := by exact seed_inj s t l l'

end ZkLeanVM.Chain.Reduction
