module

public import LeanVM.Run
public import LeanVM.Terminal.Whir

@[expose] public section

/-!
# The terminal verifier's code makes the checks

What a run of the transcript's primitives that returns has read and drawn (`Ret`, `Run.lean`):
as many elements as asked, and for the sumcheck the rounds on which `sumcheckClaim` returns the
claim.
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Verifier

variable {m : Type → Type} [Monad m] [MonadSupport m] {α β : Type}

theorem ret_need (c : Bool) (s : KState) (u : Unit) (s' : KState) :
    Ret (need c : KM m Unit) s u s' ↔ c = true ∧ s' = s := by
  unfold need
  split
  · next h => simp [ret_pure, h]
  · next h => simp [not_ret_failure, h]

/-- `mapM` returns one value for each element, each returned by the computation on it. -/
theorem ret_mapM {σ γ : Type} (f : γ → StateT σ (OptionT m) β) (Q : γ → β → Prop)
    (hf : ∀ x s b s', Ret (f x) s b s' → Q x b) (l : List γ) {s : σ} {bs : List β} {s' : σ}
    (h : Ret (l.mapM f) s bs s') : List.Forall₂ Q l bs := by
  have loop : ∀ (l : List γ) (acc : List β) (s : σ) (bs : List β) (s' : σ),
      Ret (List.mapM.loop f l acc) s bs s' → ∃ tl, bs = acc.reverse ++ tl ∧ List.Forall₂ Q l tl := by
    intro l
    induction l with
    | nil =>
      intro acc s bs s' h
      obtain ⟨rfl, -⟩ := (ret_pure (m := m) acc.reverse bs s s').mp h
      exact ⟨[], by simp, .nil⟩
    | cons x l ih =>
      intro acc s bs s' h
      obtain ⟨b, s₁, hb, hrest⟩ := (ret_bind (f x) (fun b => List.mapM.loop f l (b :: acc))
        s bs s').mp h
      obtain ⟨tl, rfl, htl⟩ := ih (b :: acc) s₁ bs s' hrest
      exact ⟨b :: tl, by simp, .cons (hf x s b s₁ hb) htl⟩
  obtain ⟨tl, rfl, htl⟩ := loop l [] s bs s' h
  simpa using htl

variable (hash : List UInt8 → m (List UInt8))

theorem ret_readRaw {n : ℕ} {s s' : KState} {l : List F} (h : Ret (readRaw n : KM m _) s l s') :
    l.length = n := by
  unfold readRaw at h
  simp only [ret_bind, ret_get, ret_need, ret_set, ret_pure] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hle, rfl⟩, _, _, ⟨-, rfl⟩, _, _, -, rfl, -⟩ := h
  have hle' := of_decide_eq_true hle
  simp only [rate] at hle' ⊢
  rw [List.length_take, Array.length_toList, Array.size_extract]
  omega

theorem ret_readBase {n : ℕ} {s s' : KState} {l : List F} (h : Ret (readBase n : KM m _) s l s') :
    l.length = n := by
  unfold readBase at h
  simp only [ret_bind, ret_pure] at h
  obtain ⟨_, _, hraw, _, _, -, rfl, -⟩ := h
  exact ret_readRaw hraw

theorem ret_readEFs {n : ℕ} {s s' : KState} {l : List EF} (h : Ret (readEFs n : KM m _) s l s') :
    l.length = n := by
  unfold readEFs at h
  simp only [ret_bind, ret_pure] at h
  obtain ⟨_, _, hbase, rfl, -⟩ := h
  rw [length_embedEF, ret_readBase hbase]
  omega

theorem ret_drawEFs {n : ℕ} {s s' : KState} {l : List EF} (h : Ret (drawEFs hash n) s l s') :
    l.length = n := by
  unfold drawEFs at h
  simp only [ret_bind, ret_pure] at h
  obtain ⟨_, _, hbase, rfl, -⟩ := h
  have := (ret_mapM _ (fun _ _ => True) (fun _ _ _ _ _ => trivial) _ hbase).length_eq
  rw [length_embedEF, ← this, List.length_range]
  omega

/-- **The sumcheck's code makes the sumcheck checks**: if it returns a point and a claim, it read
`nRounds` polynomials and drew as many challenges, the point, on which `sumcheckClaim` returns
the claim. -/
theorem ret_sumcheck {target : EF} {nRounds degree powBits : ℕ} {s s' : KState}
    {point : List EF} {value : EF}
    (h : Ret (sumcheck hash target nRounds degree powBits) s (point, value) s') :
    ∃ rounds : List (List EF × EF), rounds.length = nRounds
      ∧ sumcheckClaim target rounds = some value ∧ point = rounds.map (·.2) := by
  let Step : ℕ → EF × List EF → EF × List EF → Prop := fun _ r r' =>
    ∃ (coeffs : List EF) (c : EF), coeffs.headD 0 + Verifier.sum coeffs = r.1
      ∧ r'.1 = evalUnivariate coeffs c ∧ r'.2 = r.2 ++ [c]
  have hsteps : ∀ (l : List ℕ) (r r' : EF × List EF), IterOn Step l r r' →
      ∃ rounds : List (List EF × EF), rounds.length = l.length
        ∧ sumcheckClaim r.1 rounds = some r'.1 ∧ r'.2 = r.2 ++ rounds.map (·.2) := by
    intro l r r' hiter
    induction hiter with
    | nil b => exact ⟨[], rfl, rfl, by simp⟩
    | cons hstep _ ih =>
      obtain ⟨coeffs, c, hcheck, hval, hpt⟩ := hstep
      obtain ⟨rounds, hn, hclaim, hpoint⟩ := ih
      refine ⟨(coeffs, c) :: rounds, by simp [hn], ?_, ?_⟩
      · simp only [sumcheckClaim, hcheck, ite_true]
        rw [← hval]
        exact hclaim
      · rw [hpoint, hpt]
        simp
  unfold sumcheck at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', ret_bind, ret_pure] at h
  obtain ⟨r, _, hloop, hret, rfl⟩ := h
  have hiter : IterOn Step (List.range' 0 [0:nRounds].size) (target, ([] : List EF)) r := by
    refine (ret_forIn_list _ (fun _ => True) Step ?_ _ _ _ _ _ trivial hloop).2
    intro x r t r' t' _ hbody
    simp only [ret_bind, ret_pure, ret_need] at hbody
    obtain ⟨coeffs, _, -, _, _, ⟨hcheck, rfl⟩, _, _, -, c, _, -, rfl, rfl⟩ := hbody
    exact ⟨trivial, _, rfl, coeffs, c, by simpa using hcheck, rfl, rfl⟩
  obtain ⟨rounds, hn, hclaim, hpoint⟩ := hsteps _ _ _ hiter
  simp only [Prod.mk.injEq] at hret
  obtain ⟨rfl, rfl⟩ := hret
  exact ⟨rounds, by simpa using hn, hclaim, by simpa using hpoint⟩

end LeanVM.Terminal
