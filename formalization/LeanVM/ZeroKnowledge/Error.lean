module

public import LeanVM.ZeroKnowledge.Opening
public import LeanVM.ZeroKnowledge.Piop

@[expose] public section

/-!
# Exceptional public coins

Only the common pad point, one challenge per line, and the OOD points enter this
statistical bound. Repeated positions, and repeated nonzero OOD points, cost nothing.
-/

namespace LeanVM.ZeroKnowledge

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs

section
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem marginal (i : I) (test : EF → ℚ) :
    avg (fun x : I → EF => test (x i)) = avg test := by
  let e := Equiv.piSplitAt i (fun _ => EF)
  refine (avg_equiv e (fun p => test p.1)).trans ?_
  rw [avg_prod]
  simp only [avg_const]

omit [DecidableEq I] in
private theorem avg_sum {A : Type} [Fintype A] (f : A → I → ℚ) :
    avg (fun a => ∑ i, f a i) = ∑ i, avg (fun a => f a i) := by
  unfold avg
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- A union bound over coordinates of the uniform verifier tape. -/
theorem zeros_le :
    avg (fun x : I → EF => if ∀ i, x i ≠ 0 then (0 : ℚ) else 1) ≤
      (Fintype.card I : ℚ) / Fintype.card EF := by
  let hit := fun a : EF => if a = 0 then (1 : ℚ) else 0
  have pos (a) : 0 ≤ hit a := by unfold hit; split <;> norm_num
  refine (avg_mono (g := fun x => ∑ i, hit (x i)) fun x => ?_).trans ?_
  · split
    · exact Finset.sum_nonneg fun i _ => pos _
    · next h =>
      push Not at h
      obtain ⟨i, hi⟩ := h
      simpa [hit, hi] using Finset.single_le_sum (f := fun j => hit (x j))
        (fun j _ => pos _) (Finset.mem_univ i)
  · rw [avg_sum]
    have hm : avg hit = 1 / Fintype.card EF := by simp [avg, hit]
    simp only [marginal _ hit, hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)

end

abbrev Index (s : Piop.Shape) (c : WhirConfig) :=
  Fin (s.layers + 2) ⊕ (Σ i : Opening.Switch c, Fin (Opening.oodCount c i))

abbrev Tape (s : Piop.Shape) (c : WhirConfig) := Pad.Point × (Index s c → EF)

variable {s : Piop.Shape} {c : WhirConfig}

def lines (a : Tape s c) : Piop.Challenges s := fun i => a.2 (.inl i)
def oodPoints (a : Tape s c) : Opening.OOD c := fun i j => a.2 (.inr ⟨i,j⟩)

def Good (a : Tape s c) : Prop := Pad.Good a.1 ∧ ∀ i, a.2 i ≠ 0

/-- One shared pad point, the line challenges and the OOD points of the code switches. -/
def error (s : Piop.Shape) (c : WhirConfig) : ℚ :=
  Pad.error + ((s.layers + 2 + ∑ i : Opening.Switch c, Opening.oodCount c i : ℕ) : ℚ) / P ^ 5

open Classical in
theorem bad_le (s : Piop.Shape) (c : WhirConfig) :
    avg (fun a : Tape s c => if Good a then (0 : ℚ) else 1) ≤ error s c := by
  rw [avg_prod]
  refine (avg_mono (g := fun q =>
      (if Pad.Good q then (0 : ℚ) else 1) + (Fintype.card (Index s c) : ℚ) / Fintype.card EF)
    fun q => ?_).trans ?_
  · by_cases h : Pad.Good q
    · simp only [Good, h, true_and, ↓reduceIte, zero_add]
      exact zeros_le
    · simp only [Good, h, false_and, ↓reduceIte, avg_const]
      exact le_add_of_nonneg_right (by positivity)
  · rw [Whir.avg_add, avg_const]
    refine add_le_add Pad.bad_le ?_
    simp only [Index, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, card_EF, Nat.cast_pow,
      le_refl]

/-- Any two experiments agreeing on good coins differ on a bounded test by at most
the fraction of exceptional coins. The observer can see the coins themselves. -/
theorem distance_le (real sim : Tape s c → ℚ) (hr : ∀ a, 0 ≤ real a ∧ real a ≤ 1)
    (hs : ∀ a, 0 ≤ sim a ∧ sim a ≤ 1) (h : ∀ a, Good a → real a = sim a) :
    |avg real - avg sim| ≤ error s c := by
  classical
  have one (f g : Tape s c → ℚ) (hf : ∀ a, f a ≤ 1) (hg : ∀ a, 0 ≤ g a)
      (he : ∀ a, Good a → f a = g a) : avg f - avg g ≤ error s c := by
    rw [show avg f - avg g = avg (fun a => f a - g a) by
      unfold avg; rw [Finset.sum_sub_distrib, sub_div]]
    refine le_trans (avg_mono fun a => ?_) (bad_le s c)
    split
    · next ha => rw [he _ ha, sub_self]
    · exact (sub_le_self _ (hg a)).trans (hf a)
  rw [abs_sub_le_iff]
  exact ⟨one real sim (fun a => (hr a).2) (fun a => (hs a).1) h,
    one sim real (fun a => (hs a).2) (fun a => (hr a).1) fun a ha => (h a ha).symm⟩

end LeanVM.ZeroKnowledge
