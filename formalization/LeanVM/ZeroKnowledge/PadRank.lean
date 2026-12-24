module

public import LeanVM.ZeroKnowledge.Uniform
public import LeanVMStatement.Verifier.Execution
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder

@[expose] public section

/-!
# Eight base cells per pad

For ζ = (x,y,z), the weights of the trilinear evaluation span the same space as
1, x, y, xy, z, xz, yz, xyz. If the first four are independent, multiplication by any
z outside the base field must enlarge their span: the extension has prime degree.
The two choices of which coordinate to put last will give a small exceptional set.
-/

namespace LeanVM.ZeroKnowledge

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs

namespace Pad

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The scalars preserving a subspace form a subalgebra. -/
private def stabilizer (U : Submodule K L) : Subalgebra K L where
  carrier := {z | ∀ x ∈ U, z * x ∈ U}
  algebraMap_mem' r x hx := by rw [← Algebra.smul_def]; exact U.smul_mem r hx
  add_mem' ha hb x hx := by rw [add_mul]; exact U.add_mem (ha x hx) (hb x hx)
  zero_mem' x _ := by rw [zero_mul]; exact U.zero_mem
  one_mem' x hx := by rwa [one_mul]
  mul_mem' ha hb x hx := by rw [mul_assoc]; exact ha _ (hb x hx)

/-- A hyperplane in a quintic extension and its multiple by a non-base element span the field. -/
private theorem expand [FiniteDimensional K L] (degree : Module.finrank K L = 5)
    (U : Submodule K L) (rank : Module.finrank K U = 4) (one : (1 : L) ∈ U)
    {z : L} (hz : z ∉ Set.range (algebraMap K L)) (v : L) :
    ∃ a ∈ U, ∃ b ∈ U, a + z * b = v := by
  let V := U ⊔ U.map (Algebra.lmul K L z)
  have lt : U < V := by
    refine lt_of_le_of_ne le_sup_left fun he => ?_
    have hz' : z ∈ stabilizer U := by
      intro x hx
      rw [he]
      exact (le_sup_right : U.map (Algebra.lmul K L z) ≤ V) ⟨x, hx, rfl⟩
    rcases (Subalgebra.isSimpleOrder_of_finrank_prime K L
      (by rw [degree]; decide)).eq_bot_or_eq_top (stabilizer U) with h | h
    · rw [h] at hz'
      exact hz (Algebra.mem_bot.mp hz')
    · have top : U = ⊤ := by
        refine top_unique fun a _ => ?_
        have ha : a ∈ stabilizer U := by rw [h]; trivial
        simpa only [mul_one] using ha 1 one
      rw [top, finrank_top, degree] at rank
      contradiction
  have top : V = ⊤ := by
    by_contra h
    have := Submodule.finrank_lt_finrank_of_lt lt
    have := Submodule.finrank_lt h
    omega
  obtain ⟨a, ha, c, hc, h⟩ := Submodule.mem_sup.mp (show v ∈ V by rw [top]; trivial)
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hc
  exact ⟨a, ha, b, hb, h⟩

/-- A projective denominator is either 1 or x + c. -/
def fraction (x : L) (p : K × K × Option K) : L :=
  let a := algebraMap K L p.1 + x * algebraMap K L p.2.1
  match p.2.2 with
  | none => a
  | some c => a / (algebraMap K L c + x)

private def pair (K : Type) [Field K] [Algebra K L] (x : L) : K × K →ₗ[K] L :=
  (Algebra.linearMap K L).coprod ((Algebra.lmul K L x).comp (Algebra.linearMap K L))

private def square (K : Type) [Field K] [Algebra K L] (x y : L) :
    (K × K) × (K × K) →ₗ[K] L :=
  (pair K x).coprod ((Algebra.lmul K L y).comp (pair K x))

private theorem square_apply (x y : L) (a b c d : K) :
    square K x y ((a,b),(c,d)) =
      algebraMap K L a + x * algebraMap K L b +
        y * (algebraMap K L c + x * algebraMap K L d) := rfl

private theorem square_injective {x y : L} (hx : x ∉ Set.range (algebraMap K L))
    (hy : y ∉ Set.range (fraction (K := K) x)) : Function.Injective (square K x y) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨⟨a, b⟩, c, d⟩ h
  rw [square_apply] at h
  have nz (u v : K) (hv : v ≠ 0) : algebraMap K L u + x * algebraMap K L v ≠ 0 := by
    intro e
    apply hx
    refine ⟨-u / v, ?_⟩
    rw [map_div₀, map_neg, div_eq_iff (show algebraMap K L v ≠ 0 by simpa)]
    linear_combination -e
  by_cases hd : d = 0
  · subst d
    simp only [map_zero, mul_zero, add_zero] at h
    by_cases hc : c = 0
    · subst c
      simp only [map_zero, mul_zero, add_zero] at h
      have hb : b = 0 := by_contra fun hb => nz a b hb h
      subst b
      simp only [map_zero, mul_zero, add_zero, map_eq_zero] at h
      subst a
      rfl
    · apply False.elim ∘ hy
      refine ⟨(-a / c, -b / c, none), ?_⟩
      simp only [fraction, map_div₀, map_neg, ← mul_div_assoc, ← add_div]
      rw [div_eq_iff (show algebraMap K L c ≠ 0 by simpa)]
      linear_combination -h
  · apply False.elim ∘ hy
    refine ⟨(-a / d, -b / d, some (c / d)), ?_⟩
    simp only [fraction, map_div₀, map_neg, ← mul_div_assoc, ← add_div]
    have hd' : algebraMap K L d ≠ 0 := by simpa
    have hden : algebraMap K L c / algebraMap K L d + x ≠ 0 := by
      rw [div_add' _ _ _ hd']
      exact div_ne_zero (nz c d hd) hd'
    rw [div_eq_iff hden]
    field_simp
    linear_combination -h

private theorem span [FiniteDimensional K L] (degree : Module.finrank K L = 5)
    {x y z : L} (hx : x ∉ Set.range (algebraMap K L)) (hy : y ∉ Set.range (fraction (K := K) x))
    (hz : z ∉ Set.range (algebraMap K L)) (v : L) :
    ∃ a b, square K x y a + z * square K x y b = v := by
  have hr : Module.finrank K (LinearMap.range (square K x y)) = 4 := by
    rw [LinearMap.finrank_range_of_inj (square_injective hx hy)]
    simp [Module.finrank_prod]
  have ho : (1 : L) ∈ LinearMap.range (square K x y) :=
    ⟨((1,0),(0,0)), by simp [square_apply]⟩
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩ := expand degree _ hr ho hz v
  exact ⟨a, b, h⟩

end

abbrev Point := EF × EF × EF
abbrev Cells := Fin (2 ^ zkPadVars) → F

/-- The actual verifier's multilinear evaluation, including the order of the three coordinates. -/
def eval (q : Point) (c : Cells) : EF :=
  evalMultilinearByEvals (List.ofFn fun i => EF.ofBase (c i)) [q.1, q.2.1, q.2.2]

local instance : Algebra F EF := ofBaseHom.toAlgebra

private theorem quintic : Module.finrank F EF = 5 := by
  apply Nat.pow_right_injective (a := P) (by decide)
  have h := Module.card_eq_pow_finrank (K := F) (V := EF)
  rw [card_EF, show Fintype.card F = P from Fintype.card_fin _] at h
  exact h.symm

private theorem eval_add (q : Point) (a b : Cells) : eval q (a + b) = eval q a + eval q b := by
  have step (i) : EF.ofBase ((a+b) i) = EF.ofBase (a i) + EF.ofBase (b i) :=
    map_add ofBaseHom (a i) (b i)
  simp only [eval, step]
  simp only [zkPadVars, show 2 ^ 3 = 8 from rfl, List.ofFn_succ, List.ofFn_zero,
    evalMultilinearByEvals, List.reverse_cons,
    List.reverse_nil, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
    foldPairs, List.headD_cons]
  ring

/-- Give the eight Boolean corner values of a polynomial with the prescribed coefficients. -/
private theorem covers (x y z : EF) (a b c d e f g h : F) :
    square F x y ((a,b),(c,d)) + z * square F x y ((e,f),(g,h)) ∈ Set.range (eval (x,y,z)) := by
  refine ⟨![a, a+e, a+c, a+c+e+g, a+b, a+b+e+f, a+b+c+d, a+b+c+d+e+f+g+h], ?_⟩
  change evalMultilinearByEvals ([
    algebraMap F EF a, algebraMap F EF (a+e), algebraMap F EF (a+c), algebraMap F EF (a+c+e+g),
    algebraMap F EF (a+b), algebraMap F EF (a+b+e+f), algebraMap F EF (a+b+c+d),
    algebraMap F EF (a+b+c+d+e+f+g+h)]) [x,y,z] = _
  simp only [square_apply, map_add, evalMultilinearByEvals, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, foldPairs, List.headD_cons]
  ring

/-- Sufficient conditions; the bound counts all other triples, even if some have full rank. -/
def Good (q : Point) : Prop :=
  q.1 ∉ Set.range ofBaseHom ∧ q.2.1 ∉ Set.range ofBaseHom ∧ q.2.2 ∉ Set.range ofBaseHom ∧
    (q.2.1 ∉ Set.range (fraction (K := F) q.1) ∨ q.2.2 ∉ Set.range (fraction (K := F) q.1))

theorem uniform {q : Point} (hq : Good q) : Uniform (eval q) := by
  have : FiniteDimensional F EF := Module.Finite.of_finite
  apply uniform_of_surjective _ (eval_add q)
  rintro v
  obtain ⟨x,y,z⟩ := q
  obtain ⟨hx, hy, hz, h | h⟩ := hq
  · obtain ⟨⟨⟨a,b⟩,c,d⟩, ⟨⟨e,f⟩,g,i⟩, rfl⟩ := span quintic hx h hz v
    exact covers x y z a b c d e f g i
  · obtain ⟨⟨⟨a,b⟩,c,d⟩, ⟨⟨e,f⟩,g,i⟩, rfl⟩ := span quintic hx h hy v
    obtain ⟨u, hu⟩ := covers x y z a b e f c d g i
    refine ⟨u, hu.trans ?_⟩
    simp only [square_apply]
    ring

private abbrev Parameters := F × F × Option F

/-- Three base-field exceptions, or both remaining coordinates are fractions in the first. -/
private def exceptions : (F × EF × EF) ⊕ (F × EF × EF) ⊕ (F × EF × EF) ⊕
    (EF × Parameters × Parameters) → Point
  | .inl (x,y,z) => (ofBaseHom x,y,z)
  | .inr (.inl (y,x,z)) => (x,ofBaseHom y,z)
  | .inr (.inr (.inl (z,x,y))) => (x,y,ofBaseHom z)
  | .inr (.inr (.inr (x,r,s))) => (x,fraction x r,fraction x s)

private theorem covered {q : Point} (h : ¬ Good q) : q ∈ Set.range exceptions := by
  obtain ⟨x,y,z⟩ := q
  by_cases hx : x ∈ Set.range ofBaseHom
  · obtain ⟨a,rfl⟩ := hx
    exact ⟨.inl (a,y,z), rfl⟩
  by_cases hy : y ∈ Set.range ofBaseHom
  · obtain ⟨a,rfl⟩ := hy
    exact ⟨.inr (.inl (a,x,z)), rfl⟩
  by_cases hz : z ∈ Set.range ofBaseHom
  · obtain ⟨a,rfl⟩ := hz
    exact ⟨.inr (.inr (.inl (a,x,y))), rfl⟩
  obtain ⟨r,rfl⟩ : y ∈ Set.range (fraction (K := F) x) :=
    by_contra fun e => h ⟨hx,hy,hz,.inl e⟩
  obtain ⟨s,rfl⟩ : z ∈ Set.range (fraction (K := F) x) :=
    by_contra fun e => h ⟨hx,hy,hz,.inr e⟩
  exact ⟨.inr (.inr (.inr (x,r,s))), rfl⟩

/-- One charge for the shared point, irrespective of the number of disjoint blocks of cells. -/
def error : ℚ :=
  (3 * P * (P ^ 5) ^ 2 + P ^ 5 * (P ^ 2 * (P + 1)) ^ 2 : ℚ) / (P ^ 5) ^ 3

theorem error_lt : error < 1 / 2 ^ 121 := by decide +kernel

private theorem range_bound {A B : Type} [Fintype A] [Fintype B] (f : A → B)
    (p : B → Prop) [DecidablePred p] (h : ∀ b, ¬ p b → b ∈ Set.range f) :
    avg (fun b => if p b then (0 : ℚ) else 1) ≤ (Fintype.card A : ℚ) / Fintype.card B := by
  classical
  have sub : (Finset.univ.filter fun b => ¬ p b) ⊆ Finset.univ.image f := by
    intro b hb
    obtain ⟨r, hr⟩ := h b (Finset.mem_filter.mp hb).2
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
  unfold avg
  simp only [← ite_not (p _) (1 : ℚ) 0, Finset.sum_boole]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr ((Finset.card_le_card sub).trans
    (Finset.card_image_le.trans_eq Finset.card_univ))

open Classical in
theorem bad_le : avg (fun q => if Good q then (0 : ℚ) else 1) ≤ error := by
  refine (range_bound exceptions Good fun _ => covered).trans ?_
  simp only [Point, Parameters, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    card_EF, show Fintype.card F = P from Fintype.card_fin _]
  decide +kernel

end Pad
end LeanVM.ZeroKnowledge
