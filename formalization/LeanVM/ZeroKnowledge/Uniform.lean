module

public import LeanVM.Fs.Uniform
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Finite experiments for zero knowledge

Use the same rational expectations as the interactive verifier. Testing against every
rational-valued function includes every event, and lets the test run the rest of a protocol.
-/

namespace LeanVM.ZeroKnowledge

open LeanVM.Fs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem avg_sub (f g : A → ℚ) : avg f - avg g = avg (fun a => f a - g a) := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div]

theorem avg_unit [Nonempty A] {f : A → ℚ} (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ avg f ∧ avg f ≤ 1 :=
  ⟨avg_nonneg fun a => (h a).1, avg_le fun a => (h a).2⟩

/-- The image of uniform coins has exactly the uniform law. -/
def Uniform (f : A → B) : Prop := ∀ test : B → ℚ, avg (fun a => test (f a)) = avg test

theorem Uniform.comp {f : A → B} {g : B → C} (hg : Uniform g) (hf : Uniform f) :
    Uniform (g ∘ f) :=
  fun test => (hf (test ∘ g)).trans (hg test)

/-- The second block may depend on the actual coins of the first. -/
theorem Uniform.pair {f : A → B} {g : A → C → D} (hf : Uniform f) (hg : ∀ a, Uniform (g a)) :
    Uniform (fun p : A × C => (f p.1, g p.1 p.2)) := by
  intro test
  rw [avg_prod, avg_prod test]
  refine Eq.trans ?_ (hf fun b => avg fun d => test (b, d))
  exact congrArg avg (funext fun a => hg a fun d => test (f a, d))

theorem Uniform.prod {f : A → B} {g : C → D} (hf : Uniform f) (hg : Uniform g) :
    Uniform (Prod.map f g) := hf.pair (g := fun _ => g) fun _ => hg

theorem uniform_equiv (e : A ≃ B) : Uniform e := avg_equiv e

/-- A surjective additive map takes uniform inputs to uniform outputs. Average an arbitrary
translation first over the input, then over the output. -/
theorem uniform_of_surjective [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (add : ∀ a b, f (a + b) = f a + f b) (onto : Function.Surjective f) : Uniform f := by
  intro test
  have shift (b : B) : avg (fun a => test (f a + b)) = avg (fun a => test (f a)) := by
    obtain ⟨c, rfl⟩ := onto b
    simp only [← add]
    exact avg_equiv (Equiv.addRight c) (test ∘ f)
  let g := fun p : A × B => test (f p.1 + p.2)
  calc
    _ = avg (fun p : B × A => g p.swap) := by rw [avg_prod]; simp only [g, Prod.swap_prod_mk, shift, avg_const]
    _ = avg g := avg_equiv (Equiv.prodComm B A) g
    _ = _ := by
      rw [avg_prod]
      exact (congrArg avg (funext fun a => avg_equiv (Equiv.addLeft (f a)) test)).trans
        (avg_const _)

section
variable {I : Type} [DecidableEq I] [Fintype I] {X Y : I → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

private theorem avg_product (g : ∀ i, X i → ℚ) :
    avg (fun x : ∀ i, X i => ∏ i, g i (x i)) = ∏ i, avg (g i) := by
  unfold avg
  rw [Fintype.card_pi, Nat.cast_prod, ← Fintype.prod_sum, Finset.prod_div_distrib]

/-- All blocks jointly, including blocks of different sizes. -/
theorem Uniform.pi {f : ∀ i, X i → Y i} (h : ∀ i, Uniform (f i)) :
    Uniform (Pi.map f) := by
  classical
  have indicators (y : ∀ i, Y i) :
      avg (fun x => if Pi.map f x = y then (1 : ℚ) else 0) =
      avg (fun z => if z = y then (1 : ℚ) else 0) := by
    let hit := fun i (b : Y i) => if b = y i then (1 : ℚ) else 0
    have eq := (avg_product (fun i a => hit i (f i a))).trans
      ((Finset.prod_congr rfl (fun i _ => h i (hit i))).trans (avg_product hit).symm)
    simpa only [hit, Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff,
      Pi.map_apply] using eq
  intro test
  have expand {T : Type} [Fintype T] (g : T → (∀ i, Y i)) :
      avg (fun t => test (g t)) =
        ∑ y, avg (fun t => if g t = y then (1 : ℚ) else 0) * test y := by
    unfold avg
    simp only [div_eq_mul_inv, mul_right_comm _ (_ : ℚ)⁻¹, ← Finset.sum_mul]
    congr 1
    conv_rhs => enter [2, i]; rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  rw [expand (Pi.map f), show avg test = _ from expand id]
  simp only [indicators, id]

end

end LeanVM.ZeroKnowledge
