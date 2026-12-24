module

public import LeanVM.ZeroKnowledge.Piop
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Reading independent field elements from a flat random tape

A block provides a concrete indexing scheme. Its equivalence proves that it
uses each field element exactly once, even for variable-width rounds.
-/

namespace LeanVM.ZeroKnowledge

open LeanVMStatement LeanVM.Fs

structure Block (A : Type) where
  width : ℕ
  read : Vec width F ≃ A

namespace Block

variable {A B : Type}

def map (b : Block A) (e : A ≃ B) : Block B := ⟨b.width, b.read.trans e⟩

def prod (a : Block A) (b : Block B) : Block (A × B) :=
  ⟨a.width + b.width, (finSumFinEquiv.symm.arrowCongr (Equiv.refl F)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (a.read.prodCongr b.read))⟩

/-- The tag keeps each entry's round-dependent type available after tabulation. -/
def tabulate {n : ℕ} {X : Fin n → Type} :
    (∀ i, X i) ≃ {v : Vector (Sigma X) n // ∀ i : Fin n, v[i].1 = i} where
  toFun f := ⟨Vector.ofFn fun i => (⟨i, f i⟩ : Sigma X), by intro i; simp⟩
  invFun v i := cast (congrArg X (v.2 i)) v.1[i].2
  left_inv f := by
    funext i
    have entry (u : Sigma X) (e : u = ⟨i, f i⟩) (h : u.1 = i) :
        cast (congrArg X h) u.2 = f i := by subst u; rfl
    exact entry _ (by simp) (by simp)
  right_inv v := by
    apply Subtype.ext
    apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn]
    have entry (i : Fin n) (u : Sigma X) (h : u.1 = i) :
        (⟨i, cast (congrArg X h) u.2⟩ : Sigma X) = u := by subst i; rfl
    exact entry ⟨j, hj⟩ _ (v.2 _)

/-- Compose through an actual vector so each repeated query reuses the decoded
coefficients. A function returning another function can be compiled with both
arguments in scope, rebuilding the vector per lookup. -/
def cache {n : ℕ} {X : Fin n → Type} : (∀ i, X i) ≃ (∀ i, X i) :=
  tabulate.trans tabulate.symm

def replicate (n : ℕ) (a : Block A) : Block (Vec n A) :=
  ⟨n * a.width, (finProdFinEquiv.symm.arrowCongr (Equiv.refl F)).trans
    ((Equiv.curry _ _ _).trans (((Equiv.refl _).arrowCongr a.read).trans cache))⟩

def indexed {n : ℕ} {X : Fin n → Type} (b : ∀ i, Block (X i)) : Block (∀ i, X i) :=
  ⟨∑ i, (b i).width,
   ((finSigmaFinEquiv (n := fun i => (b i).width)).symm.arrowCongr (Equiv.refl F)).trans
    ((Equiv.piCurry (fun i (_ : Fin (b i).width) => F)).trans
      ((Equiv.piCongrRight fun i => (b i).read).trans cache))⟩

def base (n : ℕ) : Block (Vec n F) := ⟨n, cache⟩
def extension : Block EF := ⟨5, efEquiv⟩
def vec (n : ℕ) : Block (Vec n EF) := replicate n extension
def batch (n d : ℕ) : Block (Batch.View n d) := (replicate n (vec d)).prod extension

def piop (s : Piop.Shape) : Block (Piop.View s) :=
  ((vec 64).prod (vec 32)).prod <|
    (indexed fun i : Fin s.layers => (batch (5 + i.val) 3).prod ((vec 4).prod (vec 2))).prod <|
    (vec s.sealed).prod <| (batch s.height s.degree).prod <|
      (vec s.columns).prod (vec (s.degree - 1))

end Block
end LeanVM.ZeroKnowledge
