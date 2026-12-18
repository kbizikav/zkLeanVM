module

public import ZkGuest.ReaderStackTerms
public import ZkGuest.ReaderColumnRange

@[expose] public section

/-! Contiguous groups share one coefficient array. Tracking the next address excludes gaps between groups. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def Subtotal (m : Memory) (start stop : F) (a b : EF) (xs : List EF) : Prop :=
  stop = start + natToF (5 * xs.length) ∧
    b = a + Verifier.dotProduct xs (efs m start xs.length)

namespace Subtotal

variable {m : Memory} {p q r : F} {a b c x t : EF} {xs ys : List EF}

theorem nil : Subtotal m p p a a [] := by
  simp only [Subtotal, List.length_nil, Nat.mul_zero, natToF_zero, add_zero,
    Air.dotProduct_nil_left, and_self]

theorem append (h : Subtotal m p q a b xs) (g : Subtotal m q r b c ys) :
    Subtotal m p r a c (xs ++ ys) := by
  constructor
  · rw [g.1, h.1, List.length_append, Nat.mul_add, natToF_add, add_assoc]
  · rw [List.length_append, efs_add, ← h.1, split_dot (length_efs _ _ _).symm, g.2, h.2,
      add_assoc]

theorem step (move : q = p + 5) (mul : t = ef m p * x) (add : b = a + t)
    (rest : Subtotal m q r b c xs) : Subtotal m p r a c (x :: xs) := by
  constructor
  · rw [rest.1, move, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm _ 5,
      natToF_add, add_assoc]; rfl
  · rw [List.length_cons, first_ef, Air.dotProduct_cons, ← move, rest.2, add, mul,
      mul_comm (ef m p), add_assoc]

theorem scale {u : EF} (h : Subtotal m p q 0 u xs) (mul : t = u * x)
    (add : b = a + t) : Subtotal m p q a b (xs.map (· * x)) := by
  rw [Subtotal, List.length_map, scaled, add, mul, h.2, zero_add]
  exact ⟨h.1, rfl⟩

theorem dense {n : ℕ} {v o : F} (pos : 0 < n) (move : q = p + natToF (5 * n))
    (dot : ef m o = extVal m .dotProduct false p v 0 n) :
    Subtotal m p q 0 (ef m o) (efs m v n) := by
  rw [Subtotal, length_efs, zero_add, dotSum_of m pos dot, dot_ext]
  exact ⟨move, rfl⟩

end Subtotal

def samples (m : Memory) (v : F) (ks : List ℕ) :=
  ks.map (fun i => ef m (v + natToF (5 * i)))

variable {m : Memory} {v : F} {q : List EF} {off width cols : ℕ}

theorem Selectors.sparse (h : Selectors m v q off width cols) (ks : List ℕ)
    (bound : ∀ i ∈ ks, i ≤ cols) :
    prefixWeights q off width ks = samples m v ks :=
  List.map_congr_left fun i hi => (h i (bound i hi)).symm

theorem Selectors.dense (h : Selectors m v q off width cols) (n : ℕ) (bound : n ≤ cols + 1) :
    prefixWeights q off width (List.range n) = efs m v n := by
  apply h.sparse
  intro i hi
  have := List.mem_range.mp hi
  omega

end ZkGuest.Reader
