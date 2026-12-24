module

public import LeanVM.ZeroKnowledge.Base
public import LeanVM.Whir.Uni

@[expose] public section

/-!
# Evaluation tables to transmitted coefficients

The last coordinate varies fastest in an evaluation table. Its coefficient
occupies the top bit, so put the values at zero before the differences.
-/

namespace LeanVM.ZeroKnowledge.Opening

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir

def halves : List EF → List EF × List EF
  | a :: b :: rest =>
    let (lo, hi) := halves rest
    (a :: lo, (b - a) :: hi)
  | _ => ([], [])

private theorem halves_spec : ∀ (k : ℕ) (t : List EF), t.length = k * 2 →
    (halves t).1.length = k ∧ (halves t).2.length = k ∧
      (List.zipWith (fun a b => [a, a + b]) (halves t).1 (halves t).2).flatten = t
  | 0, t, ht => by simp [List.length_eq_zero_iff.mp (by simpa using ht : t.length = 0), halves]
  | k+1, [], h => by simp at h
  | k+1, [_], h => by simp at h; omega
  | k+1, a :: b :: t, ht => by
    obtain ⟨h1, h2, h3⟩ := halves_spec k t (by simp only [List.length_cons] at ht; omega)
    simp only [halves, List.length_cons, h1, h2, List.zipWith_cons_cons, List.flatten_cons,
      List.cons_append, List.nil_append, h3, add_sub_cancel, and_self]

def toCoefficients : ℕ → List EF → List EF
  | 0, t => t
  | m+1, t => toCoefficients m (halves t).1 ++ toCoefficients m (halves t).2

theorem toCoefficients_spec : ∀ (m : ℕ) (t : List EF), t.length = 2 ^ m →
    (toCoefficients m t).length = 2 ^ m ∧ evalsOf m (toCoefficients m t) = t
  | 0, t, ht => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using ht)
    exact ⟨rfl, rfl⟩
  | m + 1, t, ht => by
    obtain ⟨h1, h2, h3⟩ := halves_spec (2 ^ m) t (by rw [ht, pow_succ])
    obtain ⟨hl, el⟩ := toCoefficients_spec m _ h1
    obtain ⟨hr, er⟩ := toCoefficients_spec m _ h2
    rw [toCoefficients, List.length_append, hl, hr, pow_succ, evalsOf, List.length_append]
    have e : ((toCoefficients m (halves t).1).length + (toCoefficients m (halves t).2).length) / 2 =
        (toCoefficients m (halves t).1).length := by omega
    rw [e, List.take_left, List.drop_left, el, er, h3]
    exact ⟨by omega, rfl⟩

end LeanVM.ZeroKnowledge.Opening
