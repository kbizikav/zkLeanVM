module

public import ZkGuest.SpotRow

@[expose] public section

/-! The short rows occupy positions 0–5, 7–10, 12–15, 17–20 and 22–25. The four gaps are the separately evaluated switches. -/

namespace ZkGuest.SpotChecks

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Reader SaltedBatches SpotRow

def keys (i : ℕ) := (List.range (width i)).map fun j => (i, j)

def shorts := keys 0 ++ keys 1 ++ keys 2 ++ keys 3 ++ keys 4

def offset (i : ℕ) := if i = 0 then 0 else 2 + 5 * i

variable (m : Memory) (dir pw : F)

def source (i j : ℕ) := cell m (cell m (dir + natToF i) + natToF j)

def amount (x : EF) (ij : ℕ × ℕ) :=
  evaluate m (source m dir ij.1 ij.2) 41 x * ef m (pw + natToF (5 * (offset ij.1 + ij.2)))

def Combined (ks : List (ℕ × ℕ)) (out : F) :=
  ∀ x, evaluate m out 41 x = (ks.map (amount m dir pw x)).sum

theorem first {a : F} (p : Powers m 26 a pw) :
    Combined m dir pw [(0, 0)] (cell m (cell m dir)) := by
  have one := p 0 (by decide)
  simp only [Nat.mul_zero, natToF_zero, add_zero, pow_zero] at one
  intro x
  simp only [List.map_singleton, List.sum_singleton, amount, source, offset, ↓reduceIte,
    Nat.mul_zero, natToF_zero, add_zero, one, mul_one]

theorem next (i j : ℕ) {ks : List (ℕ × ℕ)} {prev dst : F}
    (h : Combined m dir pw ks prev)
    (val : ∀ x, evaluate m dst 41 x = evaluate m prev 41 x +
      evaluate m (source m dir i j) 41 x * ef m (pw + natToF (5 * (offset i + j)))) :
    Combined m dir pw (ks ++ [(i, j)]) dst := by
  intro x
  rw [val, h, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  rfl

theorem visited {pw leaves gamma blind pts short switches loop : F}
    (zero : cell m (loop + 2) = 0)
    (a : cell m (loop + 3) = pw) (b : cell m (loop + 4) = blind)
    (c : cell m (loop + 5) = leaves) (d : cell m (loop + 6) = gamma)
    (e : cell m (loop + 7) = pts) (f : cell m (loop + 8) = short)
    (g : cell m (loop + 9) = switches)
    (run : FixedLoop.Spec m 38 380 7 (turn m) loop) :
    ∀ j < 38, check m pw blind leaves gamma pts short switches (natToF j) := by
  rw [← a, ← b, ← c, ← d, ← e, ← f, ← g]
  exact run (by decide) zero

def Post (π : List F → List F) (m : Memory) (fp : F) : Prop :=
  let a := slot m fp
  Pos π m (a 2) 8 (a 9) false none true ∧ cell m (a 9 + 16) = cell m (a 2 + 16) ∧
  Powers m 26 (a 9 + 8) (a 30) ∧
  Pos π m (a 9) 8 (a 31) false none true ∧ cell m (a 31 + 16) = cell m (a 9 + 16) ∧
  Sampled π m 5 (a 31) (a 8) (a 78) ∧
  (∀ i < 5, ZkGuest.Batch π m 14 (if i = 0 then 5 else 4) 1047035213 38
    (a 78) (cell m (a 3 + natToF i)) (a (127 + 80 * i)) (cell m (a 82 + natToF i))) ∧
  ZkGuest.Batch π m 14 17 1047035213 38 (a 78) (a 4) (a 527) (a 488) ∧
  Combined m (a 5) (a 30) shorts (a 656) ∧
  ∀ j < 38, check m (a 30) (a 488) (a 82) (a 7) (a 527) (a 656) (a 6) (natToF j)

def Call (π : List F → List F) (m : Memory) (fp : F) : Prop :=
  let a := slot m fp
  let arg := slot m (a 1417)
  arg 2 = a 1349 ∧ arg 3 = a 140 ∧ arg 4 = a 326 + 8 ∧
    arg 5 = a 334 ∧ arg 6 = a 340 ∧ arg 7 = a 330 ∧
    Post π m (a 1417) ∧ arg 8 = a 1416

end ZkGuest.SpotChecks
