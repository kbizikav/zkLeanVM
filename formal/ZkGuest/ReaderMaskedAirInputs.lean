module

public import ZkGuest.MaskedAir
public import ZkGuest.ReaderMaskedColumns
public import ZkGuest.ReaderAirParts
public import ZkLeanVM.Air
public import ZkLeanVM.Tables

@[expose] public section

/-! The AIR checksum subtracts both incoming precompile numerators. Each denominator uses the same post-commitment gamma as LogUp. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open ZkLeanVM.Air

variable {m : Memory} {fp : F}

def alpha (m : Memory) (fp : F) := ef m (cell m (fp + 15523) + 8)
def weights (m : Memory) (fp : F) := powers (alpha m fp) 145

def target (m : Memory) (fp : F) :=
  airInitialSum (columnsAt m fp) (gammaAt m true fp) (weights m fp)

theorem powers_at (h : MaskedAir.Initial.Post Poseidon.permute m fp) :
    efs m (cell m (fp + 15627)) 145 = weights m fp := by
  obtain ⟨ptr, arg, power, dest, _⟩ := h
  rw [arg, ptr, dest] at power
  exact powers_efs power

def batch (ps : List EF) (gamma a b c d e f : EF) :=
  (ps.getD 0 0 * a + ps.getD 1 0 * (gamma - b)) +
  (ps.getD 14 0 * (0 - c) + ps.getD 15 0 * (gamma - d)) +
  (ps.getD 49 0 * (0 - e) + ps.getD 50 0 * (gamma - f))

theorem batch_eval (S : LinearSem Affine) (gamma : EF) (ps : List EF) :
    S.sem (airInitialSum (columnsAt m fp) gamma ps) =
    batch ps gamma (S.sem (sealedAt m fp 1277 10524)) (S.sem (sealedAt m fp 1278 10551))
      (S.sem (sealedAt m fp 1298 11110)) (S.sem (sealedAt m fp 1299 11137))
      (S.sem (sealedAt m fp 1318 12568)) (S.sem (sealedAt m fp 1319 12595)) := by
  rw [sem_airInitialSum S _ _ _ (fun t ht => (tables_shape t ht).2.1)]
  let v := fun i j => S.sem (sealedAt m fp i j)
  change Verifier.dotProduct (ps.drop 0)
    ((1 * v 1277 10524) :: (gamma - v 1278 10551) :: (List.replicate 12 0 ++
      ((0 - 1) * v 1298 11110) :: (gamma - v 1299 11137) :: (List.replicate 33 0 ++
        ((0 - 1) * v 1318 12568) :: (gamma - v 1319 12595) :: (List.replicate 94 0 ++ [])))) = _
  simp only [dotProduct_drop_cons, dotProduct_drop_zeros, dotProduct_nil_right, Nat.reduceAdd,
    batch, v]
  ring

def precompileBatch (m : Memory) (fp : F) (gamma : EF) (base : ℕ) :=
  batch (weights m fp) gamma (fieldAt m fp base) (fieldAt m fp (base + 6))
    (fieldAt m fp (base + 1)) (fieldAt m fp (base + 7))
    (fieldAt m fp (base + 2)) (fieldAt m fp (base + 8))

set_option maxHeartbeats 800000 in
theorem initial_form (dir : Directories m fp) :
    Form (pad m (cell m (fp + 123))) (target m fp)
      (precompileBatch m fp (gammaAt m true fp) 9843) (precompileBatch m fp 0 9846) := by
  obtain ⟨⟨a, b, c, d, _⟩, ⟨e, f, g, h, _⟩, ⟨i, j, k, l, _⟩⟩ := dir
  apply form_of_scale
  intro t
  have hsem := batch_eval (m := m) (fp := fp) (LinearSem.pads (scale m fp t))
    (gammaAt m true fp) (weights m fp)
  simp only [sample_eval, sample, scale] at hsem
  unfold precompileBatch fieldAt
  simp only [execution, extension, permutation, Nat.reduceAdd, natToF_eq, Nat.cast_ofNat]
    at a b c d e f g h i j k l ⊢
  rw [a, c, e, g, i, k, b, d, f, h, j, l]
  apply hsem.trans
  simp only [batch, fieldAt, pad, MaskedLayer.atPad, natToF_eq, Nat.cast_ofNat]
  ring

set_option maxHeartbeats 950000 in
theorem initial_stored (h : MaskedAir.Initial.Post Poseidon.permute m fp)
    (b : Blocks m fp) (dir : Directories m fp) (zero : ef m 8 = 0) :
    Stored m (cell m (fp + 123)) (cell m (fp + 15776)) (cell m (fp + 15797)) (target m fp) := by
  obtain ⟨n₁, _, d₁, p₁, u₁, ptr₁, c₁, start, a₁, e₁, adr₁, w₁, init,
    _, z₂, s₂, _, y₂, t₂, q₂, n₂, _, d₂, p₂, u₂, c₂, add₂, a₂, e₂, w₂, sum₂,
    _, z₃, s₃, _, y₃, t₃, q₃, n₃, _, d₃, p₃, u₃, c₃, out, add₃, a₃, e₃, w₃, mask, sum₃, _⟩ :=
      afterFacts h 4
  rw [← z₂, zero] at s₂
  rw [← z₃, zero] at s₃
  rw [← y₂, zero] at t₂
  rw [← y₃, zero] at t₃
  have get (i : ℕ) (hi : i < 145) :
      (weights m fp).getD i 0 = ef m (cell m (fp + 15627) + natToF (5 * i)) := by
    rw [← powers_at h]
    simp [efs, List.getD, hi]
  have H := initial_form dir
  unfold precompileBatch batch at H
  rw [get 0 (by decide), get 1 (by decide), get 14 (by decide), get 15 (by decide),
    get 49 (by decide), get 50 (by decide), Nat.mul_zero, natToF_zero, add_zero,
    ← b.memory.gamma] at H
  rw [Stored, out, add₃, add₂, start, ptr₁, c₁, n₁, u₁, p₁, ← sub_eq_of_eq_add' d₁,
    c₂, n₂, q₂, ← sub_eq_of_eq_add' s₂, u₂, p₂, ← sub_eq_of_eq_add' d₂,
    c₃, n₃, q₃, ← sub_eq_of_eq_add' s₃, u₃, p₃, ← sub_eq_of_eq_add' d₃,
    mask, sum₃, sum₂, init, adr₁, b.memory.zero, zero_add, zero_add,
    ← sub_eq_of_eq_add' w₁, a₁, e₁, p₁, ← sub_eq_of_eq_add' w₂, a₂, q₂,
    ← sub_eq_of_eq_add' t₂, e₂, p₂, ← sub_eq_of_eq_add' w₃, a₃, q₃,
    ← sub_eq_of_eq_add' t₃, e₃, p₃]
  simp only [sub_eq_add_neg, mul_neg, zero_add] at H ⊢
  exact H

end ZkGuest.Reader.Masked
