module

public import ZkLeanVM.Extract.Log
public import ZkLeanVM.Extract.Opening

@[expose] public section

/-! Without the first root every leaf defaults to zero. Interpolation then
succeeds on its first try and produces only the zero message. -/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Whir
open CompPoly CompPoly.CPolynomial.NTT Decoder

private theorem interpolate_zero {h : ℕ} (small : h ≤ 24) {u : Masked.ColumnTable}
    {width : ℕ} (zero : ∀ i < 2 ^ h, u i = List.replicate width 0) (j : ℕ) :
    Transform.column h small u j = 0 := by
  apply CPolynomial.toPoly_injective
  rw [Transform.column, interpolate_eq_interpolatePow, CPolynomial.CLagrange.interpolatePow,
    CPolynomial.CLagrange.cinterpolate_eq_interpolate, Lagrange.interpolate_apply]
  have z (i : Fin (2 ^ h)) : project ((u i.val).getD j 0) = 0 := by
    rw [zero i i.isLt]
    simp
    rfl
  simp only [Vector.get_ofFn, CPolynomial.toPoly_zero]
  apply Finset.sum_eq_zero
  intro i _
  rw [z i, map_zero, zero_mul]

private theorem evals_zero (m n : ℕ) :
    evalsOf m (List.replicate n 0) = List.replicate (2 ^ m) 0 := by
  induction m generalizing n with
  | zero => cases n <;> rfl
  | succ m ih =>
    rw [evalsOf, List.take_replicate, List.drop_replicate, ih, ih]
    simp [pow_succ]
    exact List.flatten_replicate_replicate (m := 2)

private theorem zero_message (m k : ℕ) :
    Transform.messageColumn k m 0 = List.replicate (2 ^ m) 0 := by
  have coeff (j : ℕ) : EF.ofBase (fromK ((0 : Candidate).coeff j)) = 0 := by
    rw [CPolynomial.coeff_toPoly]
    simp
    rfl
  simp [Transform.messageColumn, coefficients, coeff, evals_zero]

private theorem zero_table (scalar : Masked.Scalar) {h k m s a : ℕ} {u : Masked.ColumnTable}
    (small : h ≤ 24) (zero : ∀ i < 2 ^ h, u i = List.replicate (2 ^ s) 0) :
    decodeTables scalar h k m s a u = [List.replicate (2 ^ s * 2 ^ m) 0] := by
  let rows := Masked.row (Masked.cache (2 ^ h) u)
  have cached (i) (hi : i < 2 ^ h) : rows i = List.replicate (2 ^ s) 0 :=
    (Masked.cache_eq _ _ hi).trans (zero i hi)
  have eq : Transform.tryTable h k m s rows = some (List.replicate (2 ^ s * 2 ^ m) 0) := by
    rw [Transform.tryTable, dite_eq_left small]
    have col : Transform.column h small rows = fun _ => 0 :=
      funext (interpolate_zero small cached)
    have sz : (0 : Candidate).val.size = 0 := rfl
    simp [col, sz, List.flatMap_def, zero_message]
  change (match Transform.tryTable h k m s rows with
    | some tab => [tab]
    | none => _) = _
  rw [eq]

theorem Merkle.wordAtWidth_missing {get : Merkle.Index} {h : ℕ} {root : List F}
    (miss : get (Merkle.rootSelector h) root = none) (cells i : ℕ) :
    Merkle.wordAtWidth get root cells h i = none := by
  unfold Merkle.wordAtWidth Merkle.read
  split
  · cases h + cells / 8 with
    | zero => rfl
    | succ n => rw [Merkle.walk, miss]; rfl
  · rfl

theorem decodeRow_missing (backend : Backend) {r : ProfileRow} {get : Merkle.Index}
    {root : List F} (small : (r.cfg.oracle 0).logHeight ≤ 24)
    (miss : get (Merkle.rootSelector (r.cfg.oracle 0).logHeight) root = none) :
    decodeRow backend r (Merkle.word get root (2 ^ (r.cfg.oracle 0).fold)) =
      [List.replicate (2 ^ (r.cfg.oracle 0).fold * 2 ^ (r.cfg.oracle 1).vars) 0] := by
  apply zero_table _ small
  intro j _
  simp only [zkTable, zkRow, Merkle.word, Merkle.wordAtWidth_missing miss]
  rfl

end ZkLeanVM.Extract
