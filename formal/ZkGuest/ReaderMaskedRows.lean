module

public import ZkGuest.ReaderMaskedAliases
public import ZkGuest.ReaderLookup

@[expose] public section

/-! The lookup row's first coordinate is the address plus the interaction index. Its tag and index affect only the constant part of the fingerprint. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup

def busesAt (m : Memory) (fp : F) : BusPoint :=
  ⟨gammaAt m true fp, evalEq (betaAt m true fp), point m fp, 24⟩

/-- The domain separator, offset added to the address, and directory slots. -/
abbrev RowSpec := ℕ × ℕ × List ℕ

def rowValue (m : Memory) (fp : F) (t : EF) (x : RowSpec) : Item :=
  (x.1, match x.2.2 with
    | [] => []
    | k :: ks => (EF.ofBase (natToF x.2.1) + wired m fp t k) :: ks.map (wired m fp t))

def indexed (m : Memory) (fp : F) (i : ℕ) : List ℕ → List EF
  | [] => []
  | k :: ks => (EF.ofBase (natToF i) + fieldAt m fp k) :: ks.map (fieldAt m fp)

def masks (m : Memory) (fp : F) (ks : List ℕ) :=
  ks.map fun k => fieldAt m fp (k + 330)

variable {m : Memory} {fp : F}

theorem linear_tail (t : EF) (eq : List EF) (ks : List ℕ) :
    Verifier.dotProduct eq (ks.map (wired m fp t)) =
      Verifier.dotProduct eq (ks.map (fieldAt m fp)) -
        t * Verifier.dotProduct eq (masks m fp ks) := by
  induction ks generalizing eq with
  | nil => simp [masks, Air.dotProduct_nil_right]
  | cons k ks ih =>
    cases eq with
    | nil => simp [Air.dotProduct_nil_left]
    | cons x xs =>
      rw [List.map_cons, List.map_cons, show masks m fp (k :: ks) =
        fieldAt m fp (k + 330) :: masks m fp ks from rfl,
        Air.dotProduct_cons, Air.dotProduct_cons, Air.dotProduct_cons, ih, wired]
      ring

theorem linear_row (t : EF) (eq : List EF) (row : RowSpec) :
    Verifier.dotProduct eq (rowValue m fp t row).2 =
      Verifier.dotProduct eq (indexed m fp row.2.1 row.2.2) -
        t * Verifier.dotProduct eq (masks m fp row.2.2) := by
  obtain ⟨tag, i, ks⟩ := row
  cases ks with
  | nil => simp [rowValue, indexed, masks, Air.dotProduct_nil_right]
  | cons k ks =>
    cases eq with
    | nil => simp [Air.dotProduct_nil_left]
    | cons x xs =>
      change Verifier.dotProduct _ (_ :: _) =
        Verifier.dotProduct _ (_ :: _) - t *
          Verifier.dotProduct _ (fieldAt m fp (k + 330) :: masks m fp ks)
      rw [Air.dotProduct_cons, Air.dotProduct_cons, Air.dotProduct_cons, linear_tail, wired]
      ring

structure Partial where
  offset : F
  num : EF
  den : EF
  mask : EF

def partialAt (m : Memory) (fp : F) (pos : ℕ) (nc : EF) (dc dw : ℕ) : Partial :=
  ⟨cell m (fp + natToF pos), nc, ef m (fp + natToF dc),
    ef m (fp + natToF dw)⟩

def Partial.eval (x : Partial) (t nw : EF) := (x.num - t * nw, x.den - t * x.mask)

def Rows (m : Memory) (fp : F) (h k : ℕ) (a b : Partial) (xs : List RowSpec) : Prop :=
  a.offset = natToF (k * 2 ^ h) →
    b.offset = natToF ((k + xs.length) * 2 ^ h) ∧
    ∀ (_ : Weights m fp) (t nw : EF), b.eval t nw = a.eval t nw +
      (busesAt m fp).subtotal h ((k + 1) * 2 ^ h) (xs.map (rowValue m fp t))

theorem Rows.append {h k : ℕ} {a b c : Partial} {xs ys : List RowSpec}
    (first : Rows m fp h k a b xs) (second : Rows m fp h (k + xs.length) b c ys) :
    Rows m fp h k a c (xs ++ ys) := by
  intro beginAt
  obtain ⟨next, left⟩ := first beginAt
  obtain ⟨endAt, right⟩ := second next
  refine ⟨by rw [List.length_append, ← Nat.add_assoc]; exact endAt, fun w t nw => ?_⟩
  rw [right w, left w, add_assoc, List.map_append, BusPoint.subtotal_append, List.length_map,
    ← Nat.add_mul, show k + 1 + xs.length = k + xs.length + 1 by omega]

theorem block_index (h k : ℕ) (small : k < P) (size : h ≤ 24)
    {frame v u : F} (offset : u = natToF (k * 2 ^ h))
    (div : u = natToF (2 ^ h) * cell m (frame + 2))
    (len : cell m (frame + 3) = natToF (24 - h))
    (pt : cell m (frame + 4) = cell m (fp + 9542)) (call : Prefix.Spec m frame)
    (result : cell m (frame + 5) = v) :
    ef m v = prefAt (point m fp) 24 (k * 2 ^ h) h := by
  have shift : (k * 2 ^ h) >>> h = k := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity)]
  refine location_at _ _ size (by rw [shift]; exact small) ?_ len pt call result
  rw [shift]
  have nz : natToF (2 ^ h) ≠ 0 := by
    rw [natToF_eq, Nat.cast_pow]
    exact pow_ne_zero _ (by decide)
  apply mul_left_cancel₀ nz
  rw [← div, offset, natToF_mul, mul_comm]

theorem Rows.one (m : Memory) (fp : F) (h k : ℕ) (a b : Partial) (x : RowSpec)
    {frame v u z : F} (small : k + 1 < P) (size : h ≤ 24)
    (width : x.2.2.length ≤ 16) (inc : b.offset = a.offset + natToF (2 ^ h))
    (div : b.offset = natToF (2 ^ h) * cell m (frame + 2))
    (len : cell m (frame + 3) = natToF (24 - h))
    (pt : cell m (frame + 4) = cell m (fp + 9542)) (call : Prefix.Spec m frame)
    (result : cell m (frame + 5) = v)
    (nc : b.num = a.num + ef m v)
    (dc : b.den = a.den + ef m v * (ef m (fp + 113) -
      (dotSum m false u (cell m (fp + 9539)) x.2.2.length +
        EF.ofBase (natToF x.1) * ef m (cell m (fp + 9796)))))
    (dw : a.mask = ef m v * dotSum m false z (cell m (fp + 9539)) x.2.2.length + b.mask)
    (c : ef m 32 = 1 → efs m u x.2.2.length = indexed m fp x.2.1 x.2.2)
    (w : ef m 32 = 1 → efs m z x.2.2.length = masks m fp x.2.2) :
    Rows m fp h k a b [x] := by
  intro start
  have off : b.offset = natToF ((k + 1) * 2 ^ h) := by
    rw [inc, start, Nat.succ_mul, natToF_add]
  have select := block_index h _ small size off div len pt call result
  refine ⟨off, fun beta t nw => ?_⟩
  rw [select, beta.gamma, beta.tag, dot_weights width, beta.beta, c beta.one] at dc
  rw [select, dot_weights width, beta.beta, w beta.one] at dw
  simp only [List.map_cons, List.map_nil, BusPoint.subtotal, add_zero, BusPoint.single,
    busesAt, Partial.eval, Prod.mk_add_mk, nc, dc, dw, select, fingerPrint, linear_row,
    show (rowValue m fp t x).1 = x.1 from rfl, Prod.mk.injEq]
  constructor <;> ring

abbrev Batch.Post (π : List F → List F) (m : Memory) (src dst : ℕ)
    (slots keys : List ℕ) (first last : F → F) (h k : ℕ) (a b : F → Partial)
    (xs : List RowSpec) (fp : F) :=
  MaskedInput.Post π m src dst slots fp ∧
  Assigned m fp (first fp) (last fp) slots keys ∧ Rows m fp h k (a fp) (b fp) xs

theorem Rows.direct (ks : List ℕ) (k : ℕ) :
    indexed m fp 0 (k :: ks) = (k :: ks).map (fieldAt m fp) := by
  rw [indexed, show EF.ofBase (natToF 0) = (0 : EF) from rfl, zero_add]
  rfl

end ZkGuest.Reader.Masked
