module

public import ZkLeanVM.Terminal.Fractions
public import ZkLeanVM.Weights

@[expose] public section

/-!
# The terminal proof's sumcheck

The summand of the terminal proof's one sumcheck, read as two of the AIR's (`Air.summand`), so
that what is proved of that one carries over: a section's constraints (a table's own and its
groups') are the constraints of a table (`Section.consTable`), batched by powers of `alpha`
against `eq(eqPoint, ·)`; and its balance is the one constraint of another table
(`Section.balTable`), against `eq` at the point of halves, which is the constant `2^-h`.

If the sumcheck's checks pass on a claim of zero, the evaluations read are the witness's and no
challenge of the sumcheck is bad, the constraints' extensions at `eqPoint`, batched, and the
balances, add up to zero (`grouped_sumcheck`).
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Logup

theorem two_ne_zero_EF : (2 : EF) ≠ 0 := by
  have h : (2 : EF) = EF.ofBase 2 := (map_ofNat ofBaseHom 2).symm
  rw [h]
  intro h0
  have := congrArg EF.c0 h0
  revert this
  decide

/-- `eq` at the point of halves is a constant. -/
theorem eqPoly_half : ∀ (h : ℕ) (y : List EF), y.length = h →
    eqPoly (List.replicate h (2 : EF)⁻¹) y = ((2 : EF)⁻¹) ^ h
  | 0, y, _ => by simp [eqPoly_nil_left]
  | h + 1, [], hy => by simp at hy
  | h + 1, b :: y, hy => by
    have h2 := two_ne_zero_EF
    rw [List.replicate_succ, eqPoly_cons, eqPoly_half h y (by simpa using hy), pow_succ]
    field_simp
    ring

/-- A table's extension at the point of halves is its mean. -/
theorem evalML_half : ∀ (h : ℕ) (T : List EF), T.length = 2 ^ h →
    evalMultilinearByEvals T (List.replicate h (2 : EF)⁻¹) = ((2 : EF)⁻¹) ^ h * T.sum
  | 0, T, hT => by
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hT)
    simp [evalML_nil]
  | h + 1, T, hT => by
    have h2 := two_ne_zero_EF
    obtain ⟨lo, hi, rfl, hlo, hhi⟩ := exists_halves hT
    rw [List.replicate_succ, evalML_append _ _ lo hi (by simpa using hlo) (by simpa using hhi),
      evalML_half h lo hlo, evalML_half h hi hhi, List.sum_append, pow_succ]
    field_simp
    ring

/-! ## A section as two tables -/

def Section.nShift (s : Section) : ℕ :=
  match s.table with
  | some t => t.nShift
  | none => 0

/-- A section's columns: those its fractions are built from, then its helpers'. -/
def Section.nFlat (s : Section) : ℕ := s.sourceColumns + 5 * s.groups.length

/-- A section's constraints, as a table's. -/
def Section.consTable (s : Section) (gamma : EF) : Table where
  name := s.name
  nColumns := s.nFlat
  buses := []
  pushes := false
  airDegree := 10
  nConstraints := s.nConstraints
  nShift := s.nShift
  maxLogHeight := 0
  constraints := fun flat next betaEq => (s.relation flat next gamma betaEq).1

/-- A section's balance, times its weight and its number of rows, as a table's one constraint. -/
def Section.balTable (s : Section) (gamma weight : EF) : Table where
  name := s.name
  nColumns := s.nFlat
  buses := []
  pushes := false
  airDegree := 10
  nConstraints := 1
  nShift := s.nShift
  maxLogHeight := 0
  constraints := fun flat next betaEq =>
    [(2 : EF) ^ s.logRows * weight * (s.relation flat next gamma betaEq).2]

theorem Section.consTable_constraints (s : Section) (gamma : EF) (flat next betaEq : List EF) :
    (s.consTable gamma).constraints flat next betaEq = (s.relation flat next gamma betaEq).1 := rfl

theorem Section.balTable_constraints (s : Section) (gamma weight : EF)
    (flat next betaEq : List EF) :
    (s.balTable gamma weight).constraints flat next betaEq
      = [(2 : EF) ^ s.logRows * weight * (s.relation flat next gamma betaEq).2] := rfl

theorem Section.consTable_name (s : Section) (gamma : EF) : (s.consTable gamma).name = s.name := rfl

theorem Section.balTable_name (s : Section) (gamma weight : EF) :
    (s.balTable gamma weight).name = s.name := rfl

theorem Section.consTable_nConstraints (s : Section) (gamma : EF) :
    (s.consTable gamma).nConstraints = s.nConstraints := rfl

theorem Section.balTable_nConstraints (s : Section) (gamma weight : EF) :
    (s.balTable gamma weight).nConstraints = 1 := rfl

theorem flatAt_balTable (w : TableWitness) (s : Section) (gamma weight : EF) (pt : List EF) :
    flatAt w (s.balTable gamma weight) pt = flatAt w (s.consTable gamma) pt := rfl

theorem nextAt_balTable (w : TableWitness) (s : Section) (gamma weight : EF) (pt : List EF) :
    nextAt w (s.balTable gamma weight) pt = nextAt w (s.consTable gamma) pt := rfl

/-- The evaluations the proof gives for a section are those of the columns `w` at `pt`. -/
def Section.TrueAt (s : Section) (w : TableWitness) (gamma : EF) (values pt : List EF) : Prop :=
  s.expand values pt = (flatAt w (s.consTable gamma) pt, nextAt w (s.consTable gamma) pt)

variable (tw : String → TableWitness) (gamma : EF) (betaEq eqPoint A : List EF) (weight : EF)

/-- The sections' constraints, as tables with their heights. -/
def consTables (l : List (Section × List EF)) : List (Table × ℕ) :=
  l.map fun x => (x.1.consTable gamma, x.1.logRows)

/-- The sections' balances, as tables with their heights. -/
def balTables (l : List (Section × List EF)) : List (Table × ℕ) :=
  l.map fun x => (x.1.balTable gamma weight, x.1.logRows)

/-- The point of halves. -/
noncomputable def halves (n : ℕ) : List EF := List.replicate n (2 : EF)⁻¹

theorem lastN_halves {n h : ℕ} (hle : h ≤ n) :
    lastN (halves n) h = List.replicate h (2 : EF)⁻¹ := by
  simp only [lastN, halves, List.length_replicate, List.drop_replicate]
  congr 1
  omega

/-- **The sumcheck's summand** on `n` variables: the constraints against `eq(eqPoint, ·)` and
the balances. -/
noncomputable def groupedSummand (n : ℕ) (l : List (Section × List EF)) (pt : List EF) : EF :=
  summand tw eqPoint betaEq A (consTables gamma l) 0 pt
    + summand tw (halves n) betaEq (List.replicate l.length 1) (balTables gamma weight l) 0 pt

theorem dotProduct_one (x : EF) : Verifier.dotProduct [1] [x] = x := by
  simp [Verifier.dotProduct, sum_eq]

/-- `finalEvaluation` is the two summands at the sumcheck's point, the evaluations read being
the witness's. -/
theorem finalEvaluation_eq' (sc : List EF) : ∀ (l : List (Section × List EF)) (ao bo : ℕ),
    (∀ x ∈ l, x.1.logRows ≤ sc.length
      ∧ x.1.TrueAt (tw x.1.name) gamma x.2 (naturalPoint sc x.1.logRows)) →
    finalEvaluation gamma betaEq eqPoint A weight sc l ao
      = summand tw eqPoint betaEq A (consTables gamma l) ao sc
        + summand tw (halves sc.length) betaEq (List.replicate (bo + l.length) 1)
            (balTables gamma weight l) bo sc
  | [], _, _, _ => by simp [finalEvaluation, summand, consTables, balTables]
  | (s, values) :: rest, ao, bo, h => by
    have hle : s.logRows ≤ sc.length := (h (s, values) List.mem_cons_self).1
    have htrue : s.expand values (naturalPoint sc s.logRows)
        = (flatAt (tw s.name) (s.consTable gamma) (naturalPoint sc s.logRows),
          nextAt (tw s.name) (s.consTable gamma) (naturalPoint sc s.logRows)) :=
      (h (s, values) List.mem_cons_self).2
    have ih := finalEvaluation_eq' sc rest (ao + s.nConstraints) (bo + 1)
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [show bo + 1 + rest.length = bo + (rest.length + 1) by omega] at ih
    have h2 := two_ne_zero_EF
    have hB : ((List.replicate (bo + (rest.length + 1)) (1 : EF)).drop bo).take 1 = [1] := by
      simp [List.drop_replicate, List.take_replicate]
    have hnp : (sc.drop (sc.length - s.logRows)).reverse = naturalPoint sc s.logRows := rfl
    have hy : (naturalPoint sc s.logRows).length = s.logRows := by
      rw [← hnp, List.length_reverse, List.length_drop]
      omega
    have hpow : (2 : EF)⁻¹ ^ s.logRows * (2 : EF) ^ s.logRows = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ h2, one_pow]
    rw [finalEvaluation]
    simp only [htrue]
    rw [ih]
    simp only [consTables, balTables, List.map_cons, summand, List.length_cons,
      Section.consTable_constraints, Section.balTable_constraints, Section.consTable_name,
      Section.balTable_name, Section.consTable_nConstraints, Section.balTable_nConstraints,
      flatAt_balTable, nextAt_balTable, hnp]
    rw [hB, lastN_halves hle, eqPoly_half _ _ hy, dotProduct_one]
    linear_combination (Verifier.prod (sc.take (sc.length - s.logRows)) * weight
      * (s.relation (flatAt (tw s.name) (s.consTable gamma) (naturalPoint sc s.logRows))
        (nextAt (tw s.name) (s.consTable gamma) (naturalPoint sc s.logRows)) gamma betaEq).2)
      * (-hpow)

/-- **`finalEvaluation` is the summand at the sumcheck's point**, the evaluations read being the
witness's. -/
theorem finalEvaluation_eq (sc : List EF) (l : List (Section × List EF))
    (h : ∀ x ∈ l, x.1.logRows ≤ sc.length
      ∧ x.1.TrueAt (tw x.1.name) gamma x.2 (naturalPoint sc x.1.logRows)) :
    finalEvaluation gamma betaEq eqPoint A weight sc l 0
      = groupedSummand tw gamma betaEq eqPoint A weight sc.length l sc := by
  rw [finalEvaluation_eq' tw gamma betaEq eqPoint A weight sc l 0 0 h, Nat.zero_add]
  rfl

end ZkLeanVM.Terminal
