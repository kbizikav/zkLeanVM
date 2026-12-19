module

public import ZkSolidity.LookupProof
import ZkLeanVM.Terminal.Degree

@[expose] public section

namespace ZkSolidity.Grouped

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

theorem aggregate_eq (fractions : List (EF × EF)) :
    aggregate fractions = combineFractions fractions := by
  have h : merge = fun acc f => (acc.1 * f.2 + f.1 * acc.2, acc.2 * f.2) := by
    funext acc f
    rw [merge]
    split
    · rename_i he
      simp [beq_iff_eq.mp he]
    · rfl
  cases fractions with
  | nil => rfl
  | cons x xs => simp [aggregate, h, combineFractions]

private theorem extension_fold (xs : List EF) :
    xs.foldr (fun c a => c + extensionGenerator * a) 0 =
      evalUnivariate xs extensionGenerator := by
  unfold evalUnivariate
  congr 1
  funext x y
  ring

theorem helper_eq (flat : List EF) (start : Nat) :
    helper flat start = dotProduct basis ((flat.drop start).take 5) := by
  rw [helper, extension_fold, show basis = powers extensionGenerator 5 by decide +kernel,
    ZkLeanVM.dotProduct_powers _ _ _ (List.length_take_le _ _)]

theorem inverse_eq {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1) (row point : List EF)
    (len : row.length = Dimensions.claimCount s.kind) (c : Challenges) :
    let flat := (s.expand row point).1
    let shift := (s.expand row point).2
    inverseCheck s (columns s row).1 (s.fractions flat shift c.gamma c.betaEq) =
      s.group flat shift c.gamma c.betaEq := by
  funext g
  rw [inverseCheck, aggregate_eq, helper_eq, Lookup.helper_eq h _ point len]
  rfl

private theorem columns_eq {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1)
    {t : Table} (ht : s.table = some t) (row point : List EF) :
    columns s row = s.expand row point := by
  obtain ⟨i, hi, off, rfl⟩ := Dimensions.member h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · contradiction
  · contradiction
  all_goals rfl

attribute [local irreducible] Air.execution Air.extension Air.poseidon executionConstraints
  extensionConstraints poseidonConstraints in
private theorem air_eq {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1)
    {beta : List EF} (size : beta.length = 16) (flat shift : List EF) :
    Air.evaluate s.kind (flat.take (Dimensions.columns (s.kind - 2))) shift beta =
      match s.table with
      | none => []
      | some t => t.constraints (flat.take t.nColumns) shift beta := by
  obtain ⟨i, hi, off, rfl⟩ := Dimensions.member h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
    simp [Dimensions.entry, Dimensions.table, Dimensions.columns, Air.evaluate, executionTable,
      extensionTable, poseidonTable, Air.execution_eq size, Air.extension_eq size]
  exact Air.poseidon_eq size _ _

theorem checks_eq {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1)
    (row point : List EF) {c : Challenges} (size : c.betaEq.length = 16)
    (len : row.length = Dimensions.claimCount s.kind) :
    checks s row point c = s.relation (s.expand row point).1 (s.expand row point).2
      c.gamma c.betaEq := by
  simp only [checks, air_eq h size, (Dimensions.counts h).2.1, Section.relation, sum, List.foldl_map]
  erw [Lookup.fractions_eq h row point c.gamma size len, inverse_eq h row point len c]
  cases ht : s.table with
  | none => rfl
  | some t => rw [columns_eq h ht _ point]

private theorem section_degree {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1) : s.Deg := by
  intro t ht
  apply tables_deg
  obtain ⟨i, hi, off, rfl⟩ := Dimensions.member h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
    simp [Dimensions.entry, Dimensions.table] at ht <;> subst t <;> simp [tables]

theorem checks_length {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1)
    (row point : List EF) {c : Challenges} (size : c.betaEq.length = 16)
    (len : row.length = Dimensions.claimCount s.kind) :
    (checks s row point c).1.length = s.nConstraints := by
  rw [checks_eq h _ _ size len]
  exact (consTable_airDeg s c.gamma (section_degree h)).length _ _ _

end ZkSolidity.Grouped
