module

public import ZkSolidity.Grouped
public import ZkSolidity.AirProof
import ZkLeanVM.Terminal.Degree
import ZkLeanVM.Layout

@[expose] public section

namespace ZkSolidity.Grouped

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

private theorem integer_aux (point : List EF) (acc : EF) :
    point.foldl (fun v x => v + v + x) acc =
      acc * EF.ofBase (natToF (2 ^ point.length)) + mleOfIndex point := by
  induction point generalizing acc with
  | nil =>
    change acc = acc * 1 + 0
    simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, ZkLeanVM.mleOfIndex_cons, List.length_cons, pow_succ,
      Nat.mul_two, ZkLeanVM.ofBase_natToF_add]
    ring

theorem integer_eq (point : List EF) : integer point = mleOfIndex point := by
  rw [integer, integer_aux, zero_mul, zero_add]

theorem columns_eq (s : Section) (row point : List EF) :
    columns s row point = s.expand row point := by
  unfold columns Section.expand
  cases s.table with
  | none => simp only [integer_eq]
  | some _ => rfl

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

theorem inverse_eq (s : Section) (flat shift : List EF) (c : Challenges) :
    inverseCheck s flat (s.fractions flat shift c.gamma c.betaEq) =
      s.group flat shift c.gamma c.betaEq := by
  funext g
  rw [inverseCheck, aggregate_eq, helper_eq]
  rfl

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
    (row point : List EF) {c : Challenges} (size : c.betaEq.length = 16) :
    checks s row point c = s.relation (s.expand row point).1 (s.expand row point).2
      c.gamma c.betaEq := by
  simp only [checks, air_eq h size, columns_eq, inverse_eq, Section.relation, sum, List.foldl_map]
  cases s.table <;> rfl

private theorem section_degree {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1) : s.Deg := by
  intro t ht
  apply tables_deg
  obtain ⟨i, hi, off, rfl⟩ := Dimensions.member h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
    simp [Dimensions.entry, Dimensions.table] at ht <;> subst t <;> simp [tables]

theorem checks_length {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1)
    (row point : List EF) {c : Challenges} (size : c.betaEq.length = 16) :
    (checks s row point c).1.length = s.nConstraints := by
  rw [checks_eq h _ _ size]
  exact (consTable_airDeg s c.gamma (section_degree h)).length _ _ _

end ZkSolidity.Grouped
