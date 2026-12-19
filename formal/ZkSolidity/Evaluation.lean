module

public import ZkSolidity.Checks
import ZkSolidity.SumcheckProof
import ZkLeanVM.Terminal.Batch

@[expose] public section

namespace ZkSolidity.Grouped

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal
open ZkLeanVM (EF_pow_eq dotProduct_powers)

/-- Horner from the local constant coefficient, scaled by the incoming power,
uses precisely the next slice of the global powers array. -/
private theorem scaled (alpha : EF) (cs : List EF) {off k n : Nat}
    (size : cs.length = k) (room : off + k ≤ n) :
    Polynomial.horner cs alpha * alpha.pow off =
      dotProduct (((powers alpha n).drop off).take k) cs := by
  have hs : ((powers alpha n).drop off).take k =
      (powers alpha k).map (alpha.pow off * ·) := by
    rw [powers, ← List.map_drop, List.range_eq_range', List.drop_range',
      Nat.mul_one, Nat.zero_add, List.range'_eq_map_range, ← List.map_take, ← List.map_take,
      List.take_range, Nat.min_eq_left (by omega), powers, List.map_map, List.map_map]
    apply List.map_congr_left
    intro i _
    simp [EF_pow_eq, pow_add]
  rw [hs, dotProduct_map_mul, dotProduct_powers _ _ _ (by omega), Polynomial.horner_eq, mul_comm]

private theorem padding_eq (point : List EF) {lead before : Nat} (h : before ≤ lead) :
    ((point.drop before).take (lead-before)).foldl (· * ·) (prod (point.take before)) =
      prod (point.take lead) := by
  rw [prod, prod, ← List.foldl_append, ← List.take_add, Nat.add_sub_of_le h]

private def count (rows : List Statements.Claim) (start : Nat) : Nat :=
  (rows.map Prod.fst |>.map Section.nConstraints).foldl (· + ·) start

private theorem count_le (rows : List Statements.Claim) (start : Nat) : start ≤ count rows start := by
  induction rows generalizing start with
  | nil => exact Nat.le_refl _
  | cons x rest ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih (start + x.1.nConstraints))

private theorem evaluateFrom_eq {c : Challenges} {point : List EF} {d : Dimensions}
    (size : c.betaEq.length = 16) {rows : List Statements.Claim} (members : ∀ a ∈ rows, a.1 ∈ d.helpers.1)
    (width : ∀ a ∈ rows, a.2.length = Dimensions.claimCount a.1.kind)
    {r : Running} {n off : Nat} (room : count rows off = n)
    (power : r.alphaPower = c.alpha.pow off) (pad : r.padding = prod (point.take r.padded))
    {v : EF} (run : evaluateFrom c point rows r = some v) :
    v = r.total + finalEvaluation c.gamma c.betaEq c.equality (powers c.alpha n)
      c.balance point rows off := by
  induction rows generalizing r off with
  | nil =>
    rw [evaluateFrom] at run
    cases run
    simp [finalEvaluation]
  | cons x rest ih =>
    obtain ⟨s, row⟩ := x
    have len : row.length = Dimensions.claimCount s.kind := width _ List.mem_cons_self
    have hcs : (checks s row (Statements.pointAt point s.logRows) c).1.length = s.nConstraints :=
      checks_length (members _ List.mem_cons_self) _ _ size len
    have span : count rest (off + s.nConstraints) = n := room
    have hroom : off + s.nConstraints ≤ n := span ▸ count_le rest _
    by_cases ok : s.logRows ≤ point.length ∧ r.padded ≤ point.length - s.logRows
    · have eq : c.alpha.pow off * c.alpha.pow (checks s row (Statements.pointAt point s.logRows) c).1.length =
          c.alpha.pow (off + s.nConstraints) := by simp [hcs, EF_pow_eq, pow_add]
      simp only [evaluateFrom, guard, ok, power, pad,
        padding_eq point ok.2, scaled c.alpha _ hcs hroom] at run
      have step := ih (fun a ha => members a (List.mem_cons_of_mem _ ha))
        (fun a ha => width a (List.mem_cons_of_mem _ ha)) span eq rfl run
      rw [finalEvaluation]
      simp only [checks_eq (members _ List.mem_cons_self) _ _ size len, add_assoc] at step
      exact step
    · simp [evaluateFrom, guard, ok] at run

theorem evaluate_eq {c : Challenges} {point : List EF} {d : Dimensions}
    (size : c.betaEq.length = 16) {rows : List (List EF)} (len : rows.length = d.helpers.1.length) {v : EF}
    (width : ∀ a ∈ d.helpers.1.zip rows, a.2.length = Dimensions.claimCount a.1.kind)
    (run : evaluate d rows c point = some v) :
    finalEvaluation c.gamma c.betaEq c.equality
      (powers c.alpha ((d.helpers.1.map Section.nConstraints).foldl (· + ·) 0))
      c.balance point (d.helpers.1.zip rows) 0 = v := by
  have h := evaluateFrom_eq (c := c) (point := point) (d := d) (rows := d.helpers.1.zip rows)
    size (fun _ hm => (List.of_mem_zip hm).1) width (r := {}) (off := 0) rfl (by simp [EF_pow_eq])
    rfl run
  simpa only [count, List.map_fst_zip (Nat.le_of_eq len.symm), zero_add] using h.symm

end ZkSolidity.Grouped
