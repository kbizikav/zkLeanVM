module

public import ZkGuest.ReaderTailPadding
public import ZkGuest.ReaderTotals

@[expose] public section

/-! A successful unmasked call has checked both of the host verifier's LogUp equations. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup

variable {m : Memory} {fp : F} {program : Program}

theorem lift_layout : layout 19 17 liftTables =
    (4734976, [("execution", 786432), ("extension", 2097152), ("poseidon", 4194304)]) := by
  rw [layout, lift_order]
  rfl

def padding (m : Memory) (fp : F) : EF × EF :=
  (0, mleOfZerosThenOnes 4734976 (busClaims m fp).2.1)

theorem final_tally (p14 : Rec14.Post Poseidon.permute m fp) (one : ef m 32 = 1) :
    (busClaims m fp).2.2 = tally m fp 4576 4610 + padding m fp := by
  obtain ⟨prev, _, a, b, c, h, out, loc, sum, numerator, denominator, _⟩ := afterFacts p14 42
  have value := layout_value a b c h
  rw [out] at value
  rw [(afterFacts p14 32).1, one, mul_one] at numerator
  rw [loc, sum, prev, value, one, mul_one] at denominator
  refine Prod.ext ?_ denominator
  change ef m (cell m (fp + 74)) = ef m (fp + 4576) + 0
  rw [add_zero, numerator]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 450000 in
theorem reported_eq :
    (reported m fp program).2 = leading m fp program + execSum m fp + extSum m fp +
      permSum m fp + padding m fp := by
  unfold execSum extSum permSum sectionSum
  rw [← execution_entries, ← extension_entries, ← poseidon_entries,
    subtotal_eq, subtotal_eq, subtotal_eq]
  simp only [reported, lift_layout]
  simp only [claimsNum, claimsDen, columnsAt, liftTables, tables,
    List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, tablesNum, tablesDen,
    leading, precompile, padding, Prod.mk_add_mk, LinearSem.id, byColumn,
    add_zero, zero_add, mul_one, add_assoc]
  rfl

theorem compared {opened : F → Prop} (post : Rec.Spec Poseidon.permute m opened fp)
    (zero : ef m 8 = 0) (one : ef m 32 = 1) (code : FingerprintAt m fp program) :
    (reported m fp program).2 = (busClaims m fp).2.2 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, _⟩ := post
  have w := weights one p1 p2
  rw [reported_eq, final_tally p14 one, perm_sum w p6 p7 p8 p9 p10 p11 p12 p13 p14,
    ext_sum w p3 p4 p5 p6, exec_sum w p2 p3, initial_tally p1 p2 zero w code]

end ZkGuest.Reader
