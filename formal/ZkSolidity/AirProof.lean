module

public import ZkSolidity.Air
import ZkSolidity.MdsProof
import ZkLeanVM.Tables
import ZkLeanVM.Vm.Trace

@[expose] public section

namespace ZkSolidity.Air

open ZkStatement ZkStatement.Verifier
open ZkLeanVM.Vm (const_eq)

theorem last_beta : ∀ {b : List EF}, b.length = 16 → b.getLastD 0 = b.getD 15 0
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

variable {b : List EF}

theorem bus_eq (size : b.length = 16) (m d x y z : EF) :
    busColumns m d [x,y,z] b = [m, bus b d x y z] := by
  rw [ZkLeanVM.busColumns_eq, last_beta size, add_zero, ← add_assoc]
  rfl

theorem execution_eq (size : b.length = 16) (f s : List EF) :
    execution f s b = executionConstraints f s b := by
  have two (x : EF) : twice x = x * const 2 := by rw [twice, const_eq]; ring
  have inv : 1065353217 = (P+1)/2 := by decide
  simp only [execution, executionConstraints, bus_eq size, two, inv]
  rfl

private theorem domain_extension (a b c d e : EF) :
    twice (twice (twice (twice (twice (twice a + b) + c) + d) + e)) =
    e * const 4 + d * const 8 + c * const 16 + b * const 32 + a * const 64 := by
  simp only [twice, const_eq]
  ring

attribute [local irreducible] quinticMul in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem extension_eq (size : b.length = 16) (f s : List EF) :
    extension f s b = extensionConstraints f s b := by
  have five (x : EF) : twice (twice x) + x = x * const 5 := by
    simp only [twice, const_eq]
    ring
  simp only [extension, extensionConstraints, bus_eq size, domain_extension, five]
  simp only [twice,
    show List.range 5 = [0,1,2,3,4] by rfl, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, List.cons_append, List.nil_append, Nat.reduceAdd, ↓reduceIte, add_zero, Nat.succ_ne_zero]

theorem poseidon_header_eq (size : b.length = 16) (f : List EF) :
    poseidonHeader f b =
      busColumns (f.getD 0 0)
        (const 3 + f.getD 9 0 * const 2 + f.getD 4 0 * const 4 + f.getD 5 0 * const 8
          + f.getD 5 0 * f.getD 6 0 * const 16)
        [f.getD 8 0 - (1 - f.getD 5 0) * const 4, f.getD 1 0, f.getD 2 0] b ++
      [f.getD 0 0, f.getD 3 0, f.getD 4 0, f.getD 5 0, f.getD 9 0].map (fun x => x * (1 - x)) ++
      [f.getD 9 0 * f.getD 3 0, f.getD 4 0 * f.getD 3 0,
       (1 - f.getD 9 0) * (1 - f.getD 4 0) * (1 - f.getD 3 0),
       f.getD 5 0 * (f.getD 6 0 - f.getD 7 0),
       (1 - f.getD 5 0) * (f.getD 8 0 - (1 - f.getD 5 0) * const 4 - f.getD 7 0)] := by
  have four (x : EF) : twice (twice x) = x * const 4 := by simp only [twice, const_eq]; ring
  have domain (a b c d : EF) :
      twice (twice (twice (twice (a*b) + a) + c) + d) + const 3 =
        const 3 + d * const 2 + c * const 4 + a * const 8 + a*b * const 16 := by
    simp only [twice, const_eq]
    ring
  simp only [poseidonHeader, bus_eq size, domain, four]
  rfl

private theorem two_round_pairs {β : Type} (init : β) (f : Nat → β → β) :
    (forIn (m := Id) [0:2] init fun r s => pure (ForInStep.yield (f r s))) = f 1 (f 0 init) := by
  exact (ZkLeanVM.forIn_range_eq [0:2] init f).trans (by rfl)

theorem poseidon_eq (size : b.length = 16) (f s : List EF) :
    poseidon f b = poseidonConstraints f s b := by
  unfold poseidon
  rw [poseidon_header_eq size]
  unfold poseidonConstraints
  simp only [two_round_pairs, Mds.round_eq, Constants.first_eq, Constants.matrix_eq,
    Constants.scalars_eq, Constants.row_eq, Constants.tail_eq]
  rfl

end ZkSolidity.Air
