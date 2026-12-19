module

public import ZkSolidity.Mds
import ZkLeanVM.Tables
import ZkLeanVM.Vm.Trace

@[expose] public section

namespace ZkSolidity.Mds

open ZkStatement ZkStatement.Verifier ZkLeanVM

private def entry (i j : Nat) : Nat := Poseidon.mdsColumn[(i + 16 - j) % 16]!

private def dot {R : Type} [Semiring R] (x : Nat → R) (i : Nat) :=
  ((List.range 16).map fun j => (entry i j : R) * x j).sum

private theorem bias : p273 = 273 * p48 := by decide +kernel

set_option maxHeartbeats 9000000 in
/-- The scratch layout pairs lanes eight positions apart. The two biases cancel
before the shift, even when an intermediate 256-bit subtraction wraps. -/
private theorem doubled (x : Nat → Word) {i : Nat} (hi : i < 16) : raw x i = 2 * dot x i := by
  unfold raw pair dot
  rw [bias]
  interval_cases i <;>
  simp [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by rfl,
    entry, Poseidon.mdsColumn, -BitVec.ofNat_eq_ofNat] <;>
  simp only [← BitVec.natCast_eq_ofNat, Nat.cast_ofNat] <;>
  ring

private theorem bounded (i : Nat) (x : Nat → F) :
    dot (fun j => (x j).val) i < 2^42 := by
  have limit : ∀ k : Fin 16, Poseidon.mdsColumn[k.val]! ≤ 101 := by decide +kernel
  unfold dot
  refine lt_of_le_of_lt (b := ((List.range 16).map fun _ => 101 * P).sum)
    (List.sum_le_sum fun j _ => Nat.mul_le_mul (limit ⟨(i+16-j)%16, Nat.mod_lt _ (by decide)⟩)
      (x j).isLt.le) ?_
  decide +kernel

private theorem gather_lanes {a b c d e : Nat} (ha : a < 2^42) (hb : b < 2^42)
    (hc : c < 2^42) (hd : d < 2^42) (he : e < 2^42) :
    gather (BitVec.ofNat 256 (2 * lanes a b c d e)) =
      ⟨natToF a, natToF b, natToF c, natToF d, natToF e⟩ := by
  have hw : 2 * lanes a b c d e < 2^256 := by unfold lanes; omega
  rw [gather, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mul_div_cancel_left _ (by decide)]
  unfold lanes
  congr 2 <;> omega

private theorem dot_lanes (x : Nat → EF) (i : Nat) :
    2 * dot (fun j => scatter (x j)) i =
      BitVec.ofNat 256 (2 * lanes
        (dot (fun j => (x j).c0.val) i) (dot (fun j => (x j).c1.val) i)
        (dot (fun j => (x j).c2.val) i) (dot (fun j => (x j).c3.val) i)
        (dot (fun j => (x j).c4.val) i)) := by
  change (2 : Word) * dot (fun j => scatter (x j)) i = (↑(2 * lanes _ _ _ _ _ : Nat) : Word)
  unfold dot scatter lanes
  simp only [← BitVec.natCast_eq_ofNat, Nat.cast_id, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
    Nat.cast_pow, Nat.cast_list_sum, List.map_map, Function.comp_def, mul_add, ← mul_assoc,
    List.sum_map_add, List.sum_map_mul_right]

private theorem scaled (n : Nat) (x : EF) : const n * x =
    ⟨↑(n*x.c0.val), ↑(n*x.c1.val), ↑(n*x.c2.val), ↑(n*x.c3.val), ↑(n*x.c4.val)⟩ := by
  have val (a : F) : (↑a.val : F) = a := by
    rw [← natToF_eq]
    exact Fin.ext (Nat.mod_eq_of_lt a.isLt)
  simp only [Vm.const_eq, Nat.cast_mul, val]
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul]; rfl
  | succ n ih => simp only [Nat.cast_succ, add_mul, one_mul, ih]; rfl

private theorem reduced (x : Nat → EF) (i : Nat) (xs : List Nat) :
    let column := fun c : EF → F => natToF ((xs.map fun j => entry i j * (c (x j)).val).sum)
    EF.mk (column EF.c0) (column EF.c1) (column EF.c2) (column EF.c3) (column EF.c4) =
      (xs.map fun j => const (entry i j) * x j).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, natToF_eq, Nat.cast_zero]; rfl
  | cons j xs ih =>
    simp only [List.map_cons, List.sum_cons, natToF_eq, Nat.cast_add] at ih ⊢
    rw [← ih, scaled]
    rfl

theorem mix_eq (s : List EF) : mix s = PoseidonAir.mds s := by
  rw [mix, PoseidonAir.mds]
  apply List.map_congr_left
  intro i hi
  let x := fun j => s.getD j 0
  rw [doubled _ (List.mem_range.mp hi), dot_lanes,
    gather_lanes (bounded i (fun j => (x j).c0)) (bounded i (fun j => (x j).c1))
      (bounded i (fun j => (x j).c2)) (bounded i (fun j => (x j).c3))
      (bounded i (fun j => (x j).c4)), sum_eq]
  exact reduced x i (List.range 16)

theorem round_eq (s : List EF) (r : Fin 8) :
    round s r = PoseidonAir.fullRound s (Air.Constants.roundNumber r) := by
  rw [round, mix_eq, PoseidonAir.fullRound]
  apply congrArg PoseidonAir.mds
  apply List.map_congr_left
  intro i h
  rw [Air.Constants.round_eq r ⟨i, List.mem_range.mp h⟩]

end ZkSolidity.Mds
