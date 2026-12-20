module

public import ZkLeanVM.Stacked
public import ZkGuest.ReaderTailPadding
public import ZkGuest.ReaderItems

@[expose] public section

/-! The public memory evaluation and the first WHIR batch challenge come from the same frame as LogUp and AIR. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {x : List F}

def whirGamma (m : Memory) (fp : F) := fieldAt m fp 4841

theorem base_dot (a b : F) (n : ℕ) :
    dotSum m true a b n = Verifier.dotProduct (efs m b n) ((cells m a n).map EF.ofBase) := by
  rw [dotSum, Verifier.dotProduct, Verifier.sum, efs, cells, List.map_map, List.zipWith_map,
    List.zipWith_self, ← List.sum_eq_foldl]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  simp only [ExtensionOp.term, extA, Nat.zero_add, ite_true, Function.comp_apply]
  rw [mul_comm]

theorem ood_count (p1 : Rec1.Post Poseidon.permute m fp) : cell m (fp + 39) = 1 := by
  obtain ⟨ls, ptr, v, _⟩ := afterFacts p1 31
  have one := ls 0 (by decide)
  rw [ptr, natToF_zero, add_zero, v] at one
  exact one

def batchDraw : VerifierM Id EF := do
  Verifier.duplex Poseidon.permute
  sampleEF Poseidon.permute

theorem whir_powers (p1 : Rec1.Post Poseidon.permute m fp)
    (p17 : Rec17.Post Poseidon.permute m fp) :
    efs m (cell m (fp + 4851)) 254 = powers (whirGamma m fp) 254 := by
  obtain ⟨len, _, _, _, _, _, _, _, _, _, k, _, bound, count, vals⟩ := afterFacts p17 8
  rw [len, ood_count p1] at count
  have n : k = 254 := natToF_inj (by unfold P; omega) (by decide) count.symm
  subst k
  refine List.map_congr_left fun i hi => ?_
  exact (vals i (List.mem_range.mp hi)).trans (EF_pow_eq _ _).symm

end ZkGuest.Reader
