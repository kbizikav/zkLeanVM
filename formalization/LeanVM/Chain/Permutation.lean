module

public import LeanVM.Fs.Experiment

@[expose] public section

/-!
# The fixed Poseidon on sixteen cells, as edges

A traced prover's record is a list of input-output edges of the fixed
`Poseidon.permute` (`Fixed`).
-/

namespace LeanVM.Chain

open LeanVMStatement LeanVMStatement.Poseidon LeanVMStatement.Rpm

namespace Permutation

theorem length (xs : List F) : (permute xs).length = 16 := by
  rw [permute, show (List.range 4).map (· + 24) = [24, 25, 26, 27] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, fullRound, mds, List.length_map, List.length_range]

end Permutation

open LeanVM.Fs
def permuteState (x : PoseidonState) : PoseidonState :=
  ⟨(Poseidon.permute x.toList).toArray, by simp [Permutation.length]⟩

@[simp] theorem permuteState_eq (x : PoseidonState) :
    (permuteState x).toList = Poseidon.permute x.toList := by
  simp [permuteState]

def Fixed (E : Edges) : Prop :=
  ∀ e ∈ E, e.2.toList = Poseidon.permute e.1.toList

end LeanVM.Chain
