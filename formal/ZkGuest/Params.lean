module

public import ZkLeanVM.Guest.Logic
public import ZkGuest.Chain

@[expose] public section

/-!
# The opening's parameters

`get_num_queries`, `get_query_grinding_bits`, `get_num_oods` and `get_folding_grinding`
(whir.py): a round's parameters, lists the program has by rate and count of variables
(`tools/gen_guest.py`, `params`).
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

/-- **A list in the memory**: its elements from `p` on. -/
def Listed (m : Memory) (L : List ℕ) (p : F) : Prop :=
  ∀ i, (h : i < L.length) → cell m (p + natToF i) = natToF L[i]

end ZkGuest
