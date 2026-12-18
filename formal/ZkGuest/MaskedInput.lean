module

public import ZkGuest.Receipt
public import ZkGuest.Chain

@[expose] public section

/-! The masked caller checks three zero cells after each five-cell evaluation. The slots follow transcript order, not column order. -/

namespace ZkGuest.MaskedInput

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {π : List F → List F} {m : Memory} {fs mid dst : F} {vs ws : List EF}

inductive Reads (π : List F → List F) (m : Memory) : F → F → List EF → Prop where
  | nil {s} : Reads π m s s []
  | cons {s t u a xs} (r : Receipt π m 1 s t a)
      (x : cell m (a + 5) = 0) (y : cell m (a + 6) = 0) (z : cell m (a + 7) = 0)
      (tail : Reads π m t u xs) : Reads π m s u (ef m a :: xs)

theorem Reads.append (left : Reads π m fs mid vs) (right : Reads π m mid dst ws) :
    Reads π m fs dst (vs ++ ws) := by
  induction left with
  | nil => exact right
  | cons r x y z _ ih => exact .cons r x y z (ih right)

def globalSlots : List ℕ :=
  [9552, 9558, 9764]

def execSlots : List ℕ :=
  [10524, 10551, 10578, 10583, 10588, 10593, 10598, 10603, 10608, 10613,
   10618, 10623, 10628, 10633, 10638, 10834, 10839, 10925, 10930, 11016,
   11021]

def extSlots : List ℕ :=
  [11110, 11137, 11164, 11169, 11255, 11349, 11443, 11537, 11631, 11636,
   11722, 11816, 11910, 12004, 12098, 12103, 12189, 12283, 12377, 12471]

def permSlots : List ℕ :=
  [12568, 12595, 12622, 12627, 12713, 12807, 12901, 12995, 13000, 13086,
   13180, 13274, 13368, 13373, 13459, 13553, 13647, 13741, 13835, 13929,
   14023, 14117, 14122, 14208, 14302, 14396, 14490, 14584, 14678, 14772,
   14866, 14960, 15054, 15148, 15242, 15336, 15430, 15524]

def slots := globalSlots ++ execSlots ++ extSlots ++ permSlots

def values (m : Memory) (fp : F) (indices : List ℕ) : List EF :=
  indices.map fun i => ef m (cell m (fp + natToF i))

def Post (π : List F → List F) (m : Memory) (start stop : ℕ) (indices : List ℕ) (fp : F) :=
  Reads π m (cell m (fp + natToF start)) (cell m (fp + natToF stop)) (values m fp indices)

def All (π : List F → List F) (m : Memory) (fp : F) := Post π m 9540 15523 slots fp

end ZkGuest.MaskedInput
