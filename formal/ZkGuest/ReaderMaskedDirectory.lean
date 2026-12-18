module

public import ZkGuest.ReaderMaskedHeaders
public import ZkGuest.ReaderItems

@[expose] public section

/-! Execution is followed by extension and permutation. The block selector advances once per interaction, while the pad counter advances only on a column's first use. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedInput (execSlots extSlots permSlots)

def pairs (address base count : ℕ) : List RowSpec :=
  (List.range' 0 count).map fun i => (1, i, [address, base + i])

def execRows : List RowSpec :=
  [(2, 0, [9866, 9867, 9868, 9869, 9870, 9871, 9872, 9873, 9874, 9875, 9876, 9877, 9858]),
   (1, 0, [9860, 9863]), (1, 0, [9861, 9864]), (1, 0, [9862, 9865])]

def extRows := pairs 9974 9982 5 ++ pairs 9975 9987 5 ++ pairs 9981 9992 5

def permRows :=
  pairs 10085 10088 4 ++ pairs 10086 10092 4 ++ pairs 10079 10096 8 ++ pairs 10080 10172 16

def execEnd (m : Memory) (fp : F) :=
  partialAt m fp 11013 (ef m (fp + 11049)) 11082 11098

def extEnd (m : Memory) (fp : F) :=
  partialAt m fp 12468 (ef m (fp + 12507)) 12540 12556

def permEnd (m : Memory) (fp : F) :=
  partialAt m fp 15521 (ef m (fp + 15559)) 15593 15609

def TableData (m : Memory) (fp : F) (s : Section) (tab : Table) (base : ℕ)
    (slots : List ℕ) (rows : List RowSpec) (stop : F) (final : Partial) : Prop :=
  Head m fp s ∧ Assigned m fp s.next stop (slots.drop 2) ((tableKeys tab).map (base + ·)) ∧
  Rows m fp s.height s.block s.initial final rows

def ExecData (m : Memory) (fp : F) :=
  TableData m fp (execution m fp) executionTable 9858 execSlots execRows
    (cell m (fp + 11023)) (execEnd m fp)

def ExtData (m : Memory) (fp : F) :=
  TableData m fp (extension m fp) extensionTable 9968 extSlots extRows
    (cell m (fp + 12473)) (extEnd m fp)

def PermData (m : Memory) (fp : F) :=
  TableData m fp (permutation m fp) poseidonTable 10078 permSlots permRows
    (cell m (fp + 15432) + 1) (permEnd m fp)

structure Blocks (m : Memory) (fp : F) : Prop where
  memory : MemoryBlock m fp
  code : CodeBlock m fp
  exec : ExecData m fp
  ext : ExtData m fp
  perm : PermData m fp

end ZkGuest.Reader.Masked
