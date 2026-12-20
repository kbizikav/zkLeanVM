module
public import ZkGuest.ReaderWhirStart
public import ZkGuest.ReaderFactors

@[expose] public section

/-! The six global weights precede the three tables in the first combination. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {opened : F → Prop}

def execIndices := 0 :: List.range' 2 18
def extIndices := [6, 7] ++ List.range' 13 16
def permIndices := [1, 2, 7, 8] ++ List.range' 10 16 ++ List.range' 94 16

end ZkGuest.Reader
