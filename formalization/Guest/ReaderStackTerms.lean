module
public import Guest.ReaderWhirStart
public import Guest.ReaderFactors

@[expose] public section

/-! The six global weights precede the three tables in the first combination. -/

namespace Guest.Reader

open LeanVMStatement LeanVMStatement.Verifier LeanVM LeanVM.Guest

variable {m : Memory} {fp : F} {opened : F → Prop}

def execIndices := 0 :: List.range' 2 18
def extIndices := [6, 7] ++ List.range' 13 16
def permIndices := [1, 2, 7, 8] ++ List.range' 10 16 ++ List.range' 94 16

end Guest.Reader
