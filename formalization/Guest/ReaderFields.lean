module

public import LeanVM.Tables
public import Guest.ReaderBytecode
public import Guest.ChallengeRun
public import Guest.Recursion
public import Guest.ReaderTables
public import Guest.Receipt

@[expose] public section

/-! The returned LogUp claims identify each frame value, including the repeated address columns. -/

namespace Guest.Reader

open LeanVMStatement LeanVMStatement.Verifier LeanVM LeanVM.Guest

variable {m : Memory} {fp : F}

def fieldAt (m : Memory) (fp : F) (slot : ℕ) := ef m (cell m (fp + natToF slot))

end Guest.Reader
