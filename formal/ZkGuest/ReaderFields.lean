module

public import ZkLeanVM.Tables
public import ZkGuest.ReaderBytecode
public import ZkGuest.ChallengeRun
public import ZkGuest.Recursion
public import ZkGuest.ReaderTables
public import ZkGuest.Receipt

@[expose] public section

/-! The returned LogUp claims identify each frame value, including the repeated address columns. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def fieldAt (m : Memory) (fp : F) (slot : ℕ) := ef m (cell m (fp + natToF slot))

end ZkGuest.Reader
