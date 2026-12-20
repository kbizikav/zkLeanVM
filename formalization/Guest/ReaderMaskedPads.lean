module

public import Guest.MaskedLayer
public import LeanVM.Pads
public import Guest.ReaderGkrStep
public import Guest.MaskedSum
public import Guest.ReaderPrefix
public import Guest.ChallengeRun

@[expose] public section

/-! The mask polynomial uses consecutive rows of degree plus one pads. Its cube sum uses the two endpoints of each row. -/

namespace Guest.Reader.Masked

open LeanVMStatement LeanVMStatement.Verifier LeanVM LeanVM.Guest

def pad (m : Memory) (a : F) (i : ℕ) := ef m (a + natToF (5 * i))

open MaskedLayer (atPad)

variable {m : Memory} {a p : F}

end Guest.Reader.Masked
