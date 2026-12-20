module

public import ZkGuest.MaskedLayer
public import ZkLeanVM.Pads
public import ZkGuest.ReaderGkrStep
public import ZkGuest.MaskedSum
public import ZkGuest.ReaderPrefix
public import ZkGuest.ChallengeRun

@[expose] public section

/-! The mask polynomial uses consecutive rows of degree plus one pads. Its cube sum uses the two endpoints of each row. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def pad (m : Memory) (a : F) (i : ℕ) := ef m (a + natToF (5 * i))

open MaskedLayer (atPad)

variable {m : Memory} {a p : F}

end ZkGuest.Reader.Masked
