module
public import ZkGuest.ReaderFields
public import ZkLeanVM.Logup.Claims
public import ZkGuest.MaskedInput
public import ZkLeanVM.PiopZk
public import ZkGuest.ReaderBytecode
public import ZkGuest.ChallengeRun
public import ZkLeanVM.Whir.Sums
public import ZkGuest.MaskedTop
public import ZkGuest.ReaderMaskedPads
public import ZkLeanVM.Local
public import ZkGuest.ReaderTables

@[expose] public section

/-! The two leading table entries are the precompile pair. Remaining entries follow the first use of each column, independent of the table height. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedInput (execSlots extSlots permSlots)

def point (m : Memory) (fp : F) := efs m (cell m (fp + 9542)) 24

variable {m : Memory} {fp : F}

end ZkGuest.Reader.Masked
