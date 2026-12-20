module
public import Guest.ReaderFields
public import LeanVM.Logup.Claims
public import Guest.MaskedInput
public import LeanVM.PiopZk
public import Guest.ReaderBytecode
public import Guest.ChallengeRun
public import LeanVM.Whir.Sums
public import Guest.MaskedTop
public import Guest.ReaderMaskedPads
public import LeanVM.Local
public import Guest.ReaderTables

@[expose] public section

/-! The two leading table entries are the precompile pair. Remaining entries follow the first use of each column, independent of the table height. -/

namespace Guest.Reader.Masked

open LeanVMStatement LeanVMStatement.Verifier LeanVM LeanVM.Guest

open MaskedInput (execSlots extSlots permSlots)

def point (m : Memory) (fp : F) := efs m (cell m (fp + 9542)) 24

variable {m : Memory} {fp : F}

end Guest.Reader.Masked
