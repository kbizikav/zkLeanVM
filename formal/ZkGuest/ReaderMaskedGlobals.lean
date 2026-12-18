module

public import ZkGuest.ReaderMaskedInitial

@[expose] public section

/-! The memory and padded bytecode blocks before the first precompile selector. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup ZkLeanVM.Chain

def memoryPart (m : Memory) (fp : F) (t : EF) : EF × EF :=
  let w := prefAt (point m fp) 24 0 20
  (0 + (0 - w) * sample m fp t 1274 9552,
   0 + w * (gammaAt m true fp - memoryValue m fp (sample m fp t 1275 9558)))

def codePart (m : Memory) (fp : F) (p : Program) (t : EF) : EF × EF :=
  let r := point m fp
  let beta := betaAt m true fp
  let w := prefAt r 24 (2 ^ 20) 17
  ((0 - w) * sample m fp t 1276 9764,
   (w * (gammaAt m true fp - bytecodeFp (evalEq beta) r beta p.bytecode 17)
      + prefAt r 24 (2 ^ 20) 19 * mleOfZerosThenOnes (2 ^ 17) (lastN r 19)) * 1)

structure MemoryBlock (m : Memory) (fp : F) : Prop where
  gamma : ef m (fp + 113) = gammaAt m true fp
  beta : efs m (cell m (fp + 9539)) 16 = evalEq (betaAt m true fp)
  zero : ef m (cell m (fp + 28)) = 0
  constants : cell m (fp + 9084) = fp + 9085
  masks : cell m (fp + 9300) = fp + 9301
  memoryPoint : cell m (fp + 9584) = cell m (fp + 9542) + 20
  accMask : fieldAt m fp 9554 = pad m (cell m (fp + 123)) 1274
  evalMask : fieldAt m fp 9560 = pad m (cell m (fp + 123)) 1275
  count : cell m (fp + 9561) = 1276
  total : ∀ (_ : Weights m fp) (t : EF), tally m fp t 9567 9578 9595 9612 = memoryPart m fp t

structure CodeBlock (m : Memory) (fp : F) : Prop where
  betaEnd : cell m (fp + 9796) = cell m (fp + 9539) + 75
  prefixPoint : cell m (fp + 9831) = cell m (fp + 9542) + 25
  codePoint : cell m (fp + 9621) = cell m (fp + 9542) + 35
  mask : cell m (fp + 9561) = 1276 → fieldAt m fp 9766 = pad m (cell m (fp + 123)) 1276
  step : cell m (fp + 9561) = 1276 → cell m (fp + 9767) = 1277
  total : ∀ (_ : Weights m fp) (p : Program), trueOf p (readerClaim m fp) →
    cell m (fp + 9561) = 1276 → ∀ t,
    tally m fp t 9773 9783 9838 9612 = tally m fp t 9567 9578 9595 9612 + codePart m fp p t

abbrev StartMemory.Post (π : List F → List F) (m : Memory) (start stop : ℕ)
    (slots : List ℕ) (fp : F) :=
  Masked.Post π m fp ∧ Draws π m true fp ∧ Link π m fp ∧
    MaskedInput.Post π m start stop slots fp ∧ MemoryBlock m fp

abbrev StartCode.Post (π : List F → List F) (m : Memory) (start stop : ℕ)
    (slots : List ℕ) (fp : F) :=
  MaskedInput.Post π m start stop slots fp ∧ CodeBlock m fp

variable {m : Memory} {fp : F}

theorem memory_block (w : Weights m fp)
    (sel : ef m (cell m (fp + 9548)) = prefAt (point m fp) 24 0 20)
    (hash : ef m (cell m (fp + 9588)) = memoryValue m fp (fieldAt m fp 9558))
    (nc : (0 : EF) = ef m (cell m (fp + 9548)) * fieldAt m fp 9552 + ef m (fp + 9567))
    (nw : (0 : EF) = ef m (cell m (fp + 9548)) * pad m (cell m (fp + 123)) 1274 + ef m (fp + 9578))
    (dc : ef m (fp + 9595) = ef m (cell m (fp + 9548)) *
      (ef m (fp + 113) - ef m (cell m (fp + 9588))))
    (dw : (0 : EF) = ef m (cell m (fp + 9548)) *
      (pad m (cell m (fp + 123)) 1275 * ef m (cell m (fp + 9539) + 5)) + ef m (fp + 9612))
    (t : EF) : tally m fp t 9567 9578 9595 9612 = memoryPart m fp t := by
  rw [sel] at nc nw dw
  rw [sel, w.gamma, hash] at dc
  have subN := (sub_eq_of_eq_add' nc).symm
  have subW := (sub_eq_of_eq_add' nw).symm
  have subD := (sub_eq_of_eq_add' dw).symm
  rw [memoryPart, memory_linear w]
  refine Prod.ext ?_ ?_
  · change ef m (fp + 9567) - t * ef m (fp + 9578) = 0 + _ * _
    rw [subN, subW, sample, scale]
    ring
  · change ef m (fp + 9595) - t * ef m (fp + 9612) = 0 + _ * _
    rw [dc, subD]
    ring

theorem code_block (w : Weights m fp) (p : Program) (truth : trueOf p (readerClaim m fp))
    (claim : readerClaim m fp = (codePoint m fp, ef m (fp + 9736)))
    (sel : ef m (cell m (fp + 9624)) = prefAt (point m fp) 24 (2 ^ 20) 17)
    (fill : ef m (cell m (fp + 9630)) = prefAt (point m fp) 24 (2 ^ 20) 19)
    (nc : ef m (fp + 9567) = ef m (cell m (fp + 9624)) * fieldAt m fp 9764 + ef m (fp + 9773))
    (nw : ef m (fp + 9578) = ef m (cell m (fp + 9624)) *
      pad m (cell m (fp + 123)) 1276 + ef m (fp + 9783))
    (dc : ef m (fp + 9838) = ef m (fp + 9595) + ef m (cell m (fp + 9624)) *
      (ef m (fp + 113) - codeValue m fp) + ef m (cell m (fp + 9630)) *
        mleOfZerosThenOnes (2 ^ 17) (lastN (point m fp) 19))
    (t : EF) :
    tally m fp t 9773 9783 9838 9612 = tally m fp t 9567 9578 9595 9612 + codePart m fp p t := by
  rw [sel] at nc nw
  rw [sel, w.gamma, code_binding w claim truth, fill] at dc
  rw [codePart]
  refine Prod.ext ?_ ?_
  · change ef m (fp + 9773) - t * ef m (fp + 9783) =
      (ef m (fp + 9567) - t * ef m (fp + 9578)) + _ * _
    rw [← sub_eq_of_eq_add' nc, ← sub_eq_of_eq_add' nw, sample, scale]
    ring
  · change ef m (fp + 9838) - t * ef m (fp + 9612) =
      (ef m (fp + 9595) - t * ef m (fp + 9612)) + _ * 1
    rw [dc]
    ring

end ZkGuest.Reader.Masked
