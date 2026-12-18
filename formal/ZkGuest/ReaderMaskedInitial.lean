module

public import ZkGuest.ReaderMaskedWeights

@[expose] public section

/-! The masked call returns the 17 bytecode coordinates followed by all four beta coordinates. Its bytecode evaluation is justified by the caller's claim. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup ZkLeanVM.Chain

def codePoint (m : Memory) (fp : F) :=
  lastN (point m fp) 17 ++ lastN (betaAt m true fp) 4

def codeValue (m : Memory) (fp : F) :=
  ef m (fp + 9736) +
    (mleOfIndex (lastN (point m fp) 17) * ef m (cell m (fp + 9539) + 60) +
      EF.ofBase 2 * ef m (cell m (fp + 9796)))

variable {m : Memory} {fp a b : F} {program : Program}

theorem returned
    (src : a = cell m (fp + 9542) + 35) (dst : cell m (fp + 4) = fp + 9631)
    (x : efs m (fp + 9631) 17 = efs m a 17)
    (y : efs m (fp + 9716) 4 = efs m (cell m (fp + 9537)) 4) :
    readerClaim m fp = (codePoint m fp, ef m (fp + 9736)) := by
  have v : lastN (point m fp) 17 = efs m a 17 := by
    rw [src]
    exact last_efs m (cell m (fp + 9542)) 7 17
  have u : lastN (betaAt m true fp) 4 = efs m (cell m (fp + 9537)) 4 := by
    change lastN (efs m (cell m (fp + 9537)) 4) 4 = _
    simp [lastN, efs]
  rw [readerClaim, claimAt, dst, codePoint, v, u, show 21 = 17 + 4 from rfl, efs_add, x, ← y]
  simp only [natToF_eq, add_assoc]
  norm_num
  exact ⟨rfl, rfl⟩

theorem code_binding (w : Weights m fp)
    (claim : readerClaim m fp = (codePoint m fp, ef m (fp + 9736)))
    (truth : trueOf program (readerClaim m fp)) :
    codeValue m fp = bytecodeFp (evalEq (betaAt m true fp)) (point m fp)
      (betaAt m true fp) program.bytecode 17 := by
  rw [claim] at truth
  have val : evalMultilinearByEvals (progTable program) (codePoint m fp) = ef m (fp + 9736) :=
    truth.2
  have len : (betaAt m true fp).length = 4 := by simp [betaAt, efs]
  rw [codeValue, ← val, w.tag, bytecodeFp, w.entry 12 (by decide), len]
  simp only [Nat.sub_self, List.take_zero, List.map_nil, prod_eq, List.prod_nil, mul_one,
    show natToF (5 * 12) = 60 from rfl, ← add_assoc, mul_comm (EF.ofBase 2)]
  rfl

def memoryValue (m : Memory) (fp : F) (data : EF) :=
  fingerPrint 1 [mleOfIndex (lastN (point m fp) 20), data] (evalEq (betaAt m true fp))

theorem memory_eval (w : Weights m fp)
    (idx : ef m a = mleOfIndex (lastN (point m fp) 20))
    (tag : cell m (b + 2) = 1) (src : cell m (b + 3) = a)
    (data : cell m (b + 4) = cell m (fp + 9558))
    (eq : cell m (b + 5) = cell m (fp + 9539)) (spec : Fingerprint.Spec m b)
    (out : cell m (b + 6) = cell m (fp + 9588)) :
    ef m (cell m (fp + 9588)) = memoryValue m fp (fieldAt m fp 9558) := by
  obtain ⟨buf, i, value, h⟩ := spec
  rw [src, idx] at i
  rw [data] at value
  rw [tag, eq, out, ← w.last, w.tag, dot_weights (by decide), w.beta, pair_efs, i, value,
    show EF.ofBase 1 = (1 : EF) from rfl, mul_comm (1 : EF)] at h
  exact h

theorem memory_linear (w : Weights m fp) (t : EF) :
    memoryValue m fp (sample m fp t 1275 9558) =
      memoryValue m fp (fieldAt m fp 9558) -
        t * (pad m (cell m (fp + 123)) 1275 * ef m (cell m (fp + 9539) + 5)) := by
  simp only [sample, memoryValue, fingerPrint, ← w.beta, scale, first_ef m _ 15,
    first_ef m _ 14, Air.dotProduct_cons, Air.dotProduct_nil_right]
  ring

end ZkGuest.Reader.Masked
