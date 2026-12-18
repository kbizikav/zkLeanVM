module

public import ZkGuest.ReaderMaskedFields
public import ZkGuest.ReaderFingerprint

@[expose] public section

/-! Scaling the pad vector by zero reads the constants. Scaling by one also checks the guest's negated pad contributions. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup

def scale (m : Memory) (fp : F) (t : EF) := fun i => t * pad m (cell m (fp + 123)) i

def sample (m : Memory) (fp : F) (t : EF) (i slot : ℕ) : EF :=
  fieldAt m fp slot - scale m fp t i

def tally (m : Memory) (fp : F) (t : EF) (nc nw dc dw : ℕ) : EF × EF :=
  (ef m (fp + natToF nc) - t * ef m (fp + natToF nw),
    ef m (fp + natToF dc) - t * ef m (fp + natToF dw))

variable {m : Memory} {fp frame v out : F}

theorem sample_eval (t : EF) (i slot : ℕ) :
    (LinearSem.pads (scale m fp t)).sem (sealedAt m fp i slot) = sample m fp t i slot := by
  change padEval _ _ = _
  simp [sealedAt, sample, value, padEval, sub_eq_add_neg]

theorem form_of_scale (f : Affine) (c w : EF)
    (h : ∀ t, padEval (scale m fp t) f = c - t * w) :
    Form (pad m (cell m (fp + 123))) f c w := by
  constructor
  · simpa [padEval, scale] using h 0
  · have same : scale m fp 1 = pad m (cell m (fp + 123)) := by
      funext i
      exact one_mul _
    simpa only [same, one_mul] using h 1

structure Weights (m : Memory) (fp : F) : Prop where
  one : ef m 32 = 1
  gamma : ef m (fp + 113) = gammaAt m true fp
  beta : efs m (cell m (fp + 9539)) 16 = evalEq (betaAt m true fp)
  last : cell m (fp + 9796) = cell m (fp + 9539) + 75

theorem Weights.entry (w : Weights m fp) (i : ℕ) (hi : i < 16) :
    (evalEq (betaAt m true fp)).getD i 0 = ef m (cell m (fp + 9539) + natToF (5 * i)) := by
  rw [← w.beta]
  simp [efs, List.getD, hi]

theorem Weights.tag (w : Weights m fp) :
    ef m (cell m (fp + 9796)) = (evalEq (betaAt m true fp)).getLastD 0 := by
  have len : (betaAt m true fp).length = 4 := by simp [betaAt, efs]
  rw [w.last, Logup.getLastD_evalEq len, w.entry _ (by decide)]
  rfl

theorem location_at (off h : ℕ) (size : h ≤ 24) (small : off >>> h < P)
    (index : cell m (frame + 2) = natToF (off >>> h))
    (len : cell m (frame + 3) = natToF (24 - h))
    (pt : cell m (frame + 4) = cell m (fp + 9542)) (call : Prefix.Spec m frame)
    (result : cell m (frame + 5) = out) :
    ef m out = prefAt (point m fp) 24 off h :=
  location 24 off h size (by decide) small index len pt call result

theorem index_at (h : ℕ) (bound : h ≤ 24)
    (start : v = cell m (fp + 9542) + natToF (5 * (24 - h)))
    (arg : cell m (frame + 2) = v) (dim : cell m (frame + 3) = natToF h)
    (spec : MleIota.Spec m frame) (ptr : cell m (frame + 4) = out) :
    ef m out = mleOfIndex (lastN (point m fp) h) := by
  obtain ⟨k, hk, count, idx⟩ := spec
  have same : k = h := natToF_inj (by unfold P; omega) (by unfold P; omega) (count.symm.trans dim)
  subst k
  rw [arg, ptr, start, iota_eval] at idx
  have suf := last_efs m (cell m (fp + 9542)) (24 - h) h
  rw [Nat.sub_add_cancel bound] at suf
  rw [point, suf]
  exact idx

theorem code_padding
    (start : v = cell m (fp + 9542) + 25)
    (arg : cell m (frame + 2) = v) (len : cell m (frame + 3) = 19)
    (spec : ZerosPow2.Spec m 17 frame) (result : cell m (frame + 4) = out) :
    ef m out = mleOfZerosThenOnes (2 ^ 17) (lastN (point m fp) 19) := by
  rcases spec with ⟨eq, _⟩ | ⟨_, _, buf, base, ⟨k, width, run⟩, first, count, src, dst, val⟩
  · rw [len] at eq
    exact absurd eq (by decide)
  have suf : lastN (point m fp) 19 = efs m v 19 := by
    rw [start]
    exact last_efs m (cell m (fp + 9542)) 5 19
  rw [first, count, len, show (19 - 17 : F) = 2 from rfl] at width
  have steps := le_of_natToF (n := 1) (by decide) (add_left_cancel (a := (1 : F)) width.symm)
  have r := run 0 (by omega)
  rw [Pow2Loop.Turn, src, dst, first, natToF_zero, add_zero, sub_self, add_zero, base, arg,
    mul_one] at r
  rw [len, result, show (19 - 17 - 1 : F) = 1 from rfl, r] at val
  rw [suf, first_ef _ _ 18, mleOfZerosThenOnes, show (efs m _ 18).length = 18 by simp [efs]]
  norm_num
  rw [first_ef _ _ 17, mleOfZerosThenOnes, show (efs m _ 17).length = 17 by simp [efs]]
  norm_num [mleOfZerosThenOnes_zero]
  rw [val]
  ring

end ZkGuest.Reader.Masked
