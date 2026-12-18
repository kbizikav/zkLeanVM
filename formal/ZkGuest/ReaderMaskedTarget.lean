module

public import ZkGuest.ReaderMaskedSegments

@[expose] public section

/-! The last power multiplies the ledger claim. At scales zero and one the same computation recovers both caller outputs. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir

variable {m : Memory} {fp : F} {l : Ledger}

def openingAlpha (m : Memory) (fp : F) := ef m (cell m (fp + 16050) + 8)

theorem opening_powers (h : MaskedStart.Start.Post Poseidon.permute m fp) :
    Powers m 256 (cell m (fp + 16050) + 8) (cell m (fp + 16071)) := by
  obtain ⟨next, inp, spec, out, _⟩ := afterFacts h 4
  rw [inp, next, out] at spec
  exact spec

theorem initial_length (m : Memory) (fp : F) (t : EF) : (initialValues m fp t).length = 253 := by
  simp only [initialValues, List.length_append, row_length, airs_length, ordered, List.length_map]
  rfl

theorem target_eval (b : Blocks m fp) (h : MaskedStart.Checked Poseidon.permute m fp) (t : EF) :
    fieldAt m fp 17856 - t * fieldAt m fp 17867 =
      evalUnivariate (flatten (sparse m fp t)) (openingAlpha m fp) + (openingAlpha m fp) ^ 253 *
        ((0 - fieldAt m fp 16038) - t * (0 - fieldAt m fp 16044)) := by
  obtain ⟨last, sum⟩ := initial_segment b h t
  rw [initial_length] at last sum
  have pw := opening_powers h.start
  have coeff := pw 253 (by decide)
  rw [← last] at coeff
  have short : Powers m 253 (cell m (fp + 16050) + 8) (cell m (fp + 16071)) :=
    fun i hi => pw i (by omega)
  rw [powers_efs short, dotProduct_powers _ _ _ (initial_length _ _ _).le, mul_zero,
    sub_zero, zero_add] at sum
  obtain ⟨a, ptr, val, d, ptr', mask⟩ := afterFacts h.permAir 11
  rw [val, a, mask, d, coeff] at sum
  rw [initial_values b h.air.line t, openingAlpha, ← sum]
  unfold fieldAt
  rw [show natToF 17856 = 17856 from rfl, show natToF 17867 = 17867 from rfl,
    ptr, ptr', show natToF 16038 = 16038 from rfl, show natToF 16044 = 16044 from rfl]
  ring

theorem start_outputs (b : Blocks m fp) (h : MaskedStart.Checked Poseidon.permute m fp)
    (state : LedgerAt m fp 43 1768 l) :
    (startRelation m fp l (openingAlpha m fp)).target = fieldAt m fp 17856 ∧
    padDot (pad m (cell m (fp + 123))) ((padClaim m fp l).batched (openingAlpha m fp)).1.toArray =
      fieldAt m fp 17867 := by
  have both (t : EF) := (start_eval b h.air.batch state (openingAlpha m fp) t).trans
    (target_eval b h t).symm
  simp only [ldot_toArray, scaled_dot] at both
  have value := both 0
  have diff := both 1
  simp only [zero_mul, sub_zero] at value
  rw [value, one_mul, one_mul] at diff
  exact ⟨value, sub_right_inj.mp diff⟩

end ZkGuest.Reader.Masked
