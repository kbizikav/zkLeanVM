module

public import ZkGuest.Sumcheck
public import ZkGuest.Dot
public import ZkGuest.Count

@[expose] public section

/-!
# The fractions' GKR

`verify_gkr_quotient_step` and `verify_gkr_quotient` (recursion.py): a layer of the GKR of a sum
of fractions, and the layers from the coefficients sent (`tools/gen_guest.py`, `gkr`).
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

variable (permute : List F → List F) (m : Memory)

namespace GkrStep

/-! ## A layer

The frame has the state at 2, the count of the layer's variables at 3, the point of the claims at
4 and the claims, of the numerators and of the denominators, at 5 and 6. It leaves the state at
7, the next point at 8 and the next claims at 9 and 10. -/

/-- **What `verify_gkr_quotient_step` leaves.** The state `s1` is a duplex of the frame's, and
its rate the challenge that makes one claim of the two. From it, a sumcheck of degree three of
as many rounds as the layer has variables, its challenges the next point's first coordinates;
then the four values at them are read, `evals`: the numerators and the denominators of the two
halves. The sumcheck's last target is what the values make of the claim, the sum of two
fractions, by `eq` of the point and the challenges. The rate of the state after them is the next
point's last coordinate, and the next claims are the values' lines at it. -/
def Spec (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  ∃ (k : ℕ) (s1 s2 target last evals eq : F),
    1 ≤ k ∧ k < 32 ∧ cell m (fp + 3) = natToF k
    ∧ cells m s1 16 = duplex permute (cells m 8 8) (cells m (cell m (fp + 2)) 16)
    ∧ cell m (s1 + 16) = cell m (cell m (fp + 2) + 16)
    ∧ ef m target = ef m (cell m (fp + 5)) + ef m (s1 + 8) * ef m (cell m (fp + 6))
    ∧ Rounds permute m 3 k s1 target s2 last (cell m (fp + 8))
    ∧ Received permute m 3 s2 (cell m (fp + 7)) evals
    ∧ (∀ i, 20 ≤ i → i < 24 → cell m (evals + natToF i) = 0)
    ∧ ef m last = (ef m evals * ef m (evals + 15) + ef m (evals + 5) * ef m (evals + 10)
        + ef m (evals + 10) * ef m (evals + 15) * ef m (s1 + 8))
      * eqProd m false (cell m (fp + 4)) (cell m (fp + 8)) k
    ∧ EqTable m 1 (cell m (fp + 7) + 8) eq
    ∧ ef m (cell m (fp + 9)) = dotSum m false evals eq 2
    ∧ ef m (cell m (fp + 10)) = dotSum m false (evals + 10) eq 2
    ∧ ef m (cell m (fp + 8) + 5 * natToF k) = ef m (cell m (fp + 7) + 8)

variable {fp : F}

/-- **`verify_gkr_quotient_step`**, from what its run leaves. -/
theorem of
    (_ : Ones m)
    (h32 : ef m 32 = 1)
    (k : ℕ)
    (hlo : 1 ≤ k)
    (hk : k < 32)
    (harg : cell m (fp + 3) = natToF k)
    (c0x0 : cell m (fp + 11) = fp + 12)
    (c0x1 : Pos permute m (cell m (fp + 2)) 8 (fp + 12) false none true)
    (c0x2 : cell m (cell m (fp + 2) + 16) = cell m (fp + 29))
    (_ : In m (cell m (fp + 2) + 16))
    (c0x3 : cell m (fp + 28) = cell m (fp + 29))
    (c0x4 : cell m (fp + 30) = cell m (fp + 11) + 8)
    (c0x5 : cell m (fp + 31) = fp + 32)
    (c0x6 : ef m (fp + 32) = ef m (cell m (fp + 30)) * ef m (cell m (fp + 6)))
    (c0x7 : cell m (fp + 37) = fp + 38)
    (c0x8 : ef m (fp + 38) = ef m (cell m (fp + 5)) + ef m (cell m (fp + 31)))
    (_ : cell m (fp + 43) = cell m (fp + 3) + 1)
    (_ : cell m (fp + 44) = 5 * cell m (fp + 43))
    (c1x1 : cell m (cell m (fp + 46) + 2) = cell m (fp + 11))
    (_ : In m (cell m (fp + 46) + 2))
    (_ : cell m (cell m (fp + 46) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 46) + 3))
    (c1x3 : cell m (cell m (fp + 46) + 4) = cell m (fp + 37))
    (_ : In m (cell m (fp + 46) + 4))
    (c1x4 : cell m (cell m (fp + 46) + 5) = cell m (fp + 8))
    (_ : In m (cell m (fp + 46) + 5))
    (c1k :  Rounds permute m 3 k (cell m (cell m (fp + 46) + 2)) (cell m (cell m (fp + 46) + 4)) (cell m (cell m (fp + 46) + 6)) (cell m (cell m (fp + 46) + 7)) (cell m (cell m (fp + 46) + 5)))
    (c2x0 : cell m (cell m (fp + 46) + 6) = cell m (fp + 45))
    (_ : In m (cell m (fp + 46) + 6))
    (c2x1 : cell m (cell m (fp + 46) + 7) = cell m (fp + 47))
    (_ : In m (cell m (fp + 46) + 7))
    (c2x4 : cell m (cell m (fp + 48) + 2) = cell m (fp + 45))
    (_ : In m (cell m (fp + 48) + 2))
    (c2k :  Received permute m 3 (cell m (cell m (fp + 48) + 2)) (cell m (cell m (fp + 48) + 3)) (cell m (cell m (fp + 48) + 4)))
    (c3x0 : cell m (cell m (fp + 48) + 3) = cell m (fp + 7))
    (_ : In m (cell m (fp + 48) + 3))
    (c3x1 : cell m (cell m (fp + 48) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 48) + 4))
    (c3x2 : cell m (cell m (fp + 49) + 20) = 0)
    (_ : In m (cell m (fp + 49) + 20))
    (c3x3 : cell m (cell m (fp + 49) + 21) = 0)
    (_ : In m (cell m (fp + 49) + 21))
    (c3x4 : cell m (cell m (fp + 49) + 22) = 0)
    (_ : In m (cell m (fp + 49) + 22))
    (c3x5 : cell m (cell m (fp + 49) + 23) = 0)
    (_ : In m (cell m (fp + 49) + 23))
    (c3x6 : cell m (fp + 50) = cell m (fp + 49) + 5)
    (c3x7 : cell m (fp + 51) = cell m (fp + 49) + 10)
    (c3x8 : cell m (fp + 52) = cell m (fp + 49) + 15)
    (c3x9 : ef m (fp + 53) = ef m (cell m (fp + 51)) * ef m (cell m (fp + 52)))
    (c3x10 : ef m (fp + 58) = ef m (cell m (fp + 49)) * ef m (cell m (fp + 52)))
    (c3x11 : ef m (fp + 63) = ef m (cell m (fp + 50)) * ef m (cell m (fp + 51)))
    (c4x0 : ef m (fp + 68) = ef m (fp + 58) + ef m (fp + 63))
    (c4x1 : ef m (fp + 73) = ef m (fp + 53) * ef m (fp + 20))
    (c4x2 : cell m (fp + 78) = fp + 79)
    (c4x3 : ef m (fp + 79) = ef m (fp + 68) + ef m (fp + 73))
    (c4x6 : cell m (cell m (fp + 84) + 2) = cell m (fp + 4))
    (_ : In m (cell m (fp + 84) + 2))
    (c4x7 : cell m (cell m (fp + 84) + 3) = cell m (fp + 8))
    (_ : In m (cell m (fp + 84) + 3))
    (_ : cell m (cell m (fp + 84) + 4) = cell m (fp + 3))
    (_ : In m (cell m (fp + 84) + 4))
    (c4k :  ef m (cell m (cell m (fp + 84) + 5)) = eqProd m false (cell m (cell m (fp + 84) + 2)) (cell m (cell m (fp + 84) + 3)) k)
    (c5x0 : cell m (cell m (fp + 84) + 5) = cell m (fp + 85))
    (_ : In m (cell m (fp + 84) + 5))
    (c5x1 : ef m (cell m (fp + 47)) = ef m (cell m (fp + 78)) * ef m (cell m (fp + 85)))
    (c5x2 : cell m (fp + 86) = cell m (fp + 7) + 8)
    (c5x5 : cell m (cell m (fp + 87) + 2) = cell m (fp + 86))
    (_ : In m (cell m (fp + 87) + 2))
    (c5k : EqTable m 1 (cell m (cell m (fp + 87) + 2)) (cell m (cell m (fp + 87) + 3)))
    (c6x0 : cell m (cell m (fp + 87) + 3) = cell m (fp + 88))
    (_ : In m (cell m (fp + 87) + 3))
    (c6x1 : cell m (fp + 9) = fp + 89)
    (c6x2 : ef m (fp + 89) = extVal m ExtensionOp.dotProduct false (cell m (fp + 49)) (cell m (fp + 88)) 0 2)
    (c6x3 : cell m (fp + 10) = fp + 94)
    (c6x4 : ef m (fp + 94) = extVal m ExtensionOp.dotProduct false (cell m (fp + 51)) (cell m (fp + 88)) 0 2)
    (c6x5 : cell m (fp + 100) = 5 * cell m (fp + 3))
    (c6x6 : cell m (fp + 99) = cell m (fp + 8) + cell m (fp + 100))
    (c6x7 : ef m (cell m (fp + 99)) = ef m (cell m (fp + 86)) * ef m 32) :
    Spec permute m fp := by
  refine ⟨k, fp + 12, cell m (fp + 45), fp + 38, cell m (fp + 47), cell m (fp + 49), cell m (fp + 88), hlo, hk, harg,
    pos_duplex permute m c0x1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_assoc, show (12 + 16 : F) = 28 from by decide, c0x3, c0x2]
  · rw [c0x8, c0x5, c0x6, c0x4, c0x0]
  · rw [c1x1, c0x0, c1x3, c0x7, c2x0, c2x1, c1x4] at c1k
    exact c1k
  · rw [c2x4, c3x0, c3x1] at c2k
    exact c2k
  · intro i h1 h2
    interval_cases i
    exacts [c3x2, c3x3, c3x4, c3x5]
  · rw [show (fp + 12 + 8 : F) = fp + 20 from by
      rw [add_assoc, show (12 + 8 : F) = 20 from by decide]]
    rw [c5x1, c4x2, c4x3, c4x0, c4x1, c3x10, c3x11, c3x9, ← c5x0, c4k, c4x6, c4x7, c3x6, c3x7,
      c3x8]
  · rw [c5x5, c5x2, c6x0] at c5k
    exact c5k
  · rw [c6x1]
    exact dotSum_of m (by decide) c6x2
  · rw [c6x3, ← c3x7]
    exact dotSum_of m (by decide) c6x4
  · rw [← harg, ← c6x5, ← c6x6, c6x7, h32, mul_one, c5x2]

end GkrStep

namespace GkrLayers

/-! ## The layers

A loop's frame has the layer at 2, the arrays, by layer, of the claims of the denominators at 3,
of those of the numerators at 4 and of the points at 7, the array of the states at 5, from the
first layer the loop checks, `v`, and the count of layers at 6; the next turn's is at `K`. -/

/-- The layer is one there may be: the caller's to show. -/
def Inv (_ : List F → List F) (m : Memory) (_ : F) (_ : F) (fp : F) : Prop :=
  ∃ i n, 1 ≤ i ∧ i ≤ n ∧ n ≤ 32 ∧ cell m (fp + 2) = natToF i ∧ cell m (fp + 6) = natToF n

def Exit (_ : List F → List F) (m : Memory) (_ : F) (_ : F) (fp : F) : Prop :=
  cell m (fp + 2) = cell m (fp + 6)

/-- **Layer `i`**: `verify_gkr_quotient_step`, on a frame `g`, from the state, the point and the
claims the arrays have before it; what it leaves is in the arrays. -/
def Layer (permute : List F → List F) (m : Memory) (v dens nums states points i : F) : Prop :=
  ∃ g, GkrStep.Spec permute m g
    ∧ cell m (g + 2) = cell m (states + (i - v)) ∧ cell m (g + 3) = i
    ∧ cell m (g + 4) = cell m (points + (i - 1)) ∧ cell m (g + 5) = cell m (nums + (i - 1))
    ∧ cell m (g + 6) = cell m (dens + (i - 1))
    ∧ cell m (states + (i - v) + 1) = cell m (g + 7) ∧ cell m (points + i) = cell m (g + 8)
    ∧ cell m (nums + i) = cell m (g + 9) ∧ cell m (dens + i) = cell m (g + 10)

def Body (permute : List F → List F) (m : Memory) (v : F) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5, 6, 7] (fun fp => Layer permute m v (cell m (fp + 3)) (cell m (fp + 4))
    (cell m (fp + 5)) (cell m (fp + 7)) (cell m (fp + 2))) fp

/-- **What the loop leaves**: the layers from the frame's on. -/
def Spec (permute : List F → List F) (m : Memory) (v : F) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 6) = cell m (fp + 2) + natToF k ∧ ∀ j < k,
    Layer permute m v (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5)) (cell m (fp + 7))
      (cell m (fp + 2) + natToF j)

variable (v K : F) {fp : F}

theorem exit_z
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : Inv permute m v K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 6))
    (c0x1 : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (c0x2 : 1 = cell m (fp + 11) + cell m (fp + 10))
    (c0x3 : 0 = cell m (fp + 11) * cell m (fp + 8))
    (cz : cell m (fp + 10) = 0) :
    Exit permute m v K fp := by
  exact eq_of_test c0x0 c0x1 c0x2 c0x3 cz

/-- A turn that goes on is of a layer before the last: one `verify_gkr_quotient_step` takes. -/
theorem asks
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (inv : Inv permute m v K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 6))
    (c0x1 : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (_ : 1 = cell m (fp + 11) + cell m (fp + 10))
    (_ : 0 = cell m (fp + 11) * cell m (fp + 8))
    (co : cell m (fp + 10) = 1)
    (_ : cell m (fp + 2) = cell m (fp + 12) + v)
    (_ : cell m (fp + 13) = cell m (fp + 5) + cell m (fp + 12))
    (_ : cell m (cell m (fp + 13)) = cell m (fp + 14))
    (_ : In m (cell m (fp + 13)))
    (_ : cell m (fp + 2) = cell m (fp + 15) + 1)
    (_ : cell m (fp + 16) = cell m (fp + 7) + cell m (fp + 15))
    (_ : cell m (cell m (fp + 16)) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16)))
    (_ : cell m (fp + 18) = cell m (fp + 4) + cell m (fp + 15))
    (_ : cell m (cell m (fp + 18)) = cell m (fp + 19))
    (_ : In m (cell m (fp + 18)))
    (_ : cell m (fp + 20) = cell m (fp + 3) + cell m (fp + 15))
    (_ : cell m (cell m (fp + 20)) = cell m (fp + 21))
    (_ : In m (cell m (fp + 20)))
    (_ : cell m (cell m (fp + 22) + 2) = cell m (fp + 14))
    (_ : In m (cell m (fp + 22) + 2))
    (co1x1 : cell m (cell m (fp + 22) + 3) = cell m (fp + 2))
    (_ : In m (cell m (fp + 22) + 3))
    (_ : cell m (cell m (fp + 22) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 22) + 4))
    (_ : cell m (cell m (fp + 22) + 5) = cell m (fp + 19))
    (_ : In m (cell m (fp + 22) + 5))
    (_ : cell m (cell m (fp + 22) + 6) = cell m (fp + 21))
    (_ : In m (cell m (fp + 22) + 6)) :
    1 ≤ (cell m (fp + 2)).val ∧ (cell m (fp + 2)).val < 32
      ∧ cell m (cell m (fp + 22) + 3) = natToF (cell m (fp + 2)).val := by
  obtain ⟨i, n, h1, hle, hn, h2, h6⟩ := inv
  have lt : i < n := lt_of_le_of_ne hle fun e => by
    rw [h2, h6, e, right_eq_add] at c0x0
    rw [c0x1, c0x0, zero_mul] at co
    exact zero_ne_one co
  have ev : (cell m (fp + 2)).val = i := by
    rw [h2]
    exact val_natToF (by unfold P; omega)
  rw [ev]
  exact ⟨h1, by omega, co1x1.trans h2⟩

/-- **A turn that goes on**: the layer, and the next turn is of the layer after it. -/
theorem body_o
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (inv : Inv permute m v K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 6))
    (c0x1 : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (_ : 1 = cell m (fp + 11) + cell m (fp + 10))
    (_ : 0 = cell m (fp + 11) * cell m (fp + 8))
    (co : cell m (fp + 10) = 1)
    (co0x0 : cell m (fp + 2) = cell m (fp + 12) + v)
    (co0x1 : cell m (fp + 13) = cell m (fp + 5) + cell m (fp + 12))
    (co0x2 : cell m (cell m (fp + 13)) = cell m (fp + 14))
    (_ : In m (cell m (fp + 13)))
    (co0x3 : cell m (fp + 2) = cell m (fp + 15) + 1)
    (co0x4 : cell m (fp + 16) = cell m (fp + 7) + cell m (fp + 15))
    (co0x5 : cell m (cell m (fp + 16)) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16)))
    (co0x6 : cell m (fp + 18) = cell m (fp + 4) + cell m (fp + 15))
    (co0x7 : cell m (cell m (fp + 18)) = cell m (fp + 19))
    (_ : In m (cell m (fp + 18)))
    (co0x8 : cell m (fp + 20) = cell m (fp + 3) + cell m (fp + 15))
    (co0x9 : cell m (cell m (fp + 20)) = cell m (fp + 21))
    (_ : In m (cell m (fp + 20)))
    (co1x0 : cell m (cell m (fp + 22) + 2) = cell m (fp + 14))
    (_ : In m (cell m (fp + 22) + 2))
    (co1x1 : cell m (cell m (fp + 22) + 3) = cell m (fp + 2))
    (_ : In m (cell m (fp + 22) + 3))
    (co1x2 : cell m (cell m (fp + 22) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 22) + 4))
    (co1x3 : cell m (cell m (fp + 22) + 5) = cell m (fp + 19))
    (_ : In m (cell m (fp + 22) + 5))
    (co1x4 : cell m (cell m (fp + 22) + 6) = cell m (fp + 21))
    (_ : In m (cell m (fp + 22) + 6))
    (_ : 1 ≤ (cell m (fp + 2)).val ∧ (cell m (fp + 2)).val < 32 ∧ cell m (cell m (fp + 22) + 3) = natToF (cell m (fp + 2)).val)
    (co1k : GkrStep.Spec permute m (cell m (fp + 22)))
    (co2x0 : cell m (cell m (fp + 22) + 7) = cell m (fp + 23))
    (_ : In m (cell m (fp + 22) + 7))
    (co2x1 : cell m (cell m (fp + 22) + 8) = cell m (fp + 24))
    (_ : In m (cell m (fp + 22) + 8))
    (co2x2 : cell m (cell m (fp + 22) + 9) = cell m (fp + 25))
    (_ : In m (cell m (fp + 22) + 9))
    (co2x3 : cell m (cell m (fp + 22) + 10) = cell m (fp + 26))
    (_ : In m (cell m (fp + 22) + 10))
    (co2x4 : cell m (cell m (fp + 13) + 1) = cell m (fp + 23))
    (_ : In m (cell m (fp + 13) + 1))
    (co2x5 : cell m (fp + 27) = cell m (fp + 7) + cell m (fp + 2))
    (co2x6 : cell m (cell m (fp + 27)) = cell m (fp + 24))
    (_ : In m (cell m (fp + 27)))
    (co2x7 : cell m (fp + 28) = cell m (fp + 4) + cell m (fp + 2))
    (co2x8 : cell m (cell m (fp + 28)) = cell m (fp + 25))
    (_ : In m (cell m (fp + 28)))
    (co2x9 : cell m (fp + 29) = cell m (fp + 3) + cell m (fp + 2))
    (co2x10 : cell m (cell m (fp + 29)) = cell m (fp + 26))
    (_ : In m (cell m (fp + 29)))
    (co2x11 : cell m (fp + 30) = cell m (fp + 2) + 1)
    (co3x2 : cell m (cell m (fp + K) + 2) = cell m (fp + 30))
    (_ : In m (cell m (fp + K) + 2))
    (co3x3 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (co3x4 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (co3x5 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (co3x6 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6))
    (co3x7 : cell m (cell m (fp + K) + 7) = cell m (fp + 7))
    (_ : In m (cell m (fp + K) + 7)) :
    Body permute m v K fp ∧ Inv permute m v K (cell m (fp + K)) := by
  obtain ⟨i, n, h1, hle, hn, h2, h6⟩ := inv
  have lt : i < n := lt_of_le_of_ne hle fun e => by
    rw [h2, h6, e, right_eq_add] at c0x0
    rw [c0x1, c0x0, zero_mul] at co
    exact zero_ne_one co
  have e12 : cell m (fp + 12) = cell m (fp + 2) - v := by rw [co0x0, add_sub_cancel_right]
  have e15 : cell m (fp + 15) = cell m (fp + 2) - 1 := by rw [co0x3, add_sub_cancel_right]
  refine ⟨⟨⟨cell m (fp + 22), co1k, by rw [co1x0, ← co0x2, co0x1, e12], co1x1,
      by rw [co1x2, ← co0x5, co0x4, e15], by rw [co1x3, ← co0x7, co0x6, e15],
      by rw [co1x4, ← co0x9, co0x8, e15], by rw [co2x0, ← co2x4, co0x1, e12],
      by rw [co2x1, ← co2x6, co2x5], by rw [co2x2, ← co2x8, co2x7],
      by rw [co2x3, ← co2x10, co2x9]⟩, co3x2.trans co2x11, fun c hc => ?_⟩,
    i + 1, n, by omega, lt, hn, by rw [co3x2, co2x11, h2, natToF_succ], co3x6.trans h6⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body permute m v K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit permute m v K ((fun fp => cell m (fp + K))^[k] fp)) : Spec permute m v K fp :=
  counts_spec (n := 6) (R := Layer permute m v (cell m (fp + 3)) (cell m (fp + 4))
      (cell m (fp + 5)) (cell m (fp + 7))) (by decide)
    (fun g hc t => by
      rwa [hc 3 (by decide), hc 4 (by decide), hc 5 (by decide), hc 7 (by decide)] at t) h

end GkrLayers

namespace Gkr

/-- **A quotient**, as `div_extension_nonzero` checks it: by an inverse of the denominator. -/
def Quot (m : Memory) (num den q : F) : Prop :=
  ∃ inv, ef m den * ef m inv = 1 ∧ ef m q = ef m num * ef m inv

variable {m} in
theorem quot_of (h32 : ef m 32 = 1) {one pi pn pd pq num den q : F} (ho : 32 = one)
    (hd : ef m one = ef m pd * ef m pi) (hq : ef m pq = ef m pn * ef m pi)
    (en : pn = num) (ed : pd = den) (eq : pq = q) : Quot m num den q := by
  subst en ed eq ho
  exact ⟨pi, by rw [← hd, h32], hq⟩

/-! ## `verify_gkr_quotient`

The frame has the state at 2 and the count of the variables of the fractions at 3. It leaves
the state at 4, the sum of the fractions at 5, and the last layer's point at 6 and claims at 7
and 8. The first five variables' layer is sent whole. -/

/-- **What `verify_gkr_quotient` leaves.** The numerators and the denominators of the layer of
five variables are read from the transcript, 32 each; the sum is that of their quotients, each
checked by an inverse of its denominator. A point of five coordinates is sampled, `point`, and
the claims at it are the layer's values there, by the table of `eq` at it. Then the layers
after it, on a frame `g`, each from the state, the point and the claims of the one before, in
the arrays; and what the last leaves is the frame's. -/
def Spec (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  ∃ (nv : ℕ) (s1 s2 s3 nums dens quots point table states points cnums cdens g : F),
    5 ≤ nv ∧ nv ≤ 32 ∧ cell m (fp + 3) = natToF nv
    ∧ Received permute m 20 (cell m (fp + 2)) s1 nums ∧ Received permute m 20 s1 s2 dens
    ∧ (∀ j < 32, Quot m (nums + natToF (5 * j)) (dens + natToF (5 * j))
      (quots + natToF (5 * j)))
    ∧ ef m (cell m (fp + 5)) = ((List.range 32).map fun j => ef m (quots + natToF (5 * j))).sum
    ∧ Sampled permute m 4 s2 s3 point ∧ EqTable m 5 point table
    ∧ cell m (points + 4) = point
    ∧ ef m (cell m (cnums + 4)) = dotSum m false nums table 32
    ∧ ef m (cell m (cdens + 4)) = dotSum m false dens table 32
    ∧ cell m states = s3
    ∧ (cell m (g + 2) = 5 ∧ cell m (g + 3) = cdens ∧ cell m (g + 4) = cnums
      ∧ cell m (g + 5) = states ∧ cell m (g + 6) = natToF nv ∧ cell m (g + 7) = points
      ∧ GkrLayers.Spec permute m 5 0 g)
    ∧ cell m (fp + 4) = cell m (states + natToF (nv - 5))
    ∧ cell m (fp + 6) = cell m (points + natToF (nv - 1))
    ∧ cell m (fp + 7) = cell m (cnums + natToF (nv - 1))
    ∧ cell m (fp + 8) = cell m (cdens + natToF (nv - 1))

variable {fp : F}

/-- **`verify_gkr_quotient`**, from what its run leaves. -/
theorem of {K : F}
    (hones : Ones m)
    (_ : ef m 32 = 1)
    (h8 : ef m 8 = 0)
    (nv : ℕ)
    (hlo : 5 ≤ nv)
    (hnv : nv ≤ 32)
    (harg : cell m (fp + 3) = natToF nv)
    (c0x2 : cell m (cell m (fp + 9) + 2) = cell m (fp + 2))
    (_ : In m (cell m (fp + 9) + 2))
    (c0k : Received permute m 20 (cell m (cell m (fp + 9) + 2)) (cell m (cell m (fp + 9) + 3)) (cell m (cell m (fp + 9) + 4)))
    (c1x0 : cell m (cell m (fp + 9) + 3) = cell m (fp + 10))
    (_ : In m (cell m (fp + 9) + 3))
    (c1x1 : cell m (cell m (fp + 9) + 4) = cell m (fp + 11))
    (_ : In m (cell m (fp + 9) + 4))
    (c1x4 : cell m (cell m (fp + 12) + 2) = cell m (fp + 10))
    (_ : In m (cell m (fp + 12) + 2))
    (c1k :  Received permute m 20 (cell m (cell m (fp + 12) + 2)) (cell m (cell m (fp + 12) + 3)) (cell m (cell m (fp + 12) + 4)))
    (c2x0 : cell m (cell m (fp + 12) + 3) = cell m (fp + 13))
    (_ : In m (cell m (fp + 12) + 3))
    (c2x1 : cell m (cell m (fp + 12) + 4) = cell m (fp + 14))
    (_ : In m (cell m (fp + 12) + 4))
    (c2x2 : cell m (fp + 15) = fp + 16)
    (hq :  ∀ j < 32, Gkr.Quot m (cell m (fp + 11) + natToF (5 * j)) (cell m (fp + 14) + natToF (5 * j)) (fp + 16 + natToF (5 * j)))
    (c18x1 : 8 = cell m (fp + 462))
    (c18x2 : cell m (fp + 463) = fp + 464)
    (c18x3 : ef m (fp + 464) = extVal m ExtensionOp.dotProduct true 37 (cell m (fp + 15)) 0 32)
    (c18x4 : cell m (fp + 5) = fp + 469)
    (c18x5 : ef m (fp + 469) = ef m (cell m (fp + 462)) + ef m (cell m (fp + 463)))
    (c18x8 : cell m (cell m (fp + 477) + 2) = cell m (fp + 13))
    (_ : In m (cell m (fp + 477) + 2))
    (c18k :  Sampled permute m 4 (cell m (cell m (fp + 477) + 2)) (cell m (cell m (fp + 477) + 3)) (cell m (cell m (fp + 477) + 4)))
    (c19x0 : cell m (cell m (fp + 477) + 3) = cell m (fp + 478))
    (_ : In m (cell m (fp + 477) + 3))
    (c19x1 : cell m (cell m (fp + 477) + 4) = cell m (fp + 479))
    (_ : In m (cell m (fp + 477) + 4))
    (c19x2 : cell m (fp + 480) = cell m (fp + 478))
    (c19x3 : cell m (fp + 481) = cell m (fp + 479))
    (c19x4 : cell m (cell m (fp + 474) + 4) = cell m (fp + 481))
    (_ : In m (cell m (fp + 474) + 4))
    (c19x7 : cell m (cell m (fp + 482) + 2) = cell m (fp + 481))
    (_ : In m (cell m (fp + 482) + 2))
    (c19k : EqTable m 5 (cell m (cell m (fp + 482) + 2)) (cell m (cell m (fp + 482) + 3)))
    (c20x0 : cell m (cell m (fp + 482) + 3) = cell m (fp + 483))
    (_ : In m (cell m (fp + 482) + 3))
    (c20x1 : cell m (fp + 484) = fp + 485)
    (c20x2 : ef m (fp + 485) = extVal m ExtensionOp.dotProduct false (cell m (fp + 11)) (cell m (fp + 483)) 0 32)
    (c20x3 : cell m (fp + 490) = cell m (fp + 484))
    (c20x4 : cell m (fp + 491) = fp + 492)
    (c20x5 : ef m (fp + 492) = extVal m ExtensionOp.dotProduct false (cell m (fp + 14)) (cell m (fp + 483)) 0 32)
    (c20x6 : cell m (fp + 497) = cell m (fp + 491))
    (c20x7 : cell m (cell m (fp + 475) + 4) = cell m (fp + 490))
    (_ : In m (cell m (fp + 475) + 4))
    (c20x8 : cell m (cell m (fp + 476) + 4) = cell m (fp + 497))
    (_ : In m (cell m (fp + 476) + 4))
    (c20x9 : cell m (fp + 3) = cell m (fp + 498) + 5)
    (_ : cell m (fp + 499) = cell m (fp + 498) + 1)
    (c20x11 : cell m (cell m (fp + 500)) = cell m (fp + 480))
    (_ : In m (cell m (fp + 500)))
    (c21x2 : cell m (cell m (fp + 501) + 2) = 5)
    (_ : In m (cell m (fp + 501) + 2))
    (c21x3 : cell m (cell m (fp + 501) + 3) = cell m (fp + 476))
    (_ : In m (cell m (fp + 501) + 3))
    (c21x4 : cell m (cell m (fp + 501) + 4) = cell m (fp + 475))
    (_ : In m (cell m (fp + 501) + 4))
    (c21x5 : cell m (cell m (fp + 501) + 5) = cell m (fp + 500))
    (_ : In m (cell m (fp + 501) + 5))
    (c21x6 : cell m (cell m (fp + 501) + 6) = cell m (fp + 3))
    (_ : In m (cell m (fp + 501) + 6))
    (c21x7 : cell m (cell m (fp + 501) + 7) = cell m (fp + 474))
    (_ : In m (cell m (fp + 501) + 7))
    (c21k : GkrLayers.Spec permute m 5 K (cell m (fp + 501)))
    (c22x0 : cell m (fp + 502) = cell m (fp + 500) + cell m (fp + 498))
    (c22x1 : cell m (cell m (fp + 502)) = cell m (fp + 4))
    (_ : In m (cell m (fp + 502)))
    (c22x2 : cell m (fp + 3) = cell m (fp + 503) + 1)
    (c22x3 : cell m (fp + 504) = cell m (fp + 474) + cell m (fp + 503))
    (c22x4 : cell m (cell m (fp + 504)) = cell m (fp + 6))
    (_ : In m (cell m (fp + 504)))
    (c22x5 : cell m (fp + 505) = cell m (fp + 475) + cell m (fp + 503))
    (c22x6 : cell m (cell m (fp + 505)) = cell m (fp + 7))
    (_ : In m (cell m (fp + 505)))
    (c22x7 : cell m (fp + 506) = cell m (fp + 476) + cell m (fp + 503))
    (c22x8 : cell m (cell m (fp + 506)) = cell m (fp + 8))
    (_ : In m (cell m (fp + 506))) :
    Spec permute m fp := by
  have e498 := eq_natToF_sub (b := 5) hlo (harg.symm.trans c20x9)
  have e503 := eq_natToF_sub (b := 1) (by omega) (harg.symm.trans c22x2)
  refine ⟨nv, cell m (fp + 10), cell m (fp + 13), cell m (fp + 478), cell m (fp + 11), cell m (fp + 14), fp + 16, cell m (fp + 479), cell m (fp + 483),
    cell m (fp + 500), cell m (fp + 474), cell m (fp + 475), cell m (fp + 476), cell m (fp + 501), hlo, hnv, harg, ?_, ?_, hq, ?_,
    ?_, ?_, c19x4.trans c19x3, ?_, ?_, c20x11.trans c19x2,
    ⟨c21x2, c21x3, c21x4, c21x5, c21x6.trans harg, c21x7, c21k⟩, by rw [← c22x1, c22x0, e498],
    by rw [← c22x4, c22x3, e503], by rw [← c22x6, c22x5, e503], by rw [← c22x8, c22x7, e503]⟩
  · rw [c0x2, c1x0, c1x1] at c0k
    exact c0k
  · rw [c1x4, c2x0, c2x1] at c1k
    exact c1k
  · rw [c18x4, c18x5, ← c18x1, h8, zero_add, c18x2, c18x3, c2x2,
      extVal_ones m hones (fp + 16) 32 0 (by decide)]
    simp only [Nat.zero_add]
  · rw [c18x8, c19x0, c19x1] at c18k
    exact c18k
  · rw [c19x7, c19x3, c20x0] at c19k
    exact c19k
  · rw [c20x7, c20x3, c20x1]
    exact dotSum_of m (by decide) c20x2
  · rw [c20x8, c20x6, c20x4]
    exact dotSum_of m (by decide) c20x5

end Gkr

end ZkGuest
