module

public import ZkGuest.Dot
public import ZkGuest.Count

@[expose] public section

/-!
# What the proof system's verifier calls

The functions `recursion` (recursion.py) calls that the opening does not: a slice observed, the
bits of a value, the multilinear extensions of fixed columns, the prefixes of the columns'
places and a fingerprint (`tools/gen_guest.py`, `piop`).
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

variable (permute : List F → List F) (m : Memory)

variable (program : Program) in
/-- **A function that calls itself**, on frames that have `inv` if its own has: if it returns
with `post` when its calls later in the run do, then it does. The run is finite, which is
why. -/
theorem rec_of {n : ℕ} {pc : F} (inv post : F → Prop)
    (step : ∀ {d : ℕ} {fp : F},
      (∀ {d' : ℕ} {g : F}, d < d' → inv g → After permute program m n d' ⟨pc, g⟩ →
        ∃ d'', d' ≤ d'' ∧ After permute program m n d'' ⟨cell m g, cell m (g + 1)⟩ ∧ post g) →
      inv fp → After permute program m n d ⟨pc, fp⟩ →
      ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩ ∧ post fp)
    {d : ℕ} {fp : F} (hi : inv fp) (h : After permute program m n d ⟨pc, fp⟩) :
    ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩ ∧ post fp := by
  suffices H : ∀ (r d : ℕ) (fp : F), n - d ≤ r → inv fp →
      After permute program m n d ⟨pc, fp⟩ →
      ∃ d', d ≤ d' ∧ After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩ ∧ post fp
    from H _ _ _ le_rfl hi h
  intro r
  induction r with
  | zero =>
    intro d fp hr hi h
    exact step (fun {d' g} lt _ h' => by obtain ⟨n', e, -⟩ := h'; omega) hi h
  | succ r ih =>
    intro d fp hr hi h
    exact step (fun {d' g} lt hi' h' =>
      ih d' g (by obtain ⟨n', e, -⟩ := h'; omega) hi' h') hi h

namespace Observe

/-! ## `fs_observe`, of a chunk

The frame has the state at 2 and the chunk at 3; it leaves the state at 4. -/

/-- **What `fs_observe` leaves**, of one chunk: the state after the chunk is absorbed, reading
the transcript from where the frame's does. -/
def Spec (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  cells m (cell m (fp + 4)) 16
      = (permute (cells m (cell m (fp + 2)) 8 ++ cells m (cell m (fp + 3)) 8)).take 16
    ∧ cell m (cell m (fp + 4) + 16) = cell m (cell m (fp + 2) + 16)

variable {fp : F}

theorem of
    (c0x0 : cell m (cell m (fp + 2) + 16) = cell m (fp + 5))
    (_ : 1 = cell m (fp + 6))
    (_ : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (_ : 1 = cell m (fp + 9) + cell m (fp + 8))
    (_ : 0 = cell m (fp + 9) * cell m (fp + 6))
    (c0y0 : cell m (fp + 10) = fp + 11)
    (c1x0 : Pos permute m (cell m (fp + 2)) (cell m (fp + 3)) (fp + 11) false none true)
    (c1x1 : cell m (fp + 27) = cell m (fp + 5))
    (c1x2 : cell m (fp + 10) = cell m (fp + 4)) :
    Spec permute m fp := by
  unfold Spec
  rw [← c1x2, c0y0, add_assoc, show (11 + 16 : F) = 27 from by decide, c1x1, c0x0]
  exact ⟨pos_full permute m c1x0, rfl⟩

end Observe

namespace Bits

/-! ## `checked_decompose_bits`

The frame has the value at 2; it leaves where its 31 bits are at 3, the most significant
first, and where their partial sums are at 4. -/

/-- The bits are the frame's 31 cells from 5: the high seven and the low 24 are each a value
by its bits, and the two are the value's, in `ℕ`: no value has its high bits all one and
others nonzero, which the guest asks apart. -/
def Spec (m : Memory) (fp : F) : Prop :=
  cell m (fp + 3) = fp + 5 ∧ cell m (fp + 4) = fp + 67
  ∧ ∃ lo hi, Dec ((List.range 7).map fun i => cell m (fp + natToF (5 + i))) hi
    ∧ Dec ((List.range 24).map fun i => cell m (fp + natToF (12 + i))) lo
    ∧ (cell m (fp + 2)).val = lo.val + 16777216 * hi.val

/-- The value of the two parts, in `ℕ`. -/
theorem val_of {a lo hi w : F} {bl bh : List F} (hl : Dec bl lo) (hh : Dec bh hi)
    (nl : bl.length = 24) (nh : bh.length = 7) (hw : w = 16777216 * hi) (ha : a = lo + w)
    (h127 : hi = 127 → lo = 0) : a.val = lo.val + 16777216 * hi.val := by
  have l : lo.val < 16777216 := by
    have := hl.lt (by omega)
    rw [nl] at this
    exact this
  have h : hi.val < 128 := by
    have := hh.lt (by omega)
    rw [nh] at this
    exact this
  have hz : hi.val = 127 → lo.val = 0 := fun e => by rw [h127 (Fin.ext e)]; rfl
  subst hw ha
  rw [Fin.val_add, Fin.val_mul]
  change (lo.val + 16777216 * hi.val % P) % P = _
  unfold P
  rcases Nat.lt_or_ge hi.val 127 with e | e
  · omega
  · have := hz (by omega)
    omega

variable {fp : F}

/-- The high bits are all one: the others are asked to be zero. -/
theorem of_z
    (c0x0 : cell m (fp + 3) = fp + 5)
    (c5x3 : cell m (fp + 4) = fp + 67)
    (lo23 :  Dec [cell m (fp + 12), cell m (fp + 13), cell m (fp + 14), cell m (fp + 15), cell m (fp + 16), cell m (fp + 17), cell m (fp + 18), cell m (fp + 19), cell m (fp + 20), cell m (fp + 21), cell m (fp + 22), cell m (fp + 23), cell m (fp + 24), cell m (fp + 25), cell m (fp + 26), cell m (fp + 27), cell m (fp + 28), cell m (fp + 29), cell m (fp + 30), cell m (fp + 31), cell m (fp + 32), cell m (fp + 33), cell m (fp + 34), cell m (fp + 35)] (cell m (fp + 90)))
    (hi6 :  Dec [cell m (fp + 5), cell m (fp + 6), cell m (fp + 7), cell m (fp + 8), cell m (fp + 9), cell m (fp + 10), cell m (fp + 11)] (cell m (fp + 125)))
    (_ : cell m (fp + 125) = cell m (fp + 126) + 127)
    (_ : cell m (fp + 128) = cell m (fp + 126) * cell m (fp + 127))
    (_ : 1 = cell m (fp + 129) + cell m (fp + 128))
    (_ : 0 = cell m (fp + 129) * cell m (fp + 126))
    (_ : cell m (fp + 128) = 0)
    (cz0x0 : 0 = cell m (fp + 90))
    (cz0x1 : cell m (fp + 130) = 16777216 * cell m (fp + 125))
    (cz0x2 : cell m (fp + 131) = cell m (fp + 90) + cell m (fp + 130))
    (cz0x3 : cell m (fp + 131) = cell m (fp + 2)) :
    Spec m fp := by
  refine ⟨c0x0, c5x3, _, _, hi6, lo23, ?_⟩
  exact val_of lo23 hi6 rfl rfl cz0x1 (cz0x3.symm.trans cz0x2) fun _ => cz0x0.symm

/-- The high bits are not all one. -/
theorem of_o
    (c0x0 : cell m (fp + 3) = fp + 5)
    (c5x3 : cell m (fp + 4) = fp + 67)
    (lo23 :  Dec [cell m (fp + 12), cell m (fp + 13), cell m (fp + 14), cell m (fp + 15), cell m (fp + 16), cell m (fp + 17), cell m (fp + 18), cell m (fp + 19), cell m (fp + 20), cell m (fp + 21), cell m (fp + 22), cell m (fp + 23), cell m (fp + 24), cell m (fp + 25), cell m (fp + 26), cell m (fp + 27), cell m (fp + 28), cell m (fp + 29), cell m (fp + 30), cell m (fp + 31), cell m (fp + 32), cell m (fp + 33), cell m (fp + 34), cell m (fp + 35)] (cell m (fp + 90)))
    (hi6 :  Dec [cell m (fp + 5), cell m (fp + 6), cell m (fp + 7), cell m (fp + 8), cell m (fp + 9), cell m (fp + 10), cell m (fp + 11)] (cell m (fp + 125)))
    (c10x3 : cell m (fp + 125) = cell m (fp + 126) + 127)
    (c10x4 : cell m (fp + 128) = cell m (fp + 126) * cell m (fp + 127))
    (_ : 1 = cell m (fp + 129) + cell m (fp + 128))
    (_ : 0 = cell m (fp + 129) * cell m (fp + 126))
    (co : cell m (fp + 128) = 1)
    (co0x0 : cell m (fp + 130) = 16777216 * cell m (fp + 125))
    (co0x1 : cell m (fp + 131) = cell m (fp + 90) + cell m (fp + 130))
    (co0x2 : cell m (fp + 131) = cell m (fp + 2)) :
    Spec m fp := by
  refine ⟨c0x0, c5x3, _, _, hi6, lo23, ?_⟩
  refine val_of lo23 hi6 rfl rfl co0x0 (co0x2.symm.trans co0x1) fun e => ?_
  rw [e, right_eq_add] at c10x3
  rw [c10x3, zero_mul] at c10x4
  exact absurd (c10x4.symm.trans co) zero_ne_one

end Bits

namespace ZerosLoop

/-! ## The loop of `mle_of_zeros_then_ones`

A turn's frame has the count of the turns before it at 2, the bits at 3, the count of variables
at 4, the point at 5 and the array of the values at 6; the next turn's is at `K`. -/

def Exit (m : Memory) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 4)

/-- **Turn `i`**: from the value the array has at `i` to the one at `i + 1`, by the bit
`30 - i` of the 31, and the coordinate `nv - 1 - i`. -/
def Turn (m : Memory) (bits nv point buf i : F) : Prop :=
  ef m (cell m (buf + i + 1)) =
    if cell m (bits + (30 - i)) = 0 then
      (1 - ef m (point + 5 * (nv - 1 - i))) * ef m (cell m (buf + i))
        + ef m (point + 5 * (nv - 1 - i))
    else ef m (point + 5 * (nv - 1 - i)) * ef m (cell m (buf + i))

def Body (m : Memory) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5, 6] (fun fp => Turn m (cell m (fp + 3)) (cell m (fp + 4))
    (cell m (fp + 5)) (cell m (fp + 6)) (cell m (fp + 2))) fp

/-- **What the loop leaves**: the turns from the frame's on. -/
def Spec (m : Memory) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 4) = cell m (fp + 2) + natToF k ∧ ∀ j < k,
    Turn m (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5)) (cell m (fp + 6))
      (cell m (fp + 2) + natToF j)

variable (K : F) {fp : F}

/-- The turns are all made. -/
theorem exit_z
    (_ : ef m 32 = 1)
    (c0x0 : cell m (fp + 2) = cell m (fp + 7) + cell m (fp + 4))
    (c0x1 : cell m (fp + 9) = cell m (fp + 7) * cell m (fp + 8))
    (c0x2 : 1 = cell m (fp + 10) + cell m (fp + 9))
    (c0x3 : 0 = cell m (fp + 10) * cell m (fp + 7))
    (cz : cell m (fp + 9) = 0) :
    Exit m K fp := by
  exact eq_of_test c0x0 c0x1 c0x2 c0x3 cz

/-- **A turn whose bit is zero**. -/
theorem body_oz
    (h32 : ef m 32 = 1)
    (_ : cell m (fp + 2) = cell m (fp + 7) + cell m (fp + 4))
    (_ : cell m (fp + 9) = cell m (fp + 7) * cell m (fp + 8))
    (_ : 1 = cell m (fp + 10) + cell m (fp + 9))
    (_ : 0 = cell m (fp + 10) * cell m (fp + 7))
    (_ : cell m (fp + 9) = 1)
    (co0x0 : cell m (fp + 11) = cell m (fp + 6) + cell m (fp + 2))
    (co0x1 : cell m (cell m (fp + 11)) = cell m (fp + 12))
    (co0x2 : cell m (fp + 4) = cell m (fp + 13) + 1)
    (co0x3 : cell m (fp + 13) = cell m (fp + 14) + cell m (fp + 2))
    (co0x4 : cell m (fp + 15) = 5 * cell m (fp + 14))
    (co0x5 : cell m (fp + 16) = cell m (fp + 5) + cell m (fp + 15))
    (co0x6 : 30 = cell m (fp + 17) + cell m (fp + 2))
    (co0x7 : cell m (fp + 18) = cell m (fp + 3) + cell m (fp + 17))
    (co0x8 : cell m (cell m (fp + 18)) = cell m (fp + 19))
    (co0x9 : cell m (fp + 19) = cell m (fp + 20))
    (co0x10 : cell m (fp + 23) = cell m (fp + 20) * cell m (fp + 22))
    (co0x11 : 1 = cell m (fp + 24) + cell m (fp + 23))
    (co1x0 : 0 = cell m (fp + 24) * cell m (fp + 20))
    (coz : cell m (fp + 23) = 0)
    (coz0x0 : cell m (fp + 25) = fp + 26)
    (coz0x1 : 32 = cell m (fp + 31))
    (coz0x2 : ef m (cell m (fp + 31)) = ef m (cell m (fp + 16)) + ef m (cell m (fp + 25)))
    (coz0x3 : cell m (fp + 32) = fp + 33)
    (coz0x4 : ef m (fp + 33) = ef m (cell m (fp + 25)) * ef m (cell m (fp + 12)))
    (coz0x5 : cell m (fp + 38) = fp + 39)
    (coz0x6 : ef m (fp + 39) = ef m (cell m (fp + 32)) + ef m (cell m (fp + 16)))
    (coz0x7 : cell m (fp + 21) = cell m (fp + 38))
    (coz0x8 : cell m (cell m (fp + 11) + 1) = cell m (fp + 21))
    (coz0x9 : cell m (fp + 44) = cell m (fp + 2) + 1)
    (coz1x2 : cell m (cell m (fp + K) + 2) = cell m (fp + 44))
    (coz1x3 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (coz1x4 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (coz1x5 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (coz1x6 : cell m (cell m (fp + K) + 6) = cell m (fp + 6)) :
    Body m K fp := by
  have e14 : cell m (fp + 14) = cell m (fp + 4) - 1 - cell m (fp + 2) := by
    rw [co0x2, co0x3]
    ring
  have e16 : cell m (fp + 16) = cell m (fp + 5) + 5 * (cell m (fp + 4) - 1 - cell m (fp + 2)) := by
    rw [co0x5, co0x4, e14]
  have e17 : cell m (fp + 17) = 30 - cell m (fp + 2) := eq_sub_of_add_eq co0x6.symm
  have bit : cell m (cell m (fp + 3) + (30 - cell m (fp + 2))) = cell m (fp + 20) := by
    rw [← e17, ← co0x7, co0x8, co0x9]
  rw [← coz0x1, h32, coz0x0] at coz0x2
  have a : ef m (fp + 26) = 1 - ef m (cell m (fp + 16)) := eq_sub_of_add_eq' coz0x2.symm
  refine ⟨?_, coz1x2.trans coz0x9, fun c hc => ?_⟩
  · show Turn m _ _ _ _ _
    unfold Turn
    rw [ite_eq_left (by rw [bit]; exact zero_of_test co0x10 co0x11 co1x0 coz), ← e16, ← co0x0, co0x1,
      coz0x8, coz0x7, coz0x5, coz0x6, coz0x3, coz0x4, coz0x0, a]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> assumption

/-- **A turn whose bit is one**. -/
theorem body_oo
    (_ : ef m 32 = 1)
    (_ : cell m (fp + 2) = cell m (fp + 7) + cell m (fp + 4))
    (_ : cell m (fp + 9) = cell m (fp + 7) * cell m (fp + 8))
    (_ : 1 = cell m (fp + 10) + cell m (fp + 9))
    (_ : 0 = cell m (fp + 10) * cell m (fp + 7))
    (_ : cell m (fp + 9) = 1)
    (co0x0 : cell m (fp + 11) = cell m (fp + 6) + cell m (fp + 2))
    (co0x1 : cell m (cell m (fp + 11)) = cell m (fp + 12))
    (co0x2 : cell m (fp + 4) = cell m (fp + 13) + 1)
    (co0x3 : cell m (fp + 13) = cell m (fp + 14) + cell m (fp + 2))
    (co0x4 : cell m (fp + 15) = 5 * cell m (fp + 14))
    (co0x5 : cell m (fp + 16) = cell m (fp + 5) + cell m (fp + 15))
    (co0x6 : 30 = cell m (fp + 17) + cell m (fp + 2))
    (co0x7 : cell m (fp + 18) = cell m (fp + 3) + cell m (fp + 17))
    (co0x8 : cell m (cell m (fp + 18)) = cell m (fp + 19))
    (co0x9 : cell m (fp + 19) = cell m (fp + 20))
    (co0x10 : cell m (fp + 23) = cell m (fp + 20) * cell m (fp + 22))
    (_ : 1 = cell m (fp + 24) + cell m (fp + 23))
    (_ : 0 = cell m (fp + 24) * cell m (fp + 20))
    (coo : cell m (fp + 23) = 1)
    (coo0x0 : cell m (fp + 25) = fp + 26)
    (coo0x1 : ef m (fp + 26) = ef m (cell m (fp + 16)) * ef m (cell m (fp + 12)))
    (coo0x2 : cell m (fp + 21) = cell m (fp + 25))
    (coo0x3 : cell m (cell m (fp + 11) + 1) = cell m (fp + 21))
    (coo0x4 : cell m (fp + 44) = cell m (fp + 2) + 1)
    (coo0x7 : cell m (cell m (fp + K) + 2) = cell m (fp + 44))
    (coo0x8 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (coo0x9 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (coo0x10 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (coo1x0 : cell m (cell m (fp + K) + 6) = cell m (fp + 6)) :
    Body m K fp := by
  have e14 : cell m (fp + 14) = cell m (fp + 4) - 1 - cell m (fp + 2) := by
    rw [co0x2, co0x3]
    ring
  have e16 : cell m (fp + 16) = cell m (fp + 5) + 5 * (cell m (fp + 4) - 1 - cell m (fp + 2)) := by
    rw [co0x5, co0x4, e14]
  have e17 : cell m (fp + 17) = 30 - cell m (fp + 2) := eq_sub_of_add_eq co0x6.symm
  have bit : cell m (cell m (fp + 3) + (30 - cell m (fp + 2))) = cell m (fp + 20) := by
    rw [← e17, ← co0x7, co0x8, co0x9]
  refine ⟨?_, coo0x7.trans coo0x4, fun c hc => ?_⟩
  · show Turn m _ _ _ _ _
    unfold Turn
    rw [ite_eq_right (by
        rw [bit]
        exact fun e => by
          rw [co0x10, e, zero_mul] at coo
          exact zero_ne_one coo), ← e16, ← co0x0, co0x1, coo0x3, coo0x2, coo0x0, coo0x1]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m K fp :=
  counts_spec (n := 4) (R := Turn m (cell m (fp + 3)) (cell m (fp + 4))
      (cell m (fp + 5)) (cell m (fp + 6))) (by decide)
    (fun g hc t => by
      rwa [hc 3 (by decide), hc 4 (by decide), hc 5 (by decide), hc 6 (by decide)] at t) h

end ZerosLoop

namespace Zeros

/-! ## `mle_of_zeros_then_ones`

The frame has the point at 2, the count of zeros at 3 and the count of variables at 4; it
leaves where the value is at 5. -/

/-- No variable: the value is one less the count of zeros. As many zeros as there are values:
zero. Otherwise the count's bits (`checked_decompose_bits`, on a frame `g`), and the loop's
turns (on `gl`) from one, by the low bits. (That the zeros are no more than the values is not
asked: the bits above the variables are not looked at.) -/
def Spec (m : Memory) (fp : F) : Prop :=
  ∃ nv, nv ≤ 32 ∧ cell m (fp + 4) = natToF nv
    ∧ ((nv = 0 ∧ ef m (cell m (fp + 5)) = EF.ofBase (1 - cell m (fp + 3)))
      ∨ (0 < nv ∧ cell m (fp + 3) = natToF (2 ^ nv) ∧ ef m (cell m (fp + 5)) = 0)
      ∨ (0 < nv ∧ cell m (fp + 3) ≠ natToF (2 ^ nv) ∧ ∃ g gl buf,
          Bits.Spec m g ∧ cell m (g + 2) = cell m (fp + 3)
          ∧ ef m (cell m buf) = 1
          ∧ ZerosLoop.Spec m 0 gl ∧ cell m (gl + 2) = 0 ∧ cell m (gl + 3) = g + 5
          ∧ cell m (gl + 4) = natToF nv ∧ cell m (gl + 5) = cell m (fp + 2)
          ∧ cell m (gl + 6) = buf
          ∧ cell m (fp + 5) = cell m (buf + natToF nv)))

variable {m} in
/-- An element of the base field, by its cells. -/
theorem ef_base {a x : F} (h0 : cell m a = x) (h1 : cell m (a + 1) = 0)
    (h2 : cell m (a + 2) = 0) (h3 : cell m (a + 3) = 0) (h4 : cell m (a + 4) = 0) :
    ef m a = EF.ofBase x := by
  unfold ef EF.ofBase
  rw [h0, h1, h2, h3, h4]

variable {fp : F}

/-- No variable. -/
theorem of_z
    (_ : ef m 8 = 0)
    (_ : ef m 32 = 1)
    (nv : ℕ)
    (hnv : nv ≤ 32)
    (harg : cell m (fp + 4) = natToF nv)
    (c0x0 : cell m (fp + 4) = cell m (fp + 6))
    (c0x1 : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (c0x2 : 1 = cell m (fp + 9) + cell m (fp + 8))
    (c0x3 : 0 = cell m (fp + 9) * cell m (fp + 6))
    (cz : cell m (fp + 8) = 0)
    (cz0x0 : cell m (fp + 10) = fp + 11)
    (cz0x1 : 1 = cell m (fp + 11) + cell m (fp + 3))
    (cz0x2 : 0 = cell m (fp + 12))
    (cz0x3 : 0 = cell m (fp + 13))
    (cz0x4 : 0 = cell m (fp + 14))
    (cz0x5 : 0 = cell m (fp + 15))
    (cz0x6 : cell m (fp + 10) = cell m (fp + 5)) :
    Spec m fp := by
  have z : natToF nv = 0 := harg.symm.trans (c0x0.trans (zero_of_test c0x1 c0x2 c0x3 cz))
  have e : nv = 0 := natToF_inj (by unfold P; omega) (by decide) z
  refine ⟨nv, hnv, harg, .inl ⟨e, ?_⟩⟩
  rw [← cz0x6, cz0x0]
  exact ef_base (eq_sub_of_add_eq cz0x1.symm) (by rw [add_assoc]; exact cz0x2.symm)
    (by rw [add_assoc]; exact cz0x3.symm) (by rw [add_assoc]; exact cz0x4.symm)
    (by rw [add_assoc]; exact cz0x5.symm)

/-- The count of variables is one the table of the powers of two has. -/
theorem index
    (_ : ef m 8 = 0)
    (_ : ef m 32 = 1)
    (nv : ℕ)
    (hnv : nv ≤ 32)
    (harg : cell m (fp + 4) = natToF nv)
    (_ : cell m (fp + 4) = cell m (fp + 6))
    (_ : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (_ : 1 = cell m (fp + 9) + cell m (fp + 8))
    (_ : 0 = cell m (fp + 9) * cell m (fp + 6))
    (_ : cell m (fp + 8) = 1)
    (_ : cell m (fp + 17) = 2 * cell m (fp + 4)) :
    ∃ k, k < 33 ∧ cell m (fp + 4) = natToF k := by
  exact ⟨nv, by omega, harg⟩

/-- As many zeros as there are values. -/
theorem of_oz
    (h8 : ef m 8 = 0)
    (_ : ef m 32 = 1)
    (nv : ℕ)
    (hnv : nv ≤ 32)
    (harg : cell m (fp + 4) = natToF nv)
    (c0x0 : cell m (fp + 4) = cell m (fp + 6))
    (c0x1 : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (_ : 1 = cell m (fp + 9) + cell m (fp + 8))
    (_ : 0 = cell m (fp + 9) * cell m (fp + 6))
    (co : cell m (fp + 8) = 1)
    (_ : cell m (fp + 17) = 2 * cell m (fp + 4))
    (co0i : ℕ)
    (co0lt : co0i < 33)
    (co0a : cell m (fp + 4) = natToF co0i)
    (co0t : cell m (fp + 16) = natToF (2 ^ co0i))
    (co1x0 : cell m (fp + 3) = cell m (fp + 19) + cell m (fp + 16))
    (co1x1 : cell m (fp + 21) = cell m (fp + 19) * cell m (fp + 20))
    (co1x2 : 1 = cell m (fp + 22) + cell m (fp + 21))
    (co1x3 : 0 = cell m (fp + 22) * cell m (fp + 19))
    (coz : cell m (fp + 21) = 0)
    (coz0x0 : 8 = cell m (fp + 5)) :
    Spec m fp := by
  have pos : 0 < nv := Nat.pos_of_ne_zero fun e => by
    rw [← c0x0, harg, e, show natToF 0 = (0 : F) from rfl, zero_mul] at c0x1
    exact zero_ne_one (c0x1.symm.trans co)
  have en : co0i = nv :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (co0a.symm.trans harg)
  rw [en] at co0t
  refine ⟨nv, hnv, harg, .inr (.inl ⟨pos, ?_, ?_⟩)⟩
  · exact (eq_of_test co1x0 co1x1 co1x2 co1x3 coz).trans co0t
  · rw [← coz0x0, h8]

/-- Fewer zeros than values: the bits and the turns. -/
theorem of_oo
    (_ : ef m 8 = 0)
    (h32 : ef m 32 = 1)
    (nv : ℕ)
    (hnv : nv ≤ 32)
    (harg : cell m (fp + 4) = natToF nv)
    (c0x0 : cell m (fp + 4) = cell m (fp + 6))
    (c0x1 : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (_ : 1 = cell m (fp + 9) + cell m (fp + 8))
    (_ : 0 = cell m (fp + 9) * cell m (fp + 6))
    (co : cell m (fp + 8) = 1)
    (_ : cell m (fp + 17) = 2 * cell m (fp + 4))
    (co0i : ℕ)
    (co0lt : co0i < 33)
    (co0a : cell m (fp + 4) = natToF co0i)
    (co0t : cell m (fp + 16) = natToF (2 ^ co0i))
    (co1x0 : cell m (fp + 3) = cell m (fp + 19) + cell m (fp + 16))
    (co1x1 : cell m (fp + 21) = cell m (fp + 19) * cell m (fp + 20))
    (_ : 1 = cell m (fp + 22) + cell m (fp + 21))
    (_ : 0 = cell m (fp + 22) * cell m (fp + 19))
    (coo : cell m (fp + 21) = 1)
    (coo0x2 : cell m (cell m (fp + 23) + 2) = cell m (fp + 3))
    (coo0k : Bits.Spec m (cell m (fp + 23)))
    (coo1x0 : cell m (cell m (fp + 23) + 3) = cell m (fp + 24))
    (_ : cell m (cell m (fp + 23) + 4) = cell m (fp + 25))
    (coo1x2 : cell m (fp + 26) = fp + 27)
    (coo1x3 : ef m (fp + 27) = ef m 32 * ef m 32)
    (_ : cell m (fp + 32) = cell m (fp + 4) + 1)
    (coo1x5 : cell m (cell m (fp + 33)) = cell m (fp + 26))
    (coo1x8 : cell m (cell m (fp + 34) + 2) = 0)
    (coo1x9 : cell m (cell m (fp + 34) + 3) = cell m (fp + 24))
    (coo1x10 : cell m (cell m (fp + 34) + 4) = cell m (fp + 4))
    (coo1x11 : cell m (cell m (fp + 34) + 5) = cell m (fp + 2))
    (coo2x0 : cell m (cell m (fp + 34) + 6) = cell m (fp + 33))
    (coo2k : ZerosLoop.Spec m 0 (cell m (fp + 34)))
    (coo3x0 : cell m (fp + 35) = cell m (fp + 33) + cell m (fp + 4))
    (coo3x1 : cell m (cell m (fp + 35)) = cell m (fp + 36))
    (coo3x2 : cell m (fp + 36) = cell m (fp + 5)) :
    Spec m fp := by
  have pos : 0 < nv := Nat.pos_of_ne_zero fun e => by
    rw [← c0x0, harg, e, show natToF 0 = (0 : F) from rfl, zero_mul] at c0x1
    exact zero_ne_one (c0x1.symm.trans co)
  have en : co0i = nv :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (co0a.symm.trans harg)
  rw [en] at co0t
  refine ⟨nv, hnv, harg, .inr (.inr ⟨pos, fun e => ?_, cell m (fp + 23), cell m (fp + 34),
    cell m (fp + 33), coo0k, coo0x2, by rw [coo1x5, coo1x2, coo1x3, h32, one_mul], coo2k, coo1x8,
    coo1x9.trans (coo1x0.symm.trans coo0k.1), coo1x10.trans harg, coo1x11, coo2x0,
    by rw [← coo3x2, ← coo3x1, coo3x0, harg]⟩)⟩
  rw [← co0t] at e
  rw [e, right_eq_add] at co1x0
  rw [co1x0, zero_mul] at co1x1
  exact zero_ne_one (co1x1.symm.trans coo)

end Zeros

namespace Pow2Loop

/-! ## The loop of `mle_of_zeros_then_ones_pow2`

A turn's frame has the count of the factors before it at 2, the count of factors at 3, the
point at 4 and the array of the products at 5; the next turn's is at `K`. -/

def Exit (m : Memory) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 3)

/-- **Turn `i`**: the product the array has at `i` is the one before it by one less the
coordinate `i`. -/
def Turn (m : Memory) (point buf i : F) : Prop :=
  ef m (cell m (buf + i)) = ef m (cell m (buf + (i - 1))) * (1 - ef m (point + 5 * i))

def Body (m : Memory) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5] (fun fp => Turn m (cell m (fp + 4)) (cell m (fp + 5)) (cell m (fp + 2))) fp

/-- **What the loop leaves**: the turns from the frame's on. -/
def Spec (m : Memory) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 3) = cell m (fp + 2) + natToF k ∧ ∀ j < k,
    Turn m (cell m (fp + 4)) (cell m (fp + 5)) (cell m (fp + 2) + natToF j)

variable (K : F) {fp : F}

/-- The turns are all made. -/
theorem exit_z
    (_ : ef m 32 = 1)
    (c0x0 : cell m (fp + 2) = cell m (fp + 6) + cell m (fp + 3))
    (c0x1 : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (c0x2 : 1 = cell m (fp + 9) + cell m (fp + 8))
    (c0x3 : 0 = cell m (fp + 9) * cell m (fp + 6))
    (cz : cell m (fp + 8) = 0) :
    Exit m K fp := by
  exact eq_of_test c0x0 c0x1 c0x2 c0x3 cz

/-- **A turn that goes on**: a factor more. -/
theorem body_o
    (h32 : ef m 32 = 1)
    (_ : cell m (fp + 2) = cell m (fp + 6) + cell m (fp + 3))
    (_ : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (_ : 1 = cell m (fp + 9) + cell m (fp + 8))
    (_ : 0 = cell m (fp + 9) * cell m (fp + 6))
    (_ : cell m (fp + 8) = 1)
    (co0x0 : cell m (fp + 11) = 5 * cell m (fp + 2))
    (co0x1 : cell m (fp + 10) = cell m (fp + 4) + cell m (fp + 11))
    (co0x2 : cell m (fp + 12) = fp + 13)
    (co0x3 : 32 = cell m (fp + 18))
    (co0x4 : ef m (cell m (fp + 18)) = ef m (cell m (fp + 10)) + ef m (cell m (fp + 12)))
    (co0x5 : cell m (fp + 2) = cell m (fp + 20) + 1)
    (co0x6 : cell m (fp + 21) = cell m (fp + 5) + cell m (fp + 20))
    (co0x7 : cell m (cell m (fp + 21)) = cell m (fp + 19))
    (co0x8 : cell m (fp + 22) = fp + 23)
    (co0x9 : ef m (fp + 23) = ef m (cell m (fp + 19)) * ef m (cell m (fp + 12)))
    (co0x10 : cell m (fp + 28) = cell m (fp + 5) + cell m (fp + 2))
    (co0x11 : cell m (cell m (fp + 28)) = cell m (fp + 22))
    (co1x0 : cell m (fp + 29) = cell m (fp + 2) + 1)
    (co1x3 : cell m (cell m (fp + K) + 2) = cell m (fp + 29))
    (co1x4 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (co1x5 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (co1x6 : cell m (cell m (fp + K) + 5) = cell m (fp + 5)) :
    Body m K fp := by
  rw [← co0x3, h32, co0x2] at co0x4
  have a : ef m (fp + 13) = 1 - ef m (cell m (fp + 10)) := eq_sub_of_add_eq' co0x4.symm
  have e20 : cell m (fp + 20) = cell m (fp + 2) - 1 := eq_sub_of_add_eq co0x5.symm
  refine ⟨?_, co1x3.trans co1x0, fun c hc => ?_⟩
  · show Turn m _ _ _
    unfold Turn
    rw [← co0x10, co0x11, co0x8, co0x9, co0x2, a, co0x1, co0x0, ← co0x7, co0x6, e20]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m K fp :=
  counts_spec (n := 3) (R := Turn m (cell m (fp + 4)) (cell m (fp + 5))) (by decide)
    (fun g hc t => by rwa [hc 4 (by decide), hc 5 (by decide)] at t) h

end Pow2Loop

namespace ZerosPow2

/-! ## `mle_of_zeros_then_ones_pow2`

The frame has the point at 2 and the count of variables at 3; it leaves where the value is at
4. The zeros are `2 ^ c` of them, `c` the code's. -/

/-- As many variables as `c`: zero. Otherwise one less the product, over the coordinates
before the last `c`, of one less each: the loop's turns (on `gl`) from the first's. (That the
variables are no fewer than `c` is not asked.) -/
def Spec (m : Memory) (c : F) (fp : F) : Prop :=
  (cell m (fp + 3) = c ∧ ef m (cell m (fp + 4)) = 0)
  ∨ (cell m (fp + 3) ≠ c ∧ ∃ gl buf, ef m (cell m buf) = 1 - ef m (cell m (fp + 2))
    ∧ Pow2Loop.Spec m 0 gl ∧ cell m (gl + 2) = 1 ∧ cell m (gl + 3) = cell m (fp + 3) - c
    ∧ cell m (gl + 4) = cell m (fp + 2) ∧ cell m (gl + 5) = buf
    ∧ ef m (cell m (fp + 4)) = 1 - ef m (cell m (buf + (cell m (fp + 3) - c - 1))))

variable (c : F) {fp : F}

/-- As many variables as `c`. -/
theorem of_z
    (h8 : ef m 8 = 0)
    (_ : ef m 32 = 1)
    (c0x0 : c = cell m (fp + 5) + cell m (fp + 3))
    (c0x1 : cell m (fp + 7) = cell m (fp + 5) * cell m (fp + 6))
    (c0x2 : 1 = cell m (fp + 8) + cell m (fp + 7))
    (c0x3 : 0 = cell m (fp + 8) * cell m (fp + 5))
    (cz : cell m (fp + 7) = 0)
    (cz0x0 : 8 = cell m (fp + 4)) :
    Spec m c fp := by
  exact .inl ⟨by rw [c0x0, zero_of_test c0x1 c0x2 c0x3 cz, zero_add], by rw [← cz0x0, h8]⟩

/-- More variables: the product. -/
theorem of_o
    (h8 : ef m 8 = 0)
    (h32 : ef m 32 = 1)
    (c0x0 : c = cell m (fp + 5) + cell m (fp + 3))
    (c0x1 : cell m (fp + 7) = cell m (fp + 5) * cell m (fp + 6))
    (_ : 1 = cell m (fp + 8) + cell m (fp + 7))
    (_ : 0 = cell m (fp + 8) * cell m (fp + 5))
    (co : cell m (fp + 7) = 1)
    (co0x0 : cell m (fp + 3) = cell m (fp + 9) + c)
    (co0x1 : cell m (fp + 11) = fp + 12)
    (co0x2 : 32 = cell m (fp + 17))
    (co0x3 : ef m (cell m (fp + 17)) = ef m (cell m (fp + 2)) + ef m (cell m (fp + 11)))
    (co0x4 : cell m (cell m (fp + 10)) = cell m (fp + 11))
    (co0x7 : cell m (cell m (fp + 18) + 2) = 1)
    (co0x8 : cell m (cell m (fp + 18) + 3) = cell m (fp + 9))
    (co0x9 : cell m (cell m (fp + 18) + 4) = cell m (fp + 2))
    (co0x10 : cell m (cell m (fp + 18) + 5) = cell m (fp + 10))
    (co1k : Pow2Loop.Spec m 0 (cell m (fp + 18)))
    (co2x0 : cell m (fp + 9) = cell m (fp + 20) + 1)
    (co2x1 : cell m (fp + 21) = cell m (fp + 10) + cell m (fp + 20))
    (co2x2 : cell m (cell m (fp + 21)) = cell m (fp + 19))
    (co2x3 : cell m (fp + 22) = fp + 23)
    (co2x4 : cell m (fp + 28) = fp + 29)
    (co2x5 : 1 = cell m (fp + 29))
    (co2x6 : ef m (fp + 30) = EF.ofBase (cell m (cell m (fp + 28))) + ef m 8)
    (co2x7 : ef m (fp + 30) = ef m (cell m (fp + 19)) + ef m (cell m (fp + 22)))
    (co2x8 : cell m (fp + 22) = cell m (fp + 4)) :
    Spec m c fp := by
  have e9 : cell m (fp + 9) = cell m (fp + 3) - c := eq_sub_of_add_eq co0x0.symm
  have e20 : cell m (fp + 20) = cell m (fp + 3) - c - 1 := by
    rw [← e9]
    exact eq_sub_of_add_eq co2x0.symm
  rw [← co0x2, h32, co0x1] at co0x3
  rw [co2x4, ← co2x5, h8, add_zero, show EF.ofBase 1 = (1 : EF) from rfl] at co2x6
  rw [co2x6, co2x3] at co2x7
  refine .inr ⟨fun e => ?_, cell m (fp + 18), cell m (fp + 10),
    by rw [co0x4, co0x1]; exact eq_sub_of_add_eq' co0x3.symm, co1k, co0x7, co0x8.trans e9, co0x9,
    co0x10, ?_⟩
  · rw [e, right_eq_add] at c0x0
    rw [c0x0, zero_mul] at c0x1
    exact zero_ne_one (c0x1.symm.trans co)
  · rw [← co2x8, co2x3, eq_sub_of_add_eq' co2x7.symm, ← co2x2, co2x1, e20]

end ZerosPow2

namespace Prefix

/-! ## `multilinear_location_prefix`

The frame has the offset at 2, the count of variables at 3 and the point at 4; it leaves where
the value is at 5. -/

/-- The offset by its bits, as many as the variables, and their `eq` with the point. The count
is the caller's: one the code's two tables both have. -/
def Spec (m : Memory) (fp : F) : Prop :=
  ∃ nv bits, 1 ≤ nv ∧ nv ≤ 30 ∧ cell m (fp + 3) = natToF nv
    ∧ Dec (cells m bits nv) (cell m (fp + 2))
    ∧ ef m (cell m (fp + 5)) = eqProd m true bits (cell m (fp + 4)) nv

variable {fp : F}

/-- The count of variables is one the table of the decompositions has. -/
theorem index
    (nv : ℕ)
    (hlo : 1 ≤ nv)
    (hnv : nv ≤ 30)
    (harg : cell m (fp + 3) = natToF nv)
    (_ : cell m (fp + 8) = 4 * cell m (fp + 3)) :
    ∃ k, 1 ≤ k ∧ k < 31 ∧ cell m (fp + 3) = natToF k := by
  exact ⟨nv, hlo, by omega, harg⟩

/-- The count of variables is one the table of the `eq`s has. -/
theorem index2
    (nv : ℕ)
    (hlo : 1 ≤ nv)
    (hnv : nv ≤ 30)
    (harg : cell m (fp + 3) = natToF nv)
    (_ : cell m (fp + 8) = 4 * cell m (fp + 3))
    (c0i : ℕ)
    (_ : 1 ≤ c0i)
    (_ : c0i < 31)
    (_ : cell m (fp + 3) = natToF c0i)
    (_ : Dec (cells m (cell m (fp + 6)) c0i) (cell m (fp + 2)))
    (_ : cell m (fp + 5) = fp + 10)
    (_ : cell m (fp + 15) = 2 * cell m (fp + 3)) :
    ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (fp + 3) = natToF k := by
  exact ⟨nv, hlo, by omega, harg⟩

/-- The bits and their `eq` with the point. -/
theorem of
    (nv : ℕ)
    (hlo : 1 ≤ nv)
    (hnv : nv ≤ 30)
    (harg : cell m (fp + 3) = natToF nv)
    (_ : cell m (fp + 8) = 4 * cell m (fp + 3))
    (c0i : ℕ)
    (c0lo : 1 ≤ c0i)
    (c0lt : c0i < 31)
    (c0a : cell m (fp + 3) = natToF c0i)
    (c0t : Dec (cells m (cell m (fp + 6)) c0i) (cell m (fp + 2)))
    (c1x0 : cell m (fp + 5) = fp + 10)
    (_ : cell m (fp + 15) = 2 * cell m (fp + 3))
    (c1i : ℕ)
    (c1lo : 1 ≤ c1i)
    (c1lt : c1i < 33)
    (c1a : cell m (fp + 3) = natToF c1i)
    (c1t : ef m (fp + 10) = eqProd m true (cell m (fp + 6)) (cell m (fp + 4)) c1i) :
    Spec m fp := by
  have e0 : c0i = nv :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (c0a.symm.trans harg)
  have e1 : c1i = nv :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (c1a.symm.trans harg)
  rw [e0] at c0t
  rw [e1] at c1t
  exact ⟨nv, cell m (fp + 6), hlo, hnv, harg, c0t, by rw [c1x0]; exact c1t⟩

end Prefix

namespace Fingerprint

/-! ## `fingerprint_2`

The frame has the table's index at 2, where the two values are at 3 and 4, and the row of the
coefficients at 5; it leaves where the fingerprint is at 6. -/

/-- The two values, in a row at `buf`, by the row's first two coefficients, and the index by
its sixteenth. -/
def Spec (m : Memory) (fp : F) : Prop :=
  ∃ buf, ef m buf = ef m (cell m (fp + 3)) ∧ ef m (buf + 5) = ef m (cell m (fp + 4))
    ∧ ef m (cell m (fp + 6)) = dotSum m false buf (cell m (fp + 5)) 2
      + EF.ofBase (cell m (fp + 2)) * ef m (cell m (fp + 5) + 75)

variable {fp : F}

/-- The fingerprint. -/
theorem of
    (h32 : ef m 32 = 1)
    (c0x0 : cell m (fp + 7) = fp + 8)
    (c0x1 : ef m (fp + 8) = ef m (cell m (fp + 3)) * ef m 32)
    (c0x2 : ef m (fp + 13) = ef m (cell m (fp + 4)) * ef m 32)
    (c0x3 : ef m (fp + 18) = extVal m ExtensionOp.dotProduct false (cell m (fp + 7)) (cell m (fp + 5)) 0 2)
    (c0x4 : cell m (fp + 23) = cell m (fp + 5) + 75)
    (c0x5 : cell m (fp + 24) = fp + 25)
    (c0x6 : cell m (fp + 25) = cell m (fp + 2))
    (c0x7 : ef m (fp + 26) = EF.ofBase (cell m (cell m (fp + 24))) * ef m (cell m (fp + 23)))
    (c0x8 : cell m (fp + 6) = fp + 31)
    (c0x9 : ef m (fp + 31) = ef m (fp + 18) + ef m (fp + 26)) :
    Spec m fp := by
  rw [h32, mul_one] at c0x1 c0x2
  refine ⟨fp + 8, c0x1, by rw [add_assoc]; exact c0x2, ?_⟩
  rw [c0x8, c0x9, c0x7, c0x5, c0x6, c0x4, dotSum_of m (by decide) c0x3, c0x0]

end Fingerprint

namespace Columns

/-! ## `compute_column_prefixes`

The frame has the first column's offset at 2, the count of variables at 3 and the point at 4;
it leaves where the first column's prefix is at 5. The columns are a constant of the code's,
`K` the count of bits of their count. -/

/-- **The products**: each of the `c` values at `low` by the value at `lo`, and then by the one
at `hi`, in a row at `out`. -/
def Prods (m : Memory) (c : ℕ) (lo hi low out : F) : Prop :=
  ∀ w < c, ef m (out + natToF (5 * w)) = ef m lo * ef m (low + natToF (5 * w))
    ∧ ef m (out + natToF (5 * (c + w))) = ef m hi * ef m (low + natToF (5 * w))

/-- The value of the last `k` of the `nv` bits at `bits`, the most significant first. -/
def lowVal (m : Memory) (bits nv : F) : ℕ → F
  | 0 => 0
  | k + 1 => lowVal m bits nv k + natToF (2 ^ k) * cell m (bits + (nv - 1 - natToF k))

variable {m} in
theorem prod_at {lo hi low out a c1 c2 : F} (w n : ℕ) (ha : a = low + natToF (5 * w))
    (e1 : c1 = out + natToF (5 * w)) (e2 : c2 = out + natToF (5 * (n + w)))
    (h1 : ef m c1 = ef m lo * ef m a) (h2 : ef m c2 = ef m hi * ef m a) :
    ef m (out + natToF (5 * w)) = ef m lo * ef m (low + natToF (5 * w))
      ∧ ef m (out + natToF (5 * (n + w))) = ef m hi * ef m (low + natToF (5 * w)) := by
  subst ha e1 e2
  exact ⟨h1, h2⟩

variable {m} in
theorem low_one {bits nv u a b : F} (h1 : nv = u + 1) (ha : a = bits + u) (hb : cell m a = b) :
    b = lowVal m bits nv 1 := by
  subst h1 ha hb
  show _ = (0 : F) + (1 : F) * cell m (bits + (u + 1 - 1 - (0 : F)))
  rw [zero_add, one_mul, sub_zero, add_sub_cancel_right]

variable {m} in
theorem low_step {bits nv u t a b w s s' : F} (k : ℕ) (h : s = lowVal m bits nv k)
    (h1 : nv = u + 1) (ht : u = t + natToF k) (ha : a = bits + t) (hb : cell m a = b)
    (hw : w = natToF (2 ^ k) * b) (hs : s' = s + w) : s' = lowVal m bits nv (k + 1) := by
  subst hs hw hb ha h
  have e : nv - 1 - natToF k = t := by
    rw [h1, ht]
    ring
  show _ = lowVal m bits nv k + natToF (2 ^ k) * cell m (bits + (nv - 1 - natToF k))
  rw [e]

/-- `eq` of the point's last `K` coordinates with each pattern, at `low`; the bits of the first
column's offset and of the last's, as many as the variables; `eq` of each's bits before the
last `K` with the point; the products, at `out`; and the first column's is where the offset's
last `K` bits say. -/
def Spec (m : Memory) (K : ℕ) (cols : F) (fp : F) : Prop :=
  ∃ nv low first last lo hi out,
    K ≤ nv ∧ nv ≤ 30 ∧ cell m (fp + 3) = natToF nv
    ∧ EqTable m K (cell m (fp + 4) + 5 * natToF (nv - K)) low
    ∧ Dec (cells m first nv) (cell m (fp + 2))
    ∧ Dec (cells m last nv) (cell m (fp + 2) + cols)
    ∧ ef m lo = eqProd m true first (cell m (fp + 4)) (nv - K)
    ∧ ef m hi = eqProd m true last (cell m (fp + 4)) (nv - K)
    ∧ Prods m (2 ^ K) lo hi low out
    ∧ cell m (fp + 5) = out + 5 * lowVal m first (cell m (fp + 3)) K

variable (K : ℕ) (cols : F) {fp : F}

/-- The count of variables is one the table of the decompositions has. -/
theorem index
    (_ : ef m 32 = 1)
    (nv : ℕ)
    (h1 : 1 ≤ nv)
    (_ : K ≤ nv)
    (hnv : nv ≤ 30)
    (harg : cell m (fp + 3) = natToF nv)
    (_ : cell m (fp + 3) = cell m (fp + 6) + natToF K)
    (_ : cell m (fp + 7) = 5 * cell m (fp + 6))
    (_ : cell m (fp + 8) = cell m (fp + 4) + cell m (fp + 7))
    (_ : cell m (cell m (fp + 9) + 2) = cell m (fp + 8))
    (_ : EqTable m K (cell m (cell m (fp + 9) + 2)) (cell m (cell m (fp + 9) + 3)))
    (_ : cell m (cell m (fp + 9) + 3) = cell m (fp + 10))
    (_ : cell m (fp + 13) = 4 * cell m (fp + 3)) :
    ∃ k, 1 ≤ k ∧ k < 31 ∧ cell m (fp + 3) = natToF k := by
  exact ⟨nv, h1, by omega, harg⟩

/-- The count of variables is one the second table of the decompositions has. -/
theorem index2
    (_ : ef m 32 = 1)
    (nv : ℕ)
    (h1 : 1 ≤ nv)
    (_ : K ≤ nv)
    (hnv : nv ≤ 30)
    (harg : cell m (fp + 3) = natToF nv)
    (_ : cell m (fp + 3) = cell m (fp + 6) + natToF K)
    (_ : cell m (fp + 7) = 5 * cell m (fp + 6))
    (_ : cell m (fp + 8) = cell m (fp + 4) + cell m (fp + 7))
    (_ : cell m (cell m (fp + 9) + 2) = cell m (fp + 8))
    (_ : EqTable m K (cell m (cell m (fp + 9) + 2)) (cell m (cell m (fp + 9) + 3)))
    (_ : cell m (cell m (fp + 9) + 3) = cell m (fp + 10))
    (_ : cell m (fp + 13) = 4 * cell m (fp + 3))
    (c1i : ℕ)
    (_ : 1 ≤ c1i)
    (_ : c1i < 31)
    (_ : cell m (fp + 3) = natToF c1i)
    (_ : Dec (cells m (cell m (fp + 11)) c1i) (cell m (fp + 2)))
    (_ : cell m (fp + 15) = cell m (fp + 2) + cols)
    (_ : cell m (fp + 18) = 4 * cell m (fp + 3)) :
    ∃ k, 1 ≤ k ∧ k < 31 ∧ cell m (fp + 3) = natToF k := by
  exact ⟨nv, h1, by omega, harg⟩

/-- The prefixes. -/
theorem of {r t : F}
    (_ : ef m 32 = 1)
    (nv : ℕ)
    (h1 : 1 ≤ nv)
    (hlo : K ≤ nv)
    (hnv : nv ≤ 30)
    (harg : cell m (fp + 3) = natToF nv)
    (c0x0 : cell m (fp + 3) = cell m (fp + 6) + natToF K)
    (c0x1 : cell m (fp + 7) = 5 * cell m (fp + 6))
    (c0x2 : cell m (fp + 8) = cell m (fp + 4) + cell m (fp + 7))
    (c0x5 : cell m (cell m (fp + 9) + 2) = cell m (fp + 8))
    (c0k : EqTable m K (cell m (cell m (fp + 9) + 2)) (cell m (cell m (fp + 9) + 3)))
    (c1x0 : cell m (cell m (fp + 9) + 3) = cell m (fp + 10))
    (_ : cell m (fp + 13) = 4 * cell m (fp + 3))
    (c1i : ℕ)
    (c1lo : 1 ≤ c1i)
    (c1lt : c1i < 31)
    (c1a : cell m (fp + 3) = natToF c1i)
    (c1t : Dec (cells m (cell m (fp + 11)) c1i) (cell m (fp + 2)))
    (c2x0 : cell m (fp + 15) = cell m (fp + 2) + cols)
    (_ : cell m (fp + 18) = 4 * cell m (fp + 3))
    (c2i : ℕ)
    (c2lo : 1 ≤ c2i)
    (c2lt : c2i < 31)
    (c2a : cell m (fp + 3) = natToF c2i)
    (c2t : Dec (cells m (cell m (fp + 16)) c2i) (cell m (fp + 15)))
    (c3x2 : cell m (cell m (fp + 20) + 2) = cell m (fp + 11))
    (c3x3 : cell m (cell m (fp + 20) + 3) = cell m (fp + 4))
    (_ : cell m (cell m (fp + 20) + 4) = cell m (fp + 6))
    (c3k :  ef m (cell m (cell m (fp + 20) + 5)) = eqProd m true (cell m (cell m (fp + 20) + 2)) (cell m (cell m (fp + 20) + 3)) (nv - K))
    (c4x0 : cell m (cell m (fp + 20) + 5) = cell m (fp + 21))
    (c4x3 : cell m (cell m (fp + 22) + 2) = cell m (fp + 16))
    (c4x4 : cell m (cell m (fp + 22) + 3) = cell m (fp + 4))
    (_ : cell m (cell m (fp + 22) + 4) = cell m (fp + 6))
    (c4k :  ef m (cell m (cell m (fp + 22) + 5)) = eqProd m true (cell m (cell m (fp + 22) + 2)) (cell m (cell m (fp + 22) + 3)) (nv - K))
    (c5x0 : cell m (cell m (fp + 22) + 5) = cell m (fp + 23))
    (c5x1 : cell m (fp + 24) = fp + 25)
    (hp : Prods m (2 ^ K) (cell m (fp + 21)) (cell m (fp + 23)) (cell m (fp + 10)) (fp + 25))
    (r5 : r = lowVal m (cell m (fp + 11)) (cell m (fp + 3)) K)
    (c15x0 : t = 5 * r)
    (c15x1 : cell m (fp + 5) = cell m (fp + 24) + t) :
    Spec m K cols fp := by
  have e6 : cell m (fp + 6) = natToF (nv - K) := eq_natToF_sub hlo (harg.symm.trans c0x0)
  have e1 : c1i = nv :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (c1a.symm.trans harg)
  have e2 : c2i = nv :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (c2a.symm.trans harg)
  rw [e1] at c1t
  rw [e2, c2x0] at c2t
  rw [c0x5, c0x2, c0x1, e6, c1x0] at c0k
  rw [c3x2, c3x3, c4x0] at c3k
  rw [c4x3, c4x4, c5x0] at c4k
  exact ⟨nv, cell m (fp + 10), cell m (fp + 11), cell m (fp + 16), cell m (fp + 21),
    cell m (fp + 23), fp + 25, hlo, hnv, harg, c0k, c1t, c2t, c3k, c4k, hp,
    by rw [c15x1, c5x1, c15x0, r5]⟩

end Columns

namespace Sumcheck11

/-! ## `sumcheck_verify_reversed`, of degree 11

The frame has the state at 2, the count of rounds at 3 and the claim at 4; it leaves the state
at 5, where the challenges are at 6 and where the last claim is at 7. -/

def Spec (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  ∃ k, k < 32 ∧ cell m (fp + 3) = natToF k
    ∧ Rounds permute m 11 k (cell m (fp + 2)) (cell m (fp + 4)) (cell m (fp + 5))
      (cell m (fp + 7)) (cell m (fp + 6))

variable {fp : F}

/-- The rounds. -/
theorem of
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (k : ℕ)
    (hk : k < 32)
    (harg : cell m (fp + 3) = natToF k)
    (_ : cell m (fp + 8) = 5 * cell m (fp + 3))
    (c0x3 : cell m (cell m (fp + 9) + 2) = cell m (fp + 2))
    (_ : cell m (cell m (fp + 9) + 3) = cell m (fp + 3))
    (c0x5 : cell m (cell m (fp + 9) + 4) = cell m (fp + 4))
    (c0x6 : cell m (cell m (fp + 9) + 5) = cell m (fp + 6))
    (c0k :  Rounds permute m 11 k (cell m (cell m (fp + 9) + 2)) (cell m (cell m (fp + 9) + 4)) (cell m (cell m (fp + 9) + 6)) (cell m (cell m (fp + 9) + 7)) (cell m (cell m (fp + 9) + 5)))
    (c1x0 : cell m (cell m (fp + 9) + 6) = cell m (fp + 5))
    (c1x1 : cell m (cell m (fp + 9) + 7) = cell m (fp + 7)) :
    Spec permute m fp := by
  rw [c0x3, c0x5, c1x0, c1x1, c0x6] at c0k
  exact ⟨k, hk, harg, c0k⟩

end Sumcheck11

namespace MleIota

/-! ## `mle_of_01234567_etc`

The frame has the point at 2 and the count of its coordinates at 3; it leaves where the value is
at 4. -/

/-- The extension of `0, 1, 2, ..` at a point of `n` coordinates, the first the highest bit, as
the guest computes it: from the rest's, by the first coordinate. -/
def iota (m : Memory) (point : F) : ℕ → EF
  | 0 => 0
  | n + 1 => (1 - ef m point) * iota m (point + 5) n
      + ef m point * (EF.ofBase (natToF (2 ^ n)) + iota m (point + 5) n)

/-- The count of coordinates is one the table of the powers of two has: the caller's to show. -/
def Inv (m : Memory) (fp : F) : Prop := ∃ n, n ≤ 33 ∧ cell m (fp + 3) = natToF n

def Spec (m : Memory) (fp : F) : Prop :=
  ∃ n, n ≤ 33 ∧ cell m (fp + 3) = natToF n ∧ ef m (cell m (fp + 4)) = iota m (cell m (fp + 2)) n

variable {fp : F}

variable {m} in
/-- On the side that goes on there is a coordinate, and the rest are one fewer. -/
theorem pos (inv : Inv m fp) (c0x0 : cell m (fp + 3) = cell m (fp + 5))
    (c0x1 : cell m (fp + 7) = cell m (fp + 5) * cell m (fp + 6)) (co : cell m (fp + 7) = 1)
    (co0x1 : cell m (fp + 3) = cell m (fp + 10) + 1) :
    ∃ n, n < 33 ∧ cell m (fp + 3) = natToF (n + 1) ∧ cell m (fp + 10) = natToF n := by
  obtain ⟨n, hn, h3⟩ := inv
  rcases n with _ | n
  · rw [← c0x0, h3, show natToF 0 = (0 : F) from rfl, zero_mul] at c0x1
    exact absurd (c0x1.symm.trans co) zero_ne_one
  · exact ⟨n, by omega, h3, eq_natToF_sub (b := 1) (by omega) (h3.symm.trans co0x1)⟩

/-- No coordinate: the value is zero. -/
theorem of_z
    (h8 : ef m 8 = 0)
    (_ : ef m 32 = 1)
    (_ : Inv m fp)
    (c0x0 : cell m (fp + 3) = cell m (fp + 5))
    (c0x1 : cell m (fp + 7) = cell m (fp + 5) * cell m (fp + 6))
    (c0x2 : 1 = cell m (fp + 8) + cell m (fp + 7))
    (c0x3 : 0 = cell m (fp + 8) * cell m (fp + 5))
    (cz : cell m (fp + 7) = 0)
    (cz0x0 : 8 = cell m (fp + 4)) :
    Spec m fp := by
  refine ⟨0, by omega, c0x0.trans (zero_of_test c0x1 c0x2 c0x3 cz), ?_⟩
  rw [← cz0x0, h8]
  rfl

/-- The call is of the rest: a count the table has. -/
theorem asks
    (_ : ef m 8 = 0)
    (_ : ef m 32 = 1)
    (inv : Inv m fp)
    (c0x0 : cell m (fp + 3) = cell m (fp + 5))
    (c0x1 : cell m (fp + 7) = cell m (fp + 5) * cell m (fp + 6))
    (_ : 1 = cell m (fp + 8) + cell m (fp + 7))
    (_ : 0 = cell m (fp + 8) * cell m (fp + 5))
    (co : cell m (fp + 7) = 1)
    (_ : cell m (fp + 9) = cell m (fp + 2) + 5)
    (co0x1 : cell m (fp + 3) = cell m (fp + 10) + 1)
    (_ : cell m (cell m (fp + 11) + 2) = cell m (fp + 9))
    (co0x5 : cell m (cell m (fp + 11) + 3) = cell m (fp + 10)) :
    Inv m (cell m (fp + 11)) := by
  obtain ⟨n, hn, -, e10⟩ := pos inv c0x0 c0x1 co co0x1
  exact ⟨n, by omega, co0x5.trans e10⟩

/-- The count of the rest is one the table of the powers of two has. -/
theorem index
    (_ : ef m 8 = 0)
    (_ : ef m 32 = 1)
    (inv : Inv m fp)
    (c0x0 : cell m (fp + 3) = cell m (fp + 5))
    (c0x1 : cell m (fp + 7) = cell m (fp + 5) * cell m (fp + 6))
    (_ : 1 = cell m (fp + 8) + cell m (fp + 7))
    (_ : 0 = cell m (fp + 8) * cell m (fp + 5))
    (co : cell m (fp + 7) = 1)
    (_ : cell m (fp + 9) = cell m (fp + 2) + 5)
    (co0x1 : cell m (fp + 3) = cell m (fp + 10) + 1)
    (_ : cell m (cell m (fp + 11) + 2) = cell m (fp + 9))
    (_ : cell m (cell m (fp + 11) + 3) = cell m (fp + 10))
    (_ : Inv m (cell m (fp + 11)))
    (_ : Spec m (cell m (fp + 11)))
    (_ : cell m (cell m (fp + 11) + 4) = cell m (fp + 12))
    (_ : cell m (fp + 13) = fp + 14)
    (_ : 32 = cell m (fp + 19))
    (_ : ef m (cell m (fp + 19)) = ef m (cell m (fp + 2)) + ef m (cell m (fp + 13)))
    (_ : ef m (fp + 20) = ef m (cell m (fp + 13)) * ef m (cell m (fp + 12)))
    (_ : cell m (fp + 26) = 2 * cell m (fp + 10)) :
    ∃ k, k < 33 ∧ cell m (fp + 10) = natToF k := by
  obtain ⟨n, hn, -, e10⟩ := pos inv c0x0 c0x1 co co0x1
  exact ⟨n, hn, e10⟩

/-- A coordinate more: the rest's value, by the first coordinate. -/
theorem of_o
    (_ : ef m 8 = 0)
    (h32 : ef m 32 = 1)
    (inv : Inv m fp)
    (c0x0 : cell m (fp + 3) = cell m (fp + 5))
    (c0x1 : cell m (fp + 7) = cell m (fp + 5) * cell m (fp + 6))
    (_ : 1 = cell m (fp + 8) + cell m (fp + 7))
    (_ : 0 = cell m (fp + 8) * cell m (fp + 5))
    (co : cell m (fp + 7) = 1)
    (co0x0 : cell m (fp + 9) = cell m (fp + 2) + 5)
    (co0x1 : cell m (fp + 3) = cell m (fp + 10) + 1)
    (co0x4 : cell m (cell m (fp + 11) + 2) = cell m (fp + 9))
    (co0x5 : cell m (cell m (fp + 11) + 3) = cell m (fp + 10))
    (_ : Inv m (cell m (fp + 11)))
    (co0k : Spec m (cell m (fp + 11)))
    (co1x0 : cell m (cell m (fp + 11) + 4) = cell m (fp + 12))
    (co1x1 : cell m (fp + 13) = fp + 14)
    (co1x2 : 32 = cell m (fp + 19))
    (co1x3 : ef m (cell m (fp + 19)) = ef m (cell m (fp + 2)) + ef m (cell m (fp + 13)))
    (co1x4 : ef m (fp + 20) = ef m (cell m (fp + 13)) * ef m (cell m (fp + 12)))
    (_ : cell m (fp + 26) = 2 * cell m (fp + 10))
    (co1i : ℕ)
    (co1lt : co1i < 33)
    (co1a : cell m (fp + 10) = natToF co1i)
    (co1t : cell m (fp + 25) = natToF (2 ^ co1i))
    (co2x0 : cell m (fp + 28) = fp + 29)
    (co2x1 : cell m (fp + 34) = fp + 35)
    (co2x2 : cell m (fp + 35) = cell m (fp + 25))
    (co2x3 : ef m (fp + 29) = EF.ofBase (cell m (cell m (fp + 34))) + ef m (cell m (fp + 12)))
    (co2x4 : ef m (fp + 36) = ef m (cell m (fp + 2)) * ef m (cell m (fp + 28)))
    (co2x5 : cell m (fp + 41) = fp + 42)
    (co2x6 : ef m (fp + 42) = ef m (fp + 20) + ef m (fp + 36))
    (co2x7 : cell m (fp + 41) = cell m (fp + 4)) :
    Spec m fp := by
  obtain ⟨n, hn, h3, e10⟩ := pos inv c0x0 c0x1 co co0x1
  obtain ⟨n', hn', h3', hv⟩ := co0k
  have en : co1i = n :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (co1a.symm.trans e10)
  have en' : n' = n :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (h3'.symm.trans (co0x5.trans e10))
  rw [en] at co1t
  rw [en', co1x0, co0x4, co0x0] at hv
  rw [← co1x2, h32, co1x1] at co1x3
  have a : ef m (fp + 14) = 1 - ef m (cell m (fp + 2)) := eq_sub_of_add_eq' co1x3.symm
  refine ⟨n + 1, by omega, h3, ?_⟩
  rw [← co2x7, co2x5, co2x6, co1x4, co1x1, a, co2x4, co2x0, co2x3, co2x1, co2x2, co1t, hv]
  rfl

end MleIota

end ZkGuest
