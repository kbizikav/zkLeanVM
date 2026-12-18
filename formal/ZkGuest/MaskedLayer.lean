module

public import ZkGuest.MaskedSum
public import ZkGuest.Dot

@[expose] public section

/-! Each masked GKR layer uses one sumcheck row per coordinate and a six-pad line. The two relations are interleaved in the ledger. -/

namespace ZkGuest.MaskedLayer

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

structure Row where
  fs : F
  point : F
  num : EF
  numWeight : EF
  den : EF
  denWeight : EF

def first (k : ℕ) : ℕ := 96 + 2 * (k * (k - 1) - 20) + 6 * (k - 5)

def atPad (a : F) (i : ℕ) := a + natToF (5 * i)

def check (m : Memory) (v : F) (alpha : EF) :=
  ef m v * ef m (v + 15) + ef m (v + 5) * ef m (v + 10) +
    ef m (v + 10) * ef m (v + 15) * alpha

variable (π : List F → List F) (m : Memory)

def Post (k : ℕ) (x y : Row) (fp : F) : Prop :=
  let line := first k + 4 * k
  let index := 2 * (k - 5)
  let pads := cell m (fp + 3)
  let rc := cell m (fp + 4)
  let rw := cell m (fp + 5)
  let beta := y.fs + 8
  ∃ (s f st coeff v pow table : F) (constraint : EF),
    Pos π m x.fs 8 s false none true ∧ cell m (s + 16) = cell m (x.fs + 16) ∧
    MaskedSum.Post π m 3 f ∧
    cell m (f + 2) = s ∧ cell m (f + 3) = natToF k ∧
    ef m (cell m (f + 4)) = x.num + ef m (s + 8) * x.den ∧
    ef m (cell m (f + 5)) = x.numWeight + ef m (s + 8) * x.denWeight ∧
    cell m (f + 6) = natToF (2 ^ (k - 1)) ∧ cell m (f + 7) = atPad pads (first k) ∧
    cell m (f + 8) = y.point ∧ cell m (f + 9) = atPad rc index ∧
    cell m (f + 10) = atPad rw index ∧
    Receipt π m 2 (cell m (f + 11)) st coeff ∧
    (∀ i, 10 ≤ i → i < 16 → cell m (coeff + natToF i) = 0) ∧
    Receipt π m 3 st y.fs v ∧ (∀ i, 20 ≤ i → i < 24 → cell m (v + natToF i) = 0) ∧
    Powers m 3 (st + 8) pow ∧
    check m v (ef m (s + 8)) = dotSum m false coeff (pow + 5) 2 + constraint ∧
    ef m (cell m (f + 12)) = eqProd m false x.point y.point k * constraint +
      ef m (atPad rc (index + 1)) ∧
    ef m (atPad rw (index + 1)) = ef m (cell m (f + 13)) +
      eqProd m false x.point y.point k * dotSum m false (atPad pads (line + 4)) (pow + 5) 2 ∧
    EqTable m 1 beta table ∧
    y.num = dotSum m false v table 2 ∧ y.den = dotSum m false (v + 10) table 2 ∧
    y.numWeight = ef m (st + 8) * dotSum m false (atPad pads line) table 2 ∧
    y.denWeight = ef m (st + 8) * dotSum m false (atPad pads (line + 2)) table 2 ∧
    ef m (y.point + natToF (5 * k)) = ef m beta

def Chain (fp : F) (k : ℕ) : ℕ → Row → Row → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, Post π m k x z fp ∧ Chain fp (k + 1) n z y

end ZkGuest.MaskedLayer
