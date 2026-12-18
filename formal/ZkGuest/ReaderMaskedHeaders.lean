module

public import ZkGuest.ReaderMaskedGlobals
public import ZkGuest.ReaderMaskedRows

@[expose] public section

/-! Each of the three tables starts with an independent numerator and denominator. The guest keeps their pointers for the later AIR checks. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup

structure Section where
  table : ℕ
  height : ℕ
  block : ℕ
  index : ℕ
  num : ℕ
  den : ℕ
  counter : F
  next : F
  before : EF → EF × EF
  initial : Partial
  numWeight : EF

def execution (m : Memory) (fp : F) : Section :=
  ⟨0, 19, 3, 1277, 10524, 10551, cell m (fp + 9767), cell m (fp + 10554),
   fun t => tally m fp t 9773 9783 9838 9612,
   partialAt m fp 10518 (fieldAt m fp 10533) 10560 10570, ef m (fp + 10544)⟩

def extension (m : Memory) (fp : F) : Section :=
  ⟨1, 18, 16, 1298, 11110, 11137, cell m (fp + 11023), cell m (fp + 11140),
   fun t => tally m fp t 11049 10544 11082 11098,
   partialAt m fp 11103 (fieldAt m fp 11119) 11146 11156, ef m (fp + 11130)⟩

def permutation (m : Memory) (fp : F) : Section :=
  ⟨2, 15, 256, 1318, 12568, 12595, cell m (fp + 12473), cell m (fp + 12598),
   fun t => tally m fp t 12507 11130 12540 12556,
   partialAt m fp 12561 (fieldAt m fp 12577) 12604 12614, ef m (fp + 12588)⟩

def coefficient (m : Memory) (fp : F) (s : Section) :=
  prefAt (point m fp) 24 (s.block * 2 ^ s.height) s.height

def firstTerm (m : Memory) (fp : F) (s : Section) (t : EF) :=
  (coefficient m fp s * sample m fp t s.index s.num,
   coefficient m fp s * sample m fp t (s.index + 1) s.den)

def directory (m : Memory) (fp : F) (s : Section) : Prop :=
  cell m (fp + natToF (9843 + s.table)) = cell m (fp + natToF s.num) ∧
  cell m (fp + natToF (9846 + s.table)) = MaskedLayer.atPad (cell m (fp + 123)) s.index ∧
  cell m (fp + natToF (9849 + s.table)) = cell m (fp + natToF s.den) ∧
  cell m (fp + natToF (9852 + s.table)) = MaskedLayer.atPad (cell m (fp + 123)) (s.index + 1) ∧
  cell m (fp + natToF (9855 + s.table)) =
    cell m (fp + 9542) + natToF (5 * (24 - s.height))

def Head (m : Memory) (fp : F) (s : Section) : Prop :=
  s.initial.offset = natToF (s.block * 2 ^ s.height) ∧
  (cell m (fp + 9831) = cell m (fp + 9542) + 25 →
    s.counter = natToF s.index → s.next = natToF (s.index + 2) ∧ directory m fp s ∧
    ∀ t, s.initial.eval t s.numWeight = s.before t + firstTerm m fp s t)

abbrev Precompile.Post (π : List F → List F) (m : Memory) (start stop : ℕ)
    (slots : List ℕ) (sectionAt : Memory → F → Section) (fp : F) :=
  MaskedInput.Post π m start stop slots fp ∧ Head m fp (sectionAt m fp)

variable {m : Memory} {fp : F}

theorem accumulate (s : Section) (v u w z p : EF)
    (eq : ∀ t, s.before t = (v - t * u, w - t * z))
    (select : p = coefficient m fp s)
    (nc : s.initial.num = v + p * fieldAt m fp s.num)
    (nw : s.numWeight = u + p * pad m (cell m (fp + 123)) s.index)
    (dc : s.initial.den = w + p * fieldAt m fp s.den)
    (dw : s.initial.mask = z + p * pad m (cell m (fp + 123)) (s.index + 1))
    (t : EF) : s.initial.eval t s.numWeight = s.before t + firstTerm m fp s t := by
  rw [Partial.eval, eq, nc, nw, dc, dw, select, firstTerm, Prod.mk_add_mk, sample, sample,
    scale, scale]
  apply Prod.ext <;> dsimp only <;> ring

end ZkGuest.Reader.Masked
