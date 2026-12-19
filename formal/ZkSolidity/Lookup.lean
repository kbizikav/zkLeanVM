module

public import ZkSolidity.Input

@[expose] public section

/-!
# Numerators and denominators in LeanVmGroupedLogUp.fractions

The optimized Yul branch specifications in ZkEvm.FractionLow and
ZkEvm.FractionHigh use these same definitions. Their indices are the
ones before the reference expands a bytecode row into thirteen columns.
-/

namespace ZkSolidity.Lookup

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

def fractionCount (kind : BitVec 256) : Nat :=
  if kind < 2#256 then 8 else if kind = 2#256 then 5 else if kind = 3#256 then 16 else 33

/-- A memory or bytecode section's numerator `i`: less the multiplicity. -/
def lowNum (fs : List EF) (i : Nat) : EF := 0 - fs.getD (2 * i + 1) 0

/-- A memory or bytecode section's denominator `i`, as the Lean verifier's `Section.fractions`
writes it. -/
def lowDen (kind : BitVec 256) (height : Nat) (pt fs bs : List EF) (gamma : EF) (i : Nat) : EF :=
  if kind = 0 then
    gamma - (bs.getD 0 0 * (mleOfIndex pt + const (i * 2 ^ height)) +
      bs.getD 1 0 * fs.getD (2 * i) 0 + bs.getD 15 0 * const 1)
  else
    gamma - (bs.getD 12 0 * (mleOfIndex pt + const (i * 2 ^ height)) + bs.getD 15 0 * const 2 +
      fs.getD (2 * i) 0)

/-- The address a table's lookup `i` (from 1) reads at, as the contract writes it. -/
def lookupAddr (kind : BitVec 256) (fs : List EF) (i : Nat) : EF :=
  if kind = 2#256 then fs.getD (i) 0
  else if kind = 3#256 then
    fs.getD (if (i - 1) / 5 = 0 then 6 else if (i - 1) / 5 = 1 then 7 else 13) 0 + const ((i - 1) % 5)
  else if i ≤ 4 then fs.getD 7 0 + const (i - 1)
  else if i ≤ 8 then fs.getD 8 0 + const (i - 5)
  else if i ≤ 16 then fs.getD 1 0 + const (i - 9)
  else fs.getD 2 0 + const (i - 17)

/-- The value a table's lookup `i` (from 1) reads, as the contract writes it. -/
def lookupVal (kind : BitVec 256) (fs : List EF) (i : Nat) : EF :=
  if kind = 2#256 then fs.getD (i + 3) 0
  else if kind = 3#256 then fs.getD (14 + (i - 1) / 5 * 5 + (i - 1) % 5) 0
  else if i ≤ 16 then fs.getD (9 + i) 0
  else fs.getD (77 + i) 0

/-- The fingerprint of a table's lookup `i` (from 1): the execution table's first is its
instruction in the bytecode, the others are memory reads. -/
def lookupFp (kind : BitVec 256) (fs bs : List EF) (i : Nat) : EF :=
  if kind = 2#256 ∧ i = 1 then
    bs.getD 12 0 * fs.getD 0 0 + const 2 * bs.getD 15 0 +
      sum ((List.range 12).map fun k => bs.getD (k) 0 * fs.getD (8 + k) 0)
  else bs.getD 0 0 * lookupAddr kind fs i + bs.getD 1 0 * lookupVal kind fs i + bs.getD 15 0

def tableNum (kind : BitVec 256) (air : List EF) (i : Nat) : EF :=
  if i = 0 then (if kind = 2#256 then air.getD 0 0 else 0 - air.getD 0 0) else 1

def tableDen (kind : BitVec 256) (fs bs air : List EF) (γ : EF) (i : Nat) : EF :=
  γ - if i = 0 then air.getD 1 0 else lookupFp kind fs bs i

def low (kind height : Nat) (pt fs bs : List EF) (gamma : EF) : List (EF × EF) :=
  (List.range 8).map fun i =>
    (lowNum fs i, lowDen (BitVec.ofNat 256 kind) height pt fs bs gamma i)

def high (kind : Nat) (flat beta air : List EF) (gamma : EF) : List (EF × EF) :=
  let k := BitVec.ofNat 256 kind
  (List.range (fractionCount k)).map fun i => (tableNum k air i, tableDen k flat beta air gamma i)


def fractions (kind height : Nat) (point f beta air : List EF) (gamma : EF) : List (EF × EF) :=
  if kind < 2 then low kind height point f beta gamma else high kind f beta air gamma

end ZkSolidity.Lookup
