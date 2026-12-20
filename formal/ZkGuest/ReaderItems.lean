module
public import ZkGuest.ReaderLookup

@[expose] public section

/-! The lookup tuples selected by the host from previously read columns. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup

variable {m : Memory} {fp : F}

theorem lookup_zero (bus : Bus) (val : ℕ → EF) :
    lookupTuple bus 0 val = bus.cols.map val := by
  have cs : bus.columnsAt 0 = bus.cols := by
    unfold Bus.columnsAt
    cases bus.cols <;> simp
  unfold lookupTuple
  rw [cs]
  simp [show EF.ofBase (natToF 0) = (0 : EF) from rfl]
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map val) (List.zipIdx_map_fst 0 bus.cols)

theorem lookup_two (val : ℕ → EF) (a b n i : ℕ) :
    lookupTuple { domainSep := 1, cols := [a, b], nTerms := n } i val =
      [EF.ofBase (natToF i) + val a, val (b + i)] := by
  change [EF.ofBase (natToF i) + val a, 0 + val (b + i)] = _
  rw [zero_add]

def byColumn (t : Table) (vs : List EF) :=
  valOf LinearSem.id ((tableKeys t).zip vs)

theorem execution_keys : tableKeys executionTable =
    [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0, 2, 5, 3, 6, 4, 7] := by decide +kernel

theorem extension_keys : tableKeys extensionTable =
    [6, 14, 15, 16, 17, 18, 7, 19, 20, 21, 22, 23, 13, 24, 25, 26, 27, 28] := by decide +kernel

theorem poseidon_keys : tableKeys poseidonTable =
    [7, 10, 11, 12, 13, 8, 14, 15, 16, 17, 1, 18, 19, 20, 21, 22, 23, 24, 25, 2,
      94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] := by decide +kernel

def busPairs (a b n : ℕ) : List (Bus × ℕ) :=
  (List.range' 0 n).map fun i => ({ domainSep := 1, cols := [a, b], nTerms := n }, i)

theorem execution_terms : busTerms executionTable.buses.tail =
      [({ domainSep := 2, cols := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0] }, 0),
        ({ domainSep := 1, cols := [2, 5] }, 0), ({ domainSep := 1, cols := [3, 6] }, 0),
        ({ domainSep := 1, cols := [4, 7] }, 0)] := rfl

theorem extension_terms : busTerms extensionTable.buses.tail = busPairs 6 14 5 ++ busPairs 7 19 5 ++ busPairs 13 24 5 := rfl

theorem poseidon_terms : busTerms poseidonTable.buses.tail = busPairs 7 10 4 ++ busPairs 8 14 4 ++ busPairs 1 18 8 ++ busPairs 2 94 16 := rfl

private theorem of_zero : EF.ofBase (natToF 0) = (0 : EF) := rfl

end ZkGuest.Reader
