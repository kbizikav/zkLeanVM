module

public import LeanVMStatement.Field
public import LeanVMStatement.PoseidonConstants

@[expose] public section

/-!
# Poseidon1 on 16 KoalaBear elements

The permutation of the VM's `Poseidon16` precompile and of the Poseidon challenger and Merkle
trees: 4 full rounds, 20 partial rounds, 4 full rounds; a round adds its constants, cubes every
element (a partial round: the first only), and multiplies by the circulant MDS matrix whose first
column is `mdsColumn`.

The Rust computes the same function with the partial rounds' matrices factored
(`Poseidon1KoalaBear16::permute_generic`, `leanvm/crates/backend/koala-bear/src/
poseidon1_koalabear_16.rs`), and so does the Poseidon table's AIR; the form here is the Python
reference's (`leanvm/crates/lean_prover/python-verifier/primitives.py`, `Poseidon1.permute`).
-/

namespace LeanVMStatement.Poseidon

/-- The first column of the circulant MDS matrix (`MDS_CIRC_COL`). -/
def mdsColumn : Array Nat := #[1, 3, 13, 22, 67, 2, 15, 63, 101, 1, 2, 17, 11, 1, 51, 1]

def cube (x : F) : F := x * x * x

/-- `C s`, with `C i j = mdsColumn ((i - j) mod 16)`. -/
def mds (s : List F) : List F :=
  (List.range 16).map fun i =>
    (List.range 16).foldl
      (fun acc j => acc + natToF (mdsColumn[(i + 16 - j) % 16]!) * s.getD j 0) 0

/-- The state plus round `round`'s constants. -/
def addConstants (round : Nat) (s : List F) : List F :=
  (List.range 16).map fun i => s.getD i 0 + natToF (roundConstants[16 * round + i]!)

def fullRound (s : List F) (round : Nat) : List F :=
  mds ((addConstants round s).map cube)

def partialRound (s : List F) (round : Nat) : List F :=
  mds (match addConstants round s with
    | x :: rest => cube x :: rest
    | [] => [])

/-- The permutation, on a list of 16 elements. -/
def permute (s : List F) : List F :=
  let s := (List.range 4).foldl fullRound s
  let s := ((List.range 20).map (· + 4)).foldl partialRound s
  ((List.range 4).map (· + 24)).foldl fullRound s

/-- A known answer: the Python reference's output on `0, 1, ..., 15`. -/
example : (permute ((List.range 16).map natToF)).map (·.val) =
    [610090613, 935319874, 1893335292, 796792199, 356405232, 552237741, 55134556, 1215104204,
      1823723405, 1133298033, 1780633798, 1453946561, 710069176, 1128629550, 1917333254,
      1175481618] := by decide +kernel

end LeanVMStatement.Poseidon
