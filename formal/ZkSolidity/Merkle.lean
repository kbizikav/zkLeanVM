module

public import ZkSolidity.Replay
public import ZkSolidity.Digest
public import ZkSolidity.SortedKeys

@[expose] public section

/-!
# Compressed Merkle openings (codec 1)

`LeanVmMerkle` hashes each distinct row once. A pair of adjacent siblings needs
no proof bytes. For an unpaired entry the next 30 bytes give the sibling.
The lists on a node record the paths of its descendants as the walk proceeds.
Neither node pairing nor the root check consults those lists.
-/

namespace ZkSolidity.Merkle

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

structure Row where
  index : Nat
  opening : MerkleOpening

structure Node where
  key : Nat
  digest : List F
  rows : List Row

def leafHash (hash : Hash) (xs : List F) : List F :=
  encode240 (hash (0 :: xs.flatMap beBytes))

def parentHash (hash : Hash) (left right : List F) : List F :=
  let l := (decode240 left).getD []
  let r := (decode240 right).getD []
  encode240 (hash (1 :: l ++ r))

def step (hash : Hash) (pos : List F × Nat) (sibling : List F) : List F × Nat :=
  ((if pos.2 % 2 = 0 then parentHash hash pos.1 sibling else parentHash hash sibling pos.1),
    pos.2 / 2)

def node (hash : Hash) (index : Nat) (values : List F) : Node :=
  ⟨index, leafHash hash values, [⟨index, ⟨values, []⟩⟩]⟩

def extend (sibling : List F) (r : Row) : Row :=
  ⟨r.index, ⟨r.opening.leafData, r.opening.path ++ [sibling]⟩⟩

def pair (hash : Hash) (l r : Node) : Node :=
  ⟨l.key / 2, parentHash hash l.digest r.digest,
    l.rows.map (extend r.digest) ++ r.rows.map (extend l.digest)⟩

def alone (hash : Hash) (n : Node) (sibling : List F) : Node :=
  ⟨n.key / 2, (step hash (n.digest, n.key) sibling).1, n.rows.map (extend sibling)⟩

def adjacent (left right : Nat) : Bool := left % 2 == 0 && right == left + 1

def siblings (l r : Node) : Bool := adjacent l.key r.key

abbrev Bytes := List UInt8
abbrev Reader := StateT Bytes Option

/-- The transcript uses little-endian cells. Opening rows use big-endian cells. -/
def readField : Reader F
  | a :: b :: c :: d :: bs =>
    let x := 16777216 * a.toNat + 65536 * b.toNat + 256 * c.toNat + d.toNat
    if h : x < P then some (⟨x, h⟩, bs) else none
  | _ => none

def readSibling : Reader (List F) := fun bytes =>
  let d := bytes.take 30
  if d.length == 30 then some (encode240 d, bytes.drop 30) else none

def readRow (hash : Hash) (width index : Nat) : Reader Node := do
  let values ← (List.range width).mapM fun _ => readField
  pure (node hash index values)

def level (hash : Hash) : List Node → Reader (List Node)
  | [] => pure []
  | [l] => do pure [alone hash l (← readSibling)]
  | l :: r :: rest => do
    if siblings l r then
      pure (pair hash l r :: (← level hash rest))
    else
      let sib ← readSibling
      pure (alone hash l sib :: (← level hash (r :: rest)))

def walk (hash : Hash) : Nat → List Node → Reader (List Node)
  | 0, ns => pure ns
  | d + 1, ns => do walk hash d (← level hash ns)

def atIndex (rows : List Row) (i : Nat) : Option MerkleOpening :=
  (rows.find? fun r => r.index == i).map Row.opening

def rooted (hash : Hash) (root : List F) (width height : Nat) (indices : List Nat) :
    Reader (List Row) := do
  guard (height < 31 && !indices.isEmpty && indices.length < 65536 && indices.all (· < 2 ^ height))
  let keys := distinct indices
  let rows ← keys.mapM (readRow hash width)
  let [top] ← walk hash height rows | failure
  guard (top.key == 0 && Digest.same top.digest root)
  pure top.rows

def batch (hash : Hash) (root : List F) (width height : Nat) (indices : List Nat) :
    Reader (List MerkleOpening) := do
  let rows ← rooted hash root width height indices
  let some paths := indices.mapM (atIndex rows) | failure
  pure paths

end ZkSolidity.Merkle
