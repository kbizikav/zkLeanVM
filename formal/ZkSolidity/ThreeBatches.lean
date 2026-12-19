module

public import ZkSolidity.Opening
public import ZkSolidity.BatchSize

@[expose] public section

namespace ZkSolidity.Merkle

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

-- BEGIN solc (tools/gen_solidity.py)
def highestBit (x : Nat) : Nat :=
  [16, 8, 4, 2, 1].foldl (fun k n => if x >>> k > 2^n - 1 then k ||| n else k) 0

def stride (height width : Nat) (indices : List Nat) : Nat :=
  let keys := distinct indices
  let internalNodes := (keys.zip keys.tail).foldl
    (fun count (a,b) => count + highestBit (b ^^^ a)) height
  keys.length * (width * 4) + (internalNodes + 1 - keys.length) * 30
-- END solc

/-- The three projections of walk3 start one stride apart. The contract
checks one final cursor for all three. -/
def openThreeBatches (hash : Hash) (a b c : List F) (height : Nat) (indices : List Nat)
    (factor : Nat) (point : List EF) : Action (List EF × List EF × List EF) := fun s => do
  let width := 2 ^ factor
  let n := stride height width indices
  guard (3*n ≤ s.bytes.length)
  let (x, rest) ← (batch hash a width height indices).run s.bytes
  let (y, _) ← (batch hash b width height indices).run (s.bytes.drop n)
  let (z, _) ← (batch hash c width height indices).run (s.bytes.drop (2*n))
  guard (rest.length + n = s.bytes.length)
  let tr := {s.tr with openings := s.tr.openings ++ x ++ y ++ z}
  let fold := foldLeaf true point
  pure ((x.map fold, y.map fold, z.map fold), ⟨tr, s.bytes.drop (3*n)⟩)

def serial (hash : Hash) (a b c : List F) (height : Nat) (indices : List Nat)
    (factor : Nat) (point : List EF) : Action (List EF × List EF × List EF) := do
  let x ← openBatch hash a height indices true factor point
  let y ← openBatch hash b height indices true factor point
  let z ← openBatch hash c height indices true factor point
  pure (x,y,z)

/-- The cursor equality suffices for soundness, independently of the
formula used to predict the stride. -/
theorem serialize {hash : Hash} {a b c : List F} {height factor : Nat}
    {indices : List Nat} {point : List EF} {s t : State} {v : List EF × List EF × List EF}
    (run : (openThreeBatches hash a b c height indices factor point).run s = some (v, t)) :
    (serial hash a b c height indices factor point).run s = some (v, t) := by
  simp only [openThreeBatches, StateT.run, Option.bind_eq_bind] at run
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨x, u⟩, hx, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨y, w⟩, hy, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨z, r⟩, hz, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨checkResult, stop, ret⟩ := Option.bind_eq_some_iff.mp run
  let n := stride height (2 ^ factor) indices
  change (guard (u.length + n = s.bytes.length) : Option Unit) = some checkResult at stop
  have done : u.length + n = s.bytes.length := by
    by_cases h : u.length + n = s.bytes.length
    · exact h
    · simp only [guard, h, ↓reduceIte] at stop
      cases stop
  have size := Nat.add_left_cancel ((batch_bytes hx).length.trans done.symm)
  have hu : u = s.bytes.drop n := by rw [(batch_bytes hx).rest, size]
  have hw : w = s.bytes.drop (2*n) := by rw [(batch_bytes hy).rest, size, List.drop_drop, Nat.two_mul]
  have hr : r = s.bytes.drop (3*n) := by
    rw [(batch_bytes hz).rest, size, List.drop_drop]
    congr 1
    omega
  cases ret
  have replay (root : List F) (tr : KState) (bytes rest : Bytes) (paths : List MerkleOpening)
      (ok : (batch hash root (2 ^ factor) height indices).run bytes = some (paths, rest)) :
      (openBatch hash root height indices true factor point).run ⟨tr, bytes⟩ =
        some (paths.map (foldLeaf true point), ⟨{tr with openings := tr.openings ++ paths}, rest⟩) := by
    change Option.bind _ _ = _
    simp only [↓reduceIte, Nat.one_mul, ok]
    rfl
  unfold serial
  apply run_bind_iff.mpr
  refine ⟨_, _, replay a s.tr _ _ _ hx, ?_⟩
  rw [hu]
  apply run_bind_iff.mpr
  refine ⟨_, _, replay b _ _ _ _ hy, ?_⟩
  rw [hw]
  apply run_bind_iff.mpr
  refine ⟨_, _, replay c _ _ _ _ hz, ?_⟩
  rw [hr]
  rfl

end ZkSolidity.Merkle
