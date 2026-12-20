module

public import LeanVM.Vm.PoseidonStep

@[expose] public section

/-!
# The Poseidon table's constraints, round by round

The table's constraints without their loops (`Pos.constraints_eq`): the first four full rounds
against two blocks of columns, the twenty partial rounds' cubes against a column each, the
partial rounds being on the sparse factors of the MDS matrix (`Pos.sp`), two full rounds against
a block, and the outputs.
-/

namespace LeanVM.Vm

open LeanVMStatement LeanVMStatement.Verifier LeanVMStatement.Verifier.PoseidonAir LeanVM.Logup

/-- A state after `n` steps. -/
def iter {σ : Type} (h : ℕ → σ → σ) (s0 : σ) : ℕ → σ
  | 0 => s0
  | n + 1 => h n (iter h s0 n)

/-- A loop that adds constraints and steps a state. -/
theorem foldl_emit {σ : Type} (F : List EF × σ → ℕ → List EF × σ) (g : ℕ → σ → List EF)
    (h : ℕ → σ → σ) (hF : ∀ p r, F p r = (p.1 ++ g r p.2, h r p.2)) (cs0 : List EF) (s0 : σ)
    (n : ℕ) :
    (List.range' 0 n).foldl F (cs0, s0)
      = (cs0 ++ (List.range n).flatMap fun r => g r (iter h s0 r), iter h s0 n) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, hF]
    simp [List.range_succ, iter]

/-- A loop that adds constraints. -/
theorem foldl_append_emit (F : List EF → ℕ → List EF) (g : ℕ → List EF)
    (hF : ∀ s r, F s r = s ++ g r) (cs0 : List EF) (n : ℕ) :
    (List.range' 0 n).foldl F cs0 = cs0 ++ (List.range n).flatMap g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, hF]
    simp [List.range_succ]

namespace Pos

/-- `n` cells of a row. -/
def slice (f : List EF) (start n : ℕ) : List EF := (List.range n).map fun i => f.getD (start + i) 0

/-- A partial round's cube, with the round's constant. -/
def first (f : List EF) (r : ℕ) : EF :=
  if r < 19 then f.getD (58 + r) 0 + const (sparseScalarRoundConstants.getD r 0)
  else f.getD (58 + r) 0

/-- A partial round on the sparse factors. -/
def spStep (f : List EF) (r : ℕ) (s : List EF) : List EF :=
  Verifier.dotProduct (first f r :: s.drop 1) (row (sparseFirstRow.getD r [])) ::
    List.zipWith (fun x vi => x + first f r * vi) (s.drop 1) (row (sparseV.getD r []))

/-- The state the partial rounds start from. -/
def spInit (s : List EF) : List EF :=
  sparseMI.map fun r =>
    Verifier.dotProduct (List.zipWith (· + ·) s (row sparseFirstRoundConstants)) (row r)

/-- The state before the first full rounds' pair `r`: the inputs, then a block of columns. -/
def blk (f : List EF) : ℕ → List EF :=
  iter (fun r _ => slice f (26 + 16 * r) 16) (slice f 10 16)

/-- The state before partial round `r`. -/
def sp (f : List EF) : ℕ → List EF := iter (spStep f) (spInit (blk f 2))

/-- The state after the last full round. -/
def last (f : List EF) : List EF := fullRound (fullRound (slice f 78 16) 26) 27

/-- The outputs' two constraints for an index. -/
def outs (f : List EF) (i : ℕ) : List EF :=
  [if i < 4 then
      (last f).getD i 0 + (1 - f.getD 9 0) * (slice f 10 16).getD i 0 - (slice f 94 8).getD i 0
    else (1 - f.getD 3 0) * ((last f).getD i 0 + (1 - f.getD 9 0) * (slice f 10 16).getD i 0
      - (slice f 94 8).getD i 0),
    (1 - f.getD 4 0 - f.getD 3 0) * ((last f).getD (i + 8) 0 - (slice f 102 8).getD i 0)]

/-- The constraints, but the bus's two columns. -/
def rest (f : List EF) : List EF :=
  [f.getD 0 0, f.getD 3 0, f.getD 4 0, f.getD 5 0, f.getD 9 0].map (fun x => x * (1 - x)) ++
  ([f.getD 9 0 * f.getD 3 0, f.getD 4 0 * f.getD 3 0,
    (1 - f.getD 9 0) * (1 - f.getD 4 0) * (1 - f.getD 3 0),
    f.getD 5 0 * (f.getD 6 0 - f.getD 7 0), (1 - f.getD 5 0) * (Pos.nuA f - f.getD 7 0)] ++
  ((List.range 2).flatMap (fun r => List.zipWith (· - ·)
    (fullRound (fullRound (blk f r) (2 * r)) (2 * r + 1)) (slice f (26 + 16 * r) 16)) ++
  ((List.range 20).flatMap (fun r => [cube ((sp f r).headD 0) - f.getD (58 + r) 0]) ++
  (List.zipWith (· - ·) (fullRound (fullRound (sp f 20) 24) 25) (slice f 78 16) ++
  (List.range 8).flatMap (outs f)))))

/-- The first loop's body: two full rounds against a block of columns. -/
def F1 (f : List EF) (p : List EF × List EF) (r : ℕ) : List EF × List EF :=
  (p.1 ++ List.zipWith (· - ·) (fullRound (fullRound p.2 (2 * r)) (2 * r + 1))
    (slice f (26 + 16 * r) 16), slice f (26 + 16 * r) 16)

/-- The second loop's body: a partial round. -/
def F2 (f : List EF) (p : List EF × List EF) (r : ℕ) : List EF × List EF :=
  (p.1 ++ [cube (p.2.headD 0) - f.getD (58 + r) 0], spStep f r p.2)

/-- The constraints before the loops. -/
def head (f b : List EF) : List EF :=
  busColumns (f.getD 0 0) (Pos.ds f) [Pos.nuA f, f.getD 1 0, f.getD 2 0] b ++
  [f.getD 0 0, f.getD 3 0, f.getD 4 0, f.getD 5 0, f.getD 9 0].map (fun x => x * (1 - x)) ++
  [f.getD 9 0 * f.getD 3 0, f.getD 4 0 * f.getD 3 0,
    (1 - f.getD 9 0) * (1 - f.getD 4 0) * (1 - f.getD 3 0),
    f.getD 5 0 * (f.getD 6 0 - f.getD 7 0), (1 - f.getD 5 0) * (Pos.nuA f - f.getD 7 0)]

/-- The constraints, their loops as folds. -/
def folded (f b : List EF) : List EF :=
  let p1 := (List.range' 0 2).foldl (F1 f) (head f b, slice f 10 16)
  let p2 := (List.range' 0 20).foldl (F2 f) (p1.1, spInit p1.2)
  (List.range' 0 8).foldl (fun s i => s ++ outs f i)
    (p2.1 ++ List.zipWith (· - ·) (fullRound (fullRound p2.2 24) 25) (slice f 78 16))

theorem constraints_fold (f n b : List EF) : poseidonConstraints f n b = folded f b := by
  simp only [poseidonConstraints, Id.run, bind, pure, forIn_range_eq]
  rfl

/-- **The Poseidon table's constraints, without their loops.** -/
theorem constraints_eq (f n b : List EF) :
    poseidonConstraints f n b
      = busColumns (f.getD 0 0) (Pos.ds f) [Pos.nuA f, f.getD 1 0, f.getD 2 0] b ++ rest f := by
  rw [constraints_fold]
  simp only [folded]
  rw [foldl_emit (F1 f)
      (fun r s => List.zipWith (· - ·) (fullRound (fullRound s (2 * r)) (2 * r + 1))
        (slice f (26 + 16 * r) 16))
      (fun r _ => slice f (26 + 16 * r) 16) (fun p r => rfl),
    foldl_emit (F2 f) (fun r s => [cube (s.headD 0) - f.getD (58 + r) 0]) (spStep f)
      (fun p r => rfl),
    foldl_append_emit _ (outs f) (fun s r => rfl)]
  simp only [rest, head, List.append_assoc]
  rfl

end Pos

end LeanVM.Vm
