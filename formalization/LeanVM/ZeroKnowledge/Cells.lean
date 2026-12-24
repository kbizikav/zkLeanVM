module

public import LeanVM.ZeroKnowledge.Piop
public import LeanVM.Fs.Zk
public import LeanVM.Layout
public import LeanVM.Whir.ZkSound

@[expose] public section

/-!
# A pad in the committed table

Relate the prover's dot product on eight consecutive cells to the multilinear
map used for uniformity and the verifier's weighted sum over the entire table.
-/

namespace LeanVM.ZeroKnowledge.Pad

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs

theorem dot (q : Point) (c : Cells) :
    Verifier.dotProduct (evalEq [q.1, q.2.1, q.2.2]) (List.ofFn fun i => EF.ofBase (c i)) =
      eval q c :=
  dotProduct_evalEq _ _ List.length_ofFn

theorem committed (q : Point) (c : Cells) {t : List F} {n first j : ℕ}
    (ht : t.length = 2 ^ n) (aligned : first % 8 = 0)
    (block : (t.drop (first + j * 8)).take 8 = List.ofFn c) :
    padAt first [q.1, q.2.1, q.2.2] n (t.map EF.ofBase) j = eval q c := by
  let s : SparseStatement := ⟨n, [q.1, q.2.1, q.2.2], [], false⟩
  let sel := first / 8 + j
  have offset : sel * 8 = first + j * 8 := by unfold sel; omega
  have len := congrArg List.length block
  rw [List.length_take, List.length_drop, List.length_ofFn] at len
  change min 8 (t.length - (first + j * 8)) = 8 at len
  have bound : (sel + 1) * 8 ≤ t.length := by omega
  have hn : 3 ≤ n := by
    by_contra h
    have : 2 ^ n ≤ 4 := Nat.pow_le_pow_right (by decide) (show n ≤ 2 by omega)
    omega
  have hsel : sel < 2 ^ (n - 3) := by
    have h : 2 ^ n = 2 ^ (n - 3) * 8 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add]
      rfl
    omega
  have hl : (t.map EF.ofBase).length = 2 ^ s.totalNumVariables := by rw [List.length_map, ht]
  refine Eq.trans ?_ ((cubeSum_weightAt (s := s) (sel := sel) hl hn hsel).trans ?_)
  · refine cubeSum_congr fun y _ hy => ?_
    change (Whir.stmtTerm (s, sel, 0) 1).evaluate y * _ = _
    rw [Whir.stmtTerm_evaluate _ _ _ hy, one_mul]
  · change evalMultilinearByEvals (blockAt (t.map EF.ofBase) 3 sel) _ = _
    rw [← take_drop_eq_blockAt (by rw [List.length_map]; exact bound)]
    change evalMultilinearByEvals (((t.map EF.ofBase).drop (sel * 8)).take 8) _ = _
    rw [offset, ← List.map_drop, ← List.map_take, block, List.map_ofFn]
    rfl

end LeanVM.ZeroKnowledge.Pad

namespace LeanVM.ZeroKnowledge.Piop

open LeanVMStatement LeanVM.Fs

variable {s : Shape} {A : Type}

/-- The allocation order of the line directions, sealed coefficients and round masks.
A round's constant occupies the first slot of its block. -/
def blocks (r : Coins s A) : List A :=
  let line := fun {n d : ℕ} (x : Line.Coins n d A) => List.ofFn x.1 ++ List.ofFn x.2
  let batch := fun {n d : ℕ} (x : Batch.Coins n d A) =>
    (List.finRange n).flatMap fun i => x.2 i :: List.ofFn (x.1 i)
  let (top, layers, sealed, air, columns) := r
  line top ++ ((List.finRange s.layers).flatMap fun i =>
    batch (layers i).1 ++ line (layers i).2) ++ List.ofFn sealed ++ batch air ++ line columns

/-- Evaluating first and flattening first agree on every pad index. -/
theorem blocks_pads (q : Pad.Point) (cells : Coins s Pad.Cells) :
    blocks (pads s q cells) = (blocks cells).map (Pad.eval q) := by
  have hv {n} (x : Vec n Pad.Cells) :
      List.ofFn (vecPads q n x) = List.ofFn (fun i => Pad.eval q (x i)) := rfl
  have he {n} (x : Vec n Pad.Cells) (i) : vecPads q n x i = Pad.eval q (x i) := rfl
  simp only [blocks, pads, linePads, batchPads, Prod.map_fst, Prod.map_snd, hv, he,
    List.map_append, List.map_flatMap, List.map_ofFn, List.map_cons, Function.comp_def, Pi.map_apply]

/-- The unused suffix of the rounded pad region can be fixed arbitrarily. -/
def stack (data unused : List F) (cells : Coins s Pad.Cells) : List F :=
  data ++ ((blocks cells).flatMap List.ofFn ++ unused)

private theorem chunk (unused : List F) (bs : List Pad.Cells) (j : ℕ) (hj : j < bs.length) :
    (((bs.flatMap List.ofFn ++ unused).drop (j * 8)).take 8) = List.ofFn bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    rw [List.flatMap_cons, List.append_assoc]
    have hb : (List.ofFn b).length = 8 := List.length_ofFn
    cases j with
    | zero =>
      rw [Nat.zero_mul, List.drop_zero, ← hb, List.take_append_length]
      rfl
    | succ j =>
      rw [show (j + 1) * 8 = (List.ofFn b).length + j * 8 by omega, List.drop_length_add_append]
      exact ih j (by simpa using hj)

/-- The weighted query on the full table selects precisely the pad spent at index j. -/
theorem stack_pad (q : Pad.Point) (data unused : List F) (cells : Coins s Pad.Cells)
    {n : ℕ} (ht : (stack data unused cells).length = 2 ^ n) (ha : data.length % 8 = 0)
    (j : ℕ) (hj : j < (blocks (pads s q cells)).length) :
    padAt data.length [q.1, q.2.1, q.2.2] n ((stack data unused cells).map EF.ofBase) j =
      (blocks (pads s q cells))[j] := by
  simp only [blocks_pads, List.length_map, List.getElem_map] at hj ⊢
  apply Pad.committed _ _ ht ha
  rw [stack, List.drop_length_add_append]
  exact chunk _ _ _ hj

end LeanVM.ZeroKnowledge.Piop
