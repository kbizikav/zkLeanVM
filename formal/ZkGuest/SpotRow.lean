module

public import ZkGuest.RevealSums
public import ZkGuest.ReaderFinalQuery

@[expose] public section

/-! Each query compares the blinded rows with the sum of one short polynomial and four separately weighted switch polynomials. The same table of 199 powers serves all five lengths. -/

namespace ZkGuest.SpotRow

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Reader Whir Reader.Masked

variable (m : Memory) {p q v a b w dst : F} {n : ℕ}

def evaluate (ptr : F) (n : ℕ) (x : EF) := evalUnivariate (efs m ptr n) x

def Add.Post (fp : F) : Prop :=
  let atSlot := fun i => cell m (fp + i)
  ∀ x, evaluate m (atSlot 5) 41 x =
    evaluate m (atSlot 2) 41 x + evaluate m (atSlot 3) 41 x * ef m (atSlot 4)

theorem add (xs : ∀ i < 41, ef m (dst + natToF (5 * i)) =
    ef m (a + natToF (5 * i)) + ef m (b + natToF (5 * i)) * ef m w)
    (x : EF) : evaluate m dst 41 x = evaluate m a 41 x + evaluate m b 41 x * ef m w := by
  have eq : efs m dst 41 =
      List.zipWith (· + ·) (efs m a 41) ((efs m b 41).map (· * ef m w)) := by
    rw [efs, efs, efs, List.map_map, List.zipWith_map, List.zipWith_self]
    exact List.map_congr_left fun i hi => xs i (List.mem_range.mp hi)
  have eval (c : F) : evaluate m c 41 x = Verifier.dotProduct (powers x 41) (efs m c 41) :=
    (dotProduct_powers x _ _ (length_efs m c 41).le).symm
  rw [eval, eval, eval, eq, add_dot _ _ _ (by rw [List.length_map, length_efs, length_efs]),
    dotProduct_comm _ (_root_.List.map _ _), scaled, dotProduct_comm (efs m b 41)]

theorem eval (lo : 0 < n) (hi : n ≤ 199) (pw : BasePowers m a p 199)
    (dot : ef m v = extVal m .dotProduct true p q 0 n) :
    ef m v = evaluate m q n (EF.ofBase a) := by
  have pref : BasePowers m a p n := ⟨pw.1, fun j hj => pw.2 j (hj.trans_le hi)⟩
  rw [dotSum_of m lo dot, base_dot, base_powers pref, dotProduct_comm,
    dotProduct_powers _ _ _ (length_efs m q n).le]
  rfl

def dot (pw leaf : F) (k : ℕ) := Verifier.dotProduct (efs m pw k) (efs m leaf k)

theorem dot_row (lo : 0 < n) (read : ef m v = extVal m .dotProduct false p q 0 n) :
    ef m v = dot m q p n := by rw [dotSum_of m lo read, dot_ext, dot]

def lhs (pw short switches : F) (x : EF) :=
  evaluate m short 41 x +
  evaluate m (cell m switches) 199 x * ef m (pw + 30) +
  evaluate m (cell m (switches + 1)) 71 x * ef m (pw + 55) +
  evaluate m (cell m (switches + 2)) 60 x * ef m (pw + 80) +
  evaluate m (cell m (switches + 3)) 55 x * ef m (pw + 105)

def leaf (leaves i j : F) := cell m (cell m (leaves + i) + j)

def mask (pw leaves j : F) :=
  ef m 8 + dot m pw (cell m (cell m leaves + j)) 6 +
  dot m (pw + 30) (leaf m leaves 1 j) 5 +
  dot m (pw + 55) (leaf m leaves 2 j) 5 +
  dot m (pw + 80) (leaf m leaves 3 j) 5 +
  dot m (pw + 105) (leaf m leaves 4 j) 5

def check (pw blind leaves gamma pts short switches j : F) : Prop :=
  lhs m pw short switches (EF.ofBase (cell m (pts + j))) =
    (dot m pw (cell m (blind + j)) 26 + ef m gamma * mask m pw leaves j) * ef m 32

def turn (a : Fin 7 → F) := check m (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)

end ZkGuest.SpotRow
