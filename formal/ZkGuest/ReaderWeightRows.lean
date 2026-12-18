module

public import ZkGuest.ReaderSparseSum

@[expose] public section

/-! The GKR term uses the last coordinates. The AIR terms use the prefix of the guest's reversed point. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp p g y v : F} {opened : F → Prop}

theorem tail_point (p : F) (n h : ℕ) (le : h ≤ n) {q : F}
    (addr : q = p + natToF (5 * (n - h))) :
    lastN (efs m p n) h = efs m q h := by
  have eq := last_efs m p (n - h) h
  rw [Nat.sub_add_cancel le, ← addr] at eq
  exact eq

theorem table_rows (p : F) (d h : ℕ) (le : h ≤ d) :
    (lastN (efs m p d).reverse h).reverse = efs m p h := by
  rw [lastN, List.length_reverse, length_efs, split_row _ h le,
    List.reverse_append, List.drop_left' (by simp [length_efs]), List.reverse_reverse]

theorem table_memory (d : ℕ) (z r : F) (base h shift cols : ℕ) (ks : List ℕ) (le : h ≤ d)
    (bound : ∀ i ∈ ks, i ≤ cols - 1) (sh : shift ≤ cols)
    (sel : Selectors m v (efs m p (d + 6)) base (d + 6 - h) (cols - 1))
    (gkr : g = z + natToF (5 * (d + 5 - h)))
    (endPoint : y = p + natToF (5 * (d + 6 - h))) :
    tableWeights (d + 6) (efs m p (d + 6)) (efs m z (d + 5)) (efs m r d).reverse base h ks shift cols =
      (samples m v ks).map (· * eqProd m false g y h) ++
      (efs m v shift).map (· * nextMle (efs m r h) (efs m y h)) ++
      (efs m v cols).map (· * eqProd m false r y h) := by
  dsimp only [tableWeights, weighted]
  rw [table_rows r d h le, tail_point z (d + 5) h (by omega) gkr,
    tail_point _ (d + 6) h (by omega) endPoint, eq_extension, eq_extension,
    sel.sparse ks bound, sel.dense shift (by omega), sel.dense cols (by omega)]

theorem zero_register (p1 : Rec1.Post Poseidon.permute m fp) (zero : ef m 8 = 0) :
    fieldAt m fp 28 = 0 := by
  change ef m (cell m (fp + 28)) = 0
  rw [← (afterFacts p1 6).1, zero]

theorem Subtotal.next_row {frame addr dotAddr wt : F} {a b t : EF} {start stop : F} {h n : ℕ}
    (left : cell m (frame + 2) = g) (right : cell m (frame + 3) = y)
    (calcNext : NextMle m h (cell m (frame + 2)) (cell m (frame + 3)) (cell m (frame + 5)))
    (dest : cell m (frame + 5) = wt)
    (ptr : addr = dotAddr) (dot : ef m dotAddr = extVal m .dotProduct false start v 0 n)
    (mul : t = ef m addr * ef m wt) (add : b = a + t)
    (pos : 0 < n) (move : stop = start + natToF (5 * n)) :
    Subtotal m start stop a b
      ((efs m v n).map (· * nextMle (efs m g h) (efs m y h))) := by
  rw [NextMle, left, right, dest] at calcNext
  rw [ptr, calcNext] at mul
  exact (Subtotal.dense pos move dot).scale mul add

theorem Subtotal.current_row {frame addr dotAddr wt : F} {a b t : EF} {start stop : F} {h n : ℕ}
    (left : cell m (frame + 2) = g) (right : cell m (frame + 3) = y)
    (calcEq : ef m (cell m (frame + 5)) = eqProd m false (cell m (frame + 2)) (cell m (frame + 3)) h)
    (dest : cell m (frame + 5) = wt)
    (ptr : addr = dotAddr) (dot : ef m dotAddr = extVal m .dotProduct false start v 0 n)
    (mul : t = ef m addr * ef m wt) (add : b = a + t)
    (pos : 0 < n) (move : stop = start + natToF (5 * n)) :
    Subtotal m start stop a b ((efs m v n).map (· * eqProd m false g y h)) := by
  rw [left, right, dest] at calcEq
  rw [ptr, calcEq] at mul
  exact (Subtotal.dense pos move dot).scale mul add

end ZkGuest.Reader
