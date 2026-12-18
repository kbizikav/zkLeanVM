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

theorem table_rows (h : ℕ) (le : h ≤ 18) :
    (lastN (airPoint m fp) h).reverse = efs m (cell m (fp + 4727)) h := by
  rw [lastN, airPoint, rowCells, List.length_reverse, length_efs]
  change ((efs m (cell m (fp + 4727)) 18).reverse.drop _).reverse = _
  rw [split_row _ h le, List.reverse_append, List.drop_left' (by simp [length_efs]),
    List.reverse_reverse]

theorem table_memory (base h shift cols : ℕ) (ks : List ℕ) (le : h ≤ 18)
    (bound : ∀ i ∈ ks, i ≤ cols - 1) (sh : shift ≤ cols)
    (sel : Selectors m v (efs m p 24) base (24 - h) (cols - 1))
    (gkr : g = cell m (fp + 73) + natToF (5 * (23 - h)))
    (endPoint : y = p + natToF (5 * (24 - h))) :
    tableWeights (efs m p 24) (busClaims m fp).2.1 (airPoint m fp) base h ks shift cols =
      (samples m v ks).map (· * eqProd m false g y h) ++
      (efs m v shift).map (· * nextMle (efs m (cell m (fp + 4727)) h) (efs m y h)) ++
      (efs m v cols).map (· * eqProd m false (cell m (fp + 4727)) y h) := by
  have z : lastN (busClaims m fp).2.1 h = efs m g h :=
    tail_point _ 23 h (by omega) gkr
  dsimp only [tableWeights, weighted]
  rw [table_rows h le, z, tail_point _ 24 h (by omega) endPoint, eq_extension, eq_extension,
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
