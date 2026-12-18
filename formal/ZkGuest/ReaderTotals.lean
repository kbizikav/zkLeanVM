module

public import ZkGuest.ReaderItems

@[expose] public section

/-! The precompile entry and the memory lookups in each section contribute once to both sums. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup

variable {m : Memory} {fp : F} {h off n d : ℕ} {a b c : EF × EF}

theorem subtotal_append (xs ys : List Item) (start : ℕ) :
    subtotal m fp h start (xs ++ ys) = subtotal m fp h start xs +
      subtotal m fp h (start + xs.length * 2 ^ h) ys := by
  induction xs generalizing start with
  | nil => simp [subtotal]
  | cons x xs ih =>
    rw [List.cons_append, subtotal, subtotal, ih, List.length_cons, Nat.succ_mul,
      ← add_assoc, show start + 2 ^ h + xs.length * 2 ^ h =
        start + (xs.length * 2 ^ h + 2 ^ h) by omega]

theorem append_tally {xs ys : List Item} {i j : ℕ}
    (first : b = a + subtotal m fp h (i * 2 ^ h) xs)
    (second : c = b + subtotal m fp h (j * 2 ^ h) ys) (aligned : i + xs.length = j) :
    c = a + subtotal m fp h (i * 2 ^ h) (xs ++ ys) := by
  rw [second, first, add_assoc, subtotal_append, ← Nat.add_mul, aligned]

def precompile (m : Memory) (fp : F) (h off n d : ℕ) : EF × EF :=
  let wt := prefAt (busClaims m fp).2.1 23 off h
  (wt * fieldAt m fp n, wt * fieldAt m fp d)

def sectionSum (m : Memory) (fp : F) (h off n d : ℕ) (xs : List Item) : EF × EF :=
  precompile m fp h off n d + subtotal m fp h (off + 2 ^ h) xs

theorem finish_section {xs : List Item} {i : ℕ} (first : b = a + precompile m fp h (i * 2 ^ h) n d)
    (rest : c = b + subtotal m fp h ((i + 1) * 2 ^ h) xs) :
    c = a + sectionSum m fp h (i * 2 ^ h) n d xs := by
  rw [sectionSum, rest, first, add_assoc, Nat.succ_mul]

def execSum (m : Memory) (fp : F) :=
  sectionSum m fp 18 (3 * 2 ^ 18) 1352 1366 (executionRows m fp)

def extSum (m : Memory) (fp : F) :=
  sectionSum m fp 17 (16 * 2 ^ 17) 1655 1669 (leftRows m fp ++ rightRows m fp ++ resultRows m fp)

def permSum (m : Memory) (fp : F) :=
  sectionSum m fp 14 (256 * 2 ^ 14) 2605 2619 (firstInputRows m fp ++ secondInputRows m fp
    ++ capacityRows m fp ++ outFirstRows m fp ++ outLastRows m fp)

set_option maxRecDepth 5000 in
theorem exec_sum (w : Weights m fp) (p2 : Rec2.Post Poseidon.permute m fp)
    (p3 : Rec3.Post Poseidon.permute m fp) :
    tally m fp 1613 1646 = tally m fp 264 319 + execSum m fp := by
  have wt := rowWeight 18 3 p2 32 (afterFacts p2 36).1
  have num := (afterFacts p2 46).1
  have den := (afterFacts p2 55).1
  rw [(afterFacts p2 44).1, wt] at num
  rw [(afterFacts p2 54).1, wt] at den
  unfold execSum
  refine finish_section ?_ (execution_rows w p2 p3)
  exact Prod.ext num den

set_option maxRecDepth 5000 in
theorem ext_sum (w : Weights m fp) (p3 : Rec3.Post Poseidon.permute m fp)
    (p4 : Rec4.Post Poseidon.permute m fp) (p5 : Rec5.Post Poseidon.permute m fp)
    (p6 : Rec6.Post Poseidon.permute m fp) :
    tally m fp 2562 2595 = tally m fp 1613 1646 + extSum m fp := by
  have wt := rowWeight 17 16 p3 60 (afterFacts p3 64).1
  have num := (afterFacts p3 74).1
  have den := (afterFacts p3 83).1
  rw [(afterFacts p3 72).1, wt] at num
  rw [(afterFacts p3 82).1, wt] at den
  unfold extSum
  refine finish_section ?_ (append_tally
    (append_tally (left_rows w p3 p4) (right_rows w p4 p5) rfl) (result_rows w p5 p6) rfl)
  exact Prod.ext num den

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
theorem perm_sum (w : Weights m fp)
    (p6 : Rec6.Post Poseidon.permute m fp) (p7 : Rec7.Post Poseidon.permute m fp)
    (p8 : Rec8.Post Poseidon.permute m fp) (p9 : Rec9.Post Poseidon.permute m fp)
    (p10 : Rec10.Post Poseidon.permute m fp) (p11 : Rec11.Post Poseidon.permute m fp)
    (p12 : Rec12.Post Poseidon.permute m fp) (p13 : Rec13.Post Poseidon.permute m fp)
    (p14 : Rec14.Post Poseidon.permute m fp) :
    tally m fp 4576 4610 = tally m fp 2562 2595 + permSum m fp := by
  have wt := rowWeight 14 256 p6 137 p7.1
  have num := (afterFacts p7 10).1
  have den := (afterFacts p7 19).1
  rw [(afterFacts p7 8).1, wt] at num
  rw [(afterFacts p7 18).1, wt] at den
  have input := append_tally (firstInput_rows w p7 p8) (secondInput_rows w p8) rfl
  have state := append_tally input (capacity_rows w p8 p9 p10) rfl
  have front := append_tally state (outFirst_rows w p10 p11 p12) rfl
  unfold permSum
  refine finish_section ?_ (append_tally front (outLast_rows w p10 p12 p13 p14) rfl)
  exact Prod.ext num den

end ZkGuest.Reader
