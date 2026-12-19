module

public import ZkSolidity.Input

@[expose] public section

/-!
# Sorting the five sections in LeanVmGroupedLogUp.layout

The inner loop exchanges the element at i with a subsequent element as soon as
it finds a taller section, breaking ties by the original numeric kind.
-/

namespace ZkSolidity.Order

def before (height : Nat → Nat) (a b : Nat) : Bool :=
  height a > height b || (height a == height b && a ≤ b)

def pass (height : Nat → Nat) (a : Nat) : List Nat → Nat × List Nat
  | [] => (a, [])
  | b :: tail =>
    let pair := if height b > height a ∨ height b = height a ∧ b < a
      then (b, a) else (a, b)
    let p := pass height pair.1 tail
    (p.1, pair.2 :: p.2)

def sort (height : Nat → Nat) : Nat → List Nat → List Nat
  | 0, kinds => kinds
  | _ + 1, [] => []
  | n + 1, a :: kinds =>
    let (top, rest) := pass height a kinds
    top :: sort height n rest

variable (height : Nat → Nat)

theorem trans (a b c : Nat) : before height a b → before height b c → before height a c := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem total (a b : Nat) : (before height a b || before height b a) = true := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem antisymm (a b : Nat) : before height a b → before height b a → a = b := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem pass_perm (a : Nat) (xs : List Nat) :
    ((pass height a xs).1 :: (pass height a xs).2).Perm (a :: xs) := by
  induction xs generalizing a with
  | nil => exact .refl _
  | cons b xs ih =>
    rw [pass]
    split
    · exact (List.Perm.swap ..).trans ((ih b).cons a)
    · exact (List.Perm.swap ..).trans (((ih a).cons b).trans (.swap ..))

theorem pass_top (a : Nat) (xs : List Nat) :
    ∀ b ∈ a :: xs, before height (pass height a xs).1 b := by
  induction xs generalizing a with
  | nil => simp [pass, before]
  | cons c xs ih =>
    intro b hb
    rw [pass]
    split
    · have hc : before height c a := by
        simp only [before, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        omega
      rcases List.mem_cons.mp hb with rfl | h
      · exact trans height _ _ _ (ih c c List.mem_cons_self) hc
      · exact ih c b h
    · have ha : before height a c := by
        simp only [before, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        omega
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | h
      · exact ih _ _ List.mem_cons_self
      · exact trans height _ _ _ (ih a a List.mem_cons_self) ha
      · exact ih a _ (List.mem_cons_of_mem _ h)

theorem sort_perm (xs : List Nat) (n : Nat) : (sort height n xs).Perm xs := by
  induction n generalizing xs with
  | zero => exact .refl _
  | succ n ih =>
    cases xs with
    | nil => exact .refl _
    | cons a xs =>
      rw [sort]
      exact ((ih _).cons _).trans (pass_perm height a xs)

theorem sorted (xs : List Nat) (n : Nat) (hn : xs.length ≤ n) :
    (sort height n xs).Pairwise (fun a b => before height a b = true) := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, sort]
  | succ n ih =>
    cases xs with
    | nil => simp [sort]
    | cons a xs =>
      have hp := pass_perm height a xs
      rw [sort, List.pairwise_cons]
      constructor
      · intro b hb
        exact pass_top height a xs b (hp.mem_iff.mp (List.mem_cons_of_mem _
          ((sort_perm height _ n).mem_iff.mp hb)))
      · have len := hp.length_eq
        simp only [List.length_cons] at hn len
        exact ih _ (by omega)

theorem eq_mergeSort {xs ys : List Nat}
    (ordered : xs.Pairwise (fun a b => before height a b = true)) (perm : xs.Perm ys) :
    xs = ys.mergeSort (before height) :=
  List.Perm.eq_of_pairwise (fun a b _ _ => antisymm height a b)
    ordered (List.pairwise_mergeSort (trans height) (total height) ys)
    (perm.trans (List.mergeSort_perm _ _).symm)

end ZkSolidity.Order
