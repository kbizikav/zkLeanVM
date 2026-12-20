module

public import LeanVMStatement.Verifier.Whir

@[expose] public section

namespace Solidity.Digest

open LeanVMStatement

-- BEGIN solc (tools/gen_solidity.py)
def valid (xs : List F) : Bool :=
  xs.length == 8 && xs.all (·.val < 2^30)

def word (xs : List F) : BitVec 256 :=
  xs.foldl (fun (w : BitVec 256) x => w <<< 30 ||| BitVec.ofNat 256 x.val) (0 : BitVec 256) <<< 16
-- END solc

def same (xs ys : List F) : Bool :=
  valid xs && valid ys && word xs == word ys

/-- The natural number represented by the limbs in low-to-high order. -/
def value (xs : List F) : Nat := xs.foldr (fun x a => 2^30 * a + x.val) 0

private theorem low_limbs (xs : List F) (len : xs.length ≤ 8)
    (ok : ∀ x ∈ xs, x.val < 2 ^ 30) :
    (xs.foldr (fun x (a : BitVec 256) => a <<< 30 ||| BitVec.ofNat 256 x.val) (0 : BitVec 256)).toNat =
      value xs ∧ value xs < 2 ^ (30 * xs.length) := by
  induction xs with
  | nil => exact ⟨rfl, Nat.one_pos⟩
  | cons x xs ih =>
    rw [List.length_cons] at len
    obtain ⟨packed, hr⟩ := ih (by omega) fun y hy => ok y (List.mem_cons_of_mem _ hy)
    have hx := ok x List.mem_cons_self
    have bound : value xs < 2 ^ 210 :=
      Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show value (x :: xs) = 2^30 * value xs + x.val from rfl]
    constructor
    · rw [List.foldr_cons, BitVec.toNat_or, BitVec.toNat_shiftLeft, packed, Nat.shiftLeft_eq,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx]
    · rw [List.length_cons, Nat.mul_add, Nat.pow_add]
      omega

theorem word_exact {xs : List F} (h : valid xs) : (word xs).toNat = value xs.reverse * 2^16 := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  have n : xs.reverse.length = 8 := by rw [List.length_reverse, h.1]
  obtain ⟨packed, bound⟩ := low_limbs xs.reverse (Nat.le_of_eq n)
    (fun x hx => h.2 x (List.mem_reverse.mp hx))
  rw [n] at bound
  rw [word, ← List.reverse_reverse xs, List.foldl_reverse, BitVec.toNat_shiftLeft,
    packed, Nat.shiftLeft_eq, List.reverse_reverse, Nat.mod_eq_of_lt (by omega)]

private theorem unique {xs ys : List F} (size : xs.length = ys.length)
    (left : ∀ x ∈ xs, x.val < 2^30) (right : ∀ y ∈ ys, y.val < 2^30)
    (eq : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero size.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (Nat.succ_ne_zero _ size)
    | cons y ys =>
      change 2^30 * value xs + x.val = 2^30 * value ys + y.val at eq
      have hx := left x List.mem_cons_self
      have hy := right y List.mem_cons_self
      rw [List.cons.injEq]
      refine ⟨Fin.ext (by omega), ih (Nat.succ.inj size)
        (fun z hz => left z (List.mem_cons_of_mem _ hz))
        (fun z hz => right z (List.mem_cons_of_mem _ hz)) (by omega)⟩

theorem eq_of_same {xs ys : List F} (h : same xs ys) : xs = ys := by
  simp only [same, Bool.and_eq_true, beq_iff_eq] at h
  have eq := congrArg BitVec.toNat h.2
  rw [word_exact h.1.1, word_exact h.1.2] at eq
  simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  apply List.reverse_inj.mp
  exact unique (by rw [List.length_reverse, List.length_reverse, h.1.1.1, h.1.2.1])
    (fun x hx => h.1.1.2 x (List.mem_reverse.mp hx))
    (fun y hy => h.1.2.2 y (List.mem_reverse.mp hy)) (by omega)

end Solidity.Digest
