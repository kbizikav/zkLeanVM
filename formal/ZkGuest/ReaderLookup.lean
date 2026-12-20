module
public import ZkGuest.ReaderFingerprint

@[expose] public section

/-! One LogUp lookup updates the two accumulators using the same selector. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup

variable {m : Memory} {fp : F}

abbrev Item := ℕ × List EF

def entries (val : ℕ → EF) (terms : List (Bus × ℕ)) : List Item :=
  terms.map fun (bus, i) => (bus.domainSep, lookupTuple bus i val)

structure BusPoint where
  gamma : EF
  weights : List EF
  point : List EF
  n : ℕ

namespace BusPoint

variable (b : BusPoint)

def single (h off : ℕ) (x : Item) : EF × EF :=
  let wt := prefAt b.point b.n off h
  (wt, wt * (b.gamma - fingerPrint (EF.ofBase (natToF x.1)) x.2 b.weights))

def subtotal (h : ℕ) : ℕ → List Item → EF × EF
  | _, [] => 0
  | off, x :: xs => b.single h off x + subtotal h (off + 2 ^ h) xs

theorem subtotal_eq (h : ℕ) (val : ℕ → EF) (terms : List (Bus × ℕ)) (off : ℕ) :
    b.subtotal h off (entries val terms) =
      (termsNum b.point b.n h terms off, termsDen b.gamma b.weights b.point b.n h val terms off) := by
  induction terms generalizing off with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨bus, i⟩ := x
    unfold entries at *
    rw [List.map_cons, subtotal, ih]
    rfl

theorem subtotal_append (h : ℕ) (xs ys : List Item) (start : ℕ) :
    b.subtotal h start (xs ++ ys) = b.subtotal h start xs +
      b.subtotal h (start + xs.length * 2 ^ h) ys := by
  induction xs generalizing start with
  | nil => simp [subtotal]
  | cons x xs ih =>
    rw [List.cons_append, subtotal, subtotal, ih, List.length_cons, Nat.succ_mul,
      ← add_assoc, show start + 2 ^ h + xs.length * 2 ^ h =
        start + (xs.length * 2 ^ h + 2 ^ h) by omega]

end BusPoint

theorem copied_pair (w : Weights m fp) {a b x ptr buf next : F}
    (addr : cell m a = x) (val : cell m b = x + 5)
    (atBuf : cell m ptr = buf)
    (first : ef m buf = ef m (cell m a) * ef m 32)
    (second : ef m next = ef m (cell m b) * ef m 32) (endAddr : buf + 5 = next) :
    efs m (cell m ptr) 2 = efs m x 2 := by
  rw [atBuf, pair_efs, pair_efs, first, endAddr, second, addr, val, w.one, mul_one, mul_one]

theorem indexed_pair (w : Weights m fp) (i : ℕ) {a b x y ptr buf tmp z con k next : F}
    (addr : cell m a = x) (val : cell m b = y)
    (atBuf : cell m ptr = buf)
    (src : cell m tmp = z) (c : cell m con = k) (idx : natToF i = cell m k)
    (sum : ef m z = EF.ofBase (cell m (cell m con)) + ef m (cell m a))
    (first : ef m buf = ef m (cell m tmp) * ef m 32)
    (second : ef m next = ef m (cell m b) * ef m 32) (endAddr : buf + 5 = next) :
    efs m (cell m ptr) 2 = [EF.ofBase (natToF i) + ef m x, ef m y] := by
  rw [atBuf, pair_efs, first, endAddr, second, src, sum, c, ← idx, addr, val, w.one, mul_one, mul_one]

end ZkGuest.Reader
