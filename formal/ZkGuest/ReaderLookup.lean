module

public import ZkGuest.ReaderInitial

@[expose] public section

/-! One LogUp lookup updates the two accumulators using the same selector. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup

variable {m : Memory} {fp : F}

abbrev Item := ℕ × List EF

def entries (val : ℕ → EF) (terms : List (Bus × ℕ)) : List Item :=
  terms.map fun (bus, i) => (bus.domainSep, lookupTuple bus i val)

def single (m : Memory) (fp : F) (h off : ℕ) (x : Item) : EF × EF :=
  let wt := prefAt (busClaims m fp).2.1 23 off h
  (wt, wt * (gammaAt m false fp -
    fingerPrint (EF.ofBase (natToF x.1)) x.2 (evalEq (betaAt m false fp))))

def subtotal (m : Memory) (fp : F) (h : ℕ) : ℕ → List Item → EF × EF
  | _, [] => 0
  | off, x :: xs => single m fp h off x + subtotal m fp h (off + 2 ^ h) xs

theorem subtotal_eq (h : ℕ) (val : ℕ → EF) (terms : List (Bus × ℕ)) (off : ℕ) :
    subtotal m fp h off (entries val terms) =
      (termsNum (busClaims m fp).2.1 23 h terms off,
       termsDen (gammaAt m false fp) (evalEq (betaAt m false fp))
         (busClaims m fp).2.1 23 h val terms off) := by
  induction terms generalizing off with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨bus, i⟩ := x
    unfold entries at *
    rw [List.map_cons, subtotal, ih]
    rfl

theorem accum_cons {a b c : EF × EF} {x : Item} {xs : List Item} {off h : ℕ}
    (step : b = a + single m fp h off x)
    (rest : c = b + subtotal m fp h (off + 2 ^ h) xs) :
    c = a + subtotal m fp h off (x :: xs) := by
  rw [rest, step, add_assoc, subtotal]

theorem add_lookup {h off n : ℕ} {row : List EF}
    {sel pn prevN prevD num den buf prod tag t scale code delta diff weighted : F}
    (w : Weights m fp) (dom : ℕ) (pos : 0 < n) (size : n ≤ 16)
    (weight : ef m sel = prefAt (busClaims m fp).2.1 23 off h)
    (before : cell m pn = prevN)
    (addN : ef m num = ef m (cell m pn) + ef m sel)
    (values : efs m buf n = row)
    (dot : ef m prod = extVal m .dotProduct false buf (cell m (fp + 69)) 0 n)
    (tagAddr : cell m tag = t) (id : natToF dom = cell m t)
    (scaled : ef m scale = EF.ofBase (cell m (cell m tag)) * ef m (cell m (fp + 277)))
    (mix : ef m code = ef m prod + ef m scale)
    (address : cell m delta = diff)
    (difference : ef m (cell m (fp + 45)) = ef m code + ef m diff)
    (term : ef m weighted = ef m sel * ef m (cell m delta))
    (addD : ef m den = ef m prevD + ef m weighted) :
    (ef m num, ef m den) = (ef m prevN, ef m prevD) + single m fp h off (dom, row) := by
  rw [tagAddr, ← id] at scaled
  rw [dotSum_of m pos dot, scaled] at mix
  rw [w.gamma, w.fingerprint size mix, values] at difference
  rw [term, weight, address, ← sub_eq_of_eq_add' difference] at addD
  rw [before, weight] at addN
  exact Prod.ext addN addD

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
