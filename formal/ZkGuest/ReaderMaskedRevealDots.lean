module

public import ZkGuest.ReaderMaskedReveals
public import ZkGuest.RevealSums
public import ZkLeanVM.Logup.Cells

@[expose] public section

/-! The end of a revealed row hides the mask from the queries. Only the coefficients selected by its covector contribute to the final sumcheck. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

def dots (xs ys : List (List EF)) := (List.zipWith Verifier.dotProduct xs ys).sum

theorem subtract_dots (xs ys : List (List EF)) (z : EF) :
    (List.zip xs ys).foldl (fun q x => q - Verifier.dotProduct x.1 x.2) z = z - dots xs ys := by
  induction xs generalizing ys z with
  | nil => simp [dots]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dots]
    | cons y ys =>
      rw [List.zip_cons_cons, List.foldl_cons, ih, dots, dots, List.zipWith_cons_cons,
        List.sum_cons, sub_sub]

theorem dots_append (xs ys us vs : List (List EF)) (eq : xs.length = us.length) :
    dots (xs ++ ys) (us ++ vs) = dots xs us + dots ys vs := by
  induction xs generalizing us with
  | nil =>
    obtain rfl : us = [] := List.eq_nil_of_length_eq_zero eq.symm
    simp [dots]
  | cons x xs ih =>
    cases us with
    | nil => simp at eq
    | cons u us =>
      simp only [dots, List.cons_append, List.zipWith_cons_cons, List.sum_cons, add_assoc]
      exact congrArg (_ + ·) (ih us (Nat.succ.inj eq))

theorem dots_scale (xs ys : List (List EF)) (c : EF) :
    dots xs (ys.map (·.map (· * c))) = dots xs ys * c := by
  induction xs generalizing ys with
  | nil => simp [dots]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dots]
    | cons y ys =>
      simp only [dots, List.map_cons, List.zipWith_cons_cons, List.sum_cons, add_mul]
      exact congrArg₂ (· + ·) (by rw [dotProduct_comm, scaled, dotProduct_comm]) (ih ys)

theorem quadratic_dot (m : Memory) (p : F) (x : EF) :
    Verifier.dotProduct (efs m p (Reveals.rowSize zkWhirEll)) (powers x zkWhirEll) =
      evalUnivariate (efs m p 3) x := by
  rw [← Logup.dotProduct_take, show (powers x zkWhirEll).length = 3 by simp [powers, zkWhirEll],
    SwitchSums.take_efs (by decide), dotProduct_comm]
  exact dotProduct_powers x _ 3 (length_efs m p 3).le

variable {m : Memory} {fp : F} {i : ℕ}

theorem short_dot (dir : Reveals.Directory m fp) (hi : i < 5) :
    dots (members m fp (Reveals.short i)) ((gammas m fp i).map (powers · zkWhirEll)) =
      RevealSums.subtotal m fp i (width i) := by
  simp only [dots, members, Reveals.short, gammas, efs, List.map_map, RevealSums.subtotal]
  rw [List.zipWith_map, List.zipWith_self]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  dsimp only [Function.comp_apply]
  rw [RevealSums.row, dir.2.2 i hi]
  simp only [slot, natToF_add, ← add_assoc]
  exact quadratic_dot m _ _

def Total (m : Memory) (fp : F) (r : Relation) (xs : List (ℕ × ℕ)) (v : EF) :=
  (members m fp xs).length = r.masks.length ∧ dots (members m fp xs) r.masks = v

variable {r : Relation} {xs : List (ℕ × ℕ)} {v : EF}

theorem Total.start (m : Memory) (fp : F) (empty : r.masks = []) :
    Total m fp r [] 0 := by simp [Total, empty, members, dots]

theorem Total.batch (h : Total m fp r xs v) (dir : Reveals.Directory m fp) (hi : i < 5) :
    Total m fp (batchRel m fp i r) (xs ++ Reveals.short i)
      (v * maskScale m fp i + RevealSums.subtotal m fp i (width i)) := by
  rw [Total, batchRel, show members m fp (xs ++ Reveals.short i) =
      members m fp xs ++ members m fp (Reveals.short i) from List.map_append]
  dsimp only
  constructor
  · simp only [List.length_append, List.length_map, h.1]
    simp [members, Reveals.short, gammas, length_efs]
  · rw [dots_append _ _ _ _ (by rw [List.length_map, h.1]), dots_scale, h.2, short_dot dir hi]

theorem Total.turn (h : Total m fp r xs v) (dir : Reveals.Directory m fp) (hi : i < 4)
    (a : Addition m fp i) :
    Total m fp (a.insert r) (xs ++ Reveals.short i ++ [Reveals.long i])
      (v * maskScale m fp i + RevealSums.group m fp i) := by
  have b := h.batch dir (by omega : i < 5)
  rw [Total, Addition.insert, afterSwitch, show members m fp (_ ++ [Reveals.long i]) =
      members m fp (xs ++ Reveals.short i) ++ members m fp [Reveals.long i] from List.map_append]
  dsimp only
  constructor
  · rw [List.length_append, List.length_append, b.1]
    rfl
  rw [dots_append _ _ _ _ b.1, b.2, add_assoc, RevealSums.group, ite_eq_left hi]
  refine congrArg (_ + ·) (congrArg (_ + ·) ?_)
  rw [dots, members, List.map_singleton, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.sum_singleton, a.valid.dot]
  rfl

def maskedTotal (m : Memory) (fp : F) : ℕ → EF
  | 0 => 0
  | i + 1 => maskedTotal m fp i * maskScale m fp i + RevealSums.group m fp i

theorem Saved.dots (p : Saved m fp) (dir : Reveals.Directory m fp) (empty : r.masks = []) :
    dots (members m fp Reveals.plan) (p.finalState r).2.1.masks = maskedTotal m fp 5 := by
  have a := (Total.start m fp empty).turn dir (by decide : 0 < 4) p.a
  rw [List.nil_append] at a
  have b := a.turn dir (by decide : 1 < 4) p.b
  have c := b.turn dir (by decide : 2 < 4) p.c
  have d := c.turn dir (by decide : 3 < 4) p.d
  have last := (d.batch dir (by decide : 4 < 5)).2
  rw [Reveals.plan, Saved.finalState, batchState, Saved.beforeLast, maskedTotal, RevealSums.group, ite_eq_right (by decide : ¬4 < 4)]
  simp only [maskedTotal]
  exact last

end ZkGuest.Reader.Masked
