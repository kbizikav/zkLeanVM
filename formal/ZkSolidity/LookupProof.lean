module

public import ZkSolidity.Lookup
public import ZkSolidity.AirProof
public import ZkSolidity.Grouped
import ZkLeanVM.Air
import Mathlib.Data.List.GetD

@[expose] public section

namespace ZkSolidity.Lookup

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

private theorem memoryFp {b : List EF} (size : b.length = 16) (x y : EF) :
    fingerPrint (const 1) [x,y] b = b.getD 0 0 * x + b.getD 1 0 * y + b.getD 15 0 := by
  rw [fingerPrint, ZkLeanVM.Air.dotProduct_eq_sum_range _ _ 2 rfl, Air.last_beta size]
  simp [show List.range 2 = [0,1] from rfl, show const 1 = 1 from rfl]

private theorem instrFp {b : List EF} (size : b.length = 16) (f : List EF) :
    fingerPrint (const 2) [f.getD 8 0, f.getD 9 0, f.getD 10 0, f.getD 11 0,
      f.getD 12 0, f.getD 13 0, f.getD 14 0, f.getD 15 0, f.getD 16 0,
      f.getD 17 0, f.getD 18 0, f.getD 19 0, f.getD 0 0] b = lookupFp 2 f b 1 := by
  rw [fingerPrint, ZkLeanVM.Air.dotProduct_eq_sum_range _ _ 13 rfl, Air.last_beta size,
    lookupFp, ite_eq_left (by decide), ZkLeanVM.sum_eq]
  simp only [show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] from rfl,
    show List.range 12 = [0,1,2,3,4,5,6,7,8,9,10,11] from rfl, List.map_cons,
    List.map_nil, List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, List.sum_nil,
    Nat.reduceAdd, add_zero]
  ac_rfl

private def expanded (t : Table) (flat beta air : List EF) (gamma : EF) : List (EF × EF) :=
  let sign : EF := if t.pushes then 1 else 0 - 1
  (sign * air.getD 0 0, gamma - air.getD 1 0) ::
    (t.buses.filter (!·.cols.isEmpty)).flatMap fun b => (List.range b.nTerms).map fun i =>
      let data := b.cols.zipIdx.map fun (c, k) => if k = 0 then flat.getD c 0 + const i
        else flat.getD (c + i) 0
      (1, gamma - fingerPrint (const b.domainSep) data beta)

private theorem high_execution {b : List EF} (size : b.length = 16) (f a : List EF) (g : EF) :
    high 2 f b a g = expanded executionTable f b a g := by
  simp [-List.getD_eq_getElem?_getD, expanded, executionTable, List.range_succ, List.zipIdx, show const 0 = 0 by rfl,
    memoryFp size, instrFp size]
  rfl

private theorem high_extension {b : List EF} (size : b.length = 16) (f a : List EF) (g : EF) :
    high 3 f b a g = expanded extensionTable f b a g := by
  simp [-List.getD_eq_getElem?_getD, expanded, extensionTable, List.range_succ, List.zipIdx, memoryFp size]
  rfl

set_option maxHeartbeats 800000 in
private theorem high_poseidon {b : List EF} (size : b.length = 16) (f a : List EF) (g : EF) :
    high 4 f b a g = expanded poseidonTable f b a g := by
  simp [-List.getD_eq_getElem?_getD, expanded, poseidonTable, List.range_succ, List.zipIdx, memoryFp size]
  rfl


private theorem low_memory (d : Dimensions) (off : Nat) (f p b : List EF) (g : EF)
    (len : 16 ≤ f.length) :
    let s := {d.entry 0 with helperOffset := off}
    low s.kind s.logRows p f b g = s.fractions (s.expand f p).1 [] g b := by
  let flat := f.take 16 ++ [mleOfIndex p] ++ f.drop 16
  have takeLen : (f.take 16).length = 16 := by simp [Nat.min_eq_left len]
  have loc : flat.getD 16 0 = mleOfIndex p := by
    simp only [flat, List.append_assoc, List.getD_append_right _ _ _ _ takeLen.le, takeLen]
    rfl
  have cell (i : Nat) (hi : i < 16) : flat.getD i 0 = f.getD i 0 := by
    rw [show flat = f.take 16 ++ ([mleOfIndex p] ++ f.drop 16) by simp [flat],
      List.getD_append _ _ _ _ (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  simp only [low, Section.fractions, Dimensions.entry, show 0 < 2 from by decide, ↓reduceIte]
  apply List.map_congr_left
  intro i hi
  replace hi := List.mem_range.mp hi
  change (0 - f.getD (2*i+1) 0, g - (b.getD 0 0 * (mleOfIndex p + const (i * 2 ^ (d.height 0))) +
    b.getD 1 0 * f.getD (2*i) 0 + b.getD 15 0 * const 1)) =
    (0 - flat.getD (2*i+1) 0, g - (b.getD 0 0 * (flat.getD 16 0 + const (i * 2 ^ (d.height 0))) +
    b.getD 1 0 * flat.getD (2*i) 0 + b.getD 15 0 * const 1))
  rw [loc, cell _ (by omega), cell _ (by omega)]

private def instruction (f : List EF) (k : Nat) : List EF :=
  f.getD (2*k) 0 :: List.replicate 11 0 ++ [f.getD (2*k+1) 0]

private theorem code_size (f : List EF) (n : Nat) :
    ((List.range n).flatMap (instruction f)).length = 13 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.mul_succ]
    rfl

private theorem low_bytecode (d : Dimensions) (off : Nat) (f p b : List EF) (g : EF) :
    let s := {d.entry 1 with helperOffset := off}
    low s.kind s.logRows p f b g = s.fractions (s.expand f p).1 [] g b := by
  let flat := (List.range 8).flatMap (instruction f) ++ [mleOfIndex p] ++ f.drop 16
  have loc : flat.getD 104 0 = mleOfIndex p := by
    simp only [flat, List.append_assoc,
      List.getD_append_right _ _ _ _ (code_size f 8).le, code_size]
    rfl
  simp only [low, Section.fractions, Dimensions.entry, show 1 < 2 from by decide, ↓reduceIte]
  apply List.map_congr_left
  intro i hi
  replace hi := List.mem_range.mp hi
  change (0 - f.getD (2*i+1) 0, g - (b.getD 12 0 * (mleOfIndex p + const (i * 2 ^ (d.height 1))) +
    b.getD 15 0 * const 2 + f.getD (2*i) 0)) =
    (0 - flat.getD (13*i+12) 0, g - (b.getD 12 0 * (flat.getD 104 0 + const (i * 2 ^ (d.height 1))) +
    b.getD 15 0 * const 2 + flat.getD (13*i) 0))
  have split : flat = (List.range i).flatMap (instruction f) ++ (instruction f i ++
      (((List.range 8).drop (i+1)).flatMap (instruction f) ++ [mleOfIndex p] ++ f.drop 16)) := by
    have h := List.take_append_drop (i+1) (List.range 8)
    rw [List.take_range, Nat.min_eq_left hi, List.range_succ] at h
    unfold flat
    conv => lhs; rw [← h]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
  rw [loc, split, List.getD_append_right _ _ _ _ (by rw [code_size]; omega),
    List.getD_append_right _ _ _ _ (code_size f i).le, code_size, Nat.add_sub_cancel_left, Nat.sub_self]
  rfl


open Grouped

theorem fractions_eq {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1)
    (f p : List EF) {b : List EF} (g : EF) (size : b.length = 16)
    (len : f.length = Dimensions.claimCount s.kind) :
    let flat := (columns s f).1
    let shift := (columns s f).2
    let air := match s.table with
      | none => []
      | some t => t.constraints (flat.take t.nColumns) shift b
    fractions s.kind s.logRows p flat b air g = s.fractions (s.expand f p).1 (s.expand f p).2 g b := by
  obtain ⟨i, hi, off, rfl⟩ := Dimensions.member h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · apply low_memory d off f p b g
    exact le_trans (show 16 ≤ Dimensions.claimCount 0 by decide) len.ge
  · exact low_bytecode d off f p b g
  · exact high_execution size _ _ _
  · exact high_extension size _ _ _
  · exact high_poseidon size _ _ _

private theorem helper_drop (source row : List EF) (point : EF) (n m : Nat)
    (size : source.length + 1 = n) :
    (source ++ [point] ++ row.drop 16).drop (n + m) = row.drop (16 + m) := by
  have base : (source ++ [point]).length = n := by simpa using size
  rw [← List.drop_drop, ← base, List.drop_left, List.drop_drop]

theorem helper_eq {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1) (f p : List EF)
    (len : f.length = Dimensions.claimCount s.kind) (g : Nat) :
    ((columns s f).1.drop (Dimensions.helperStart s.kind + 5*g)) =
      (s.expand f p).1.drop (s.sourceColumns + 5*g) := by
  obtain ⟨i, hi, off, rfl⟩ := Dimensions.member h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · change f.length = 21 at len
    exact (helper_drop (f.take 16) f (mleOfIndex p) 17 (5*g) (by simp [len])).symm
  · exact (helper_drop ((List.range 8).flatMap (instruction f)) f (mleOfIndex p) 105 (5*g)
      (by rw [code_size])).symm
  · rfl
  · rfl
  · rfl

end ZkSolidity.Lookup
