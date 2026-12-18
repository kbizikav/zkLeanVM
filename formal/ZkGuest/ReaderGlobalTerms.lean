module

public import ZkGuest.ReaderTableSums

@[expose] public section

/-! The full-width selectors are the execution program counter at the first and last row. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp p frame dest : F}

theorem global_prefix (dim off width : ℕ) (small : off < P) (short : width ≤ dim ∧ dim ≤ 30)
    (idx : cell m (frame + 2) = natToF off)
    (sz : cell m (frame + 3) = natToF width)
    (arg : cell m (frame + 4) = p) (post : Prefix.Spec m frame)
    (out : cell m (frame + 5) = dest) :
    eqAtIndex (efs m p dim) off width = ef m dest := by
  obtain ⟨n, a, _, hi, count, bits, eq⟩ := post
  have nw := natToF_inj (a := n) (b := width) (by unfold P; omega) (by unfold P; omega)
    (count.symm.trans sz)
  subst n
  rw [out, arg, prefix_eval bits hi (dim - width), idx, val_natToF small, Nat.add_sub_of_le short.1] at eq
  exact eq.symm

theorem reverse_eq (x y : F) (n : ℕ) :
    eqProd m false x y n = eqPoly (efs m y n) (efs m x n) := by
  rw [eq_prod, eqPoly, eqPoly, efs, efs, List.zipWith_map, List.zipWith_map,
    List.zipWith_self, List.zipWith_self]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  ring

def globalCells (m : Memory) (fp : F) :=
  [fieldAt m fp 7669 * fieldAt m fp 7667, fieldAt m fp 7688 * fieldAt m fp 7667,
    fieldAt m fp 7712 * ef m (fp + 7705), fieldAt m fp 7740 * ef m (fp + 7732),
    fieldAt m fp 7762, fieldAt m fp 7780]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1300000 in
theorem global_cells (p1 : Rec1.Post Poseidon.permute m fp)
    (p19 : Rec19.Post Poseidon.permute m fp) :
    globals (efs m (cell m (fp + 7659)) 24) (busClaims m fp).2.1 (publicPoint m fp) =
      globalCells m fp := by
  obtain ⟨mem, x, y, _, val, out, i0, s0, q0, h0, d0, _⟩ := afterFacts p19 5
  obtain ⟨i1, s1, q1, h1, d1, _⟩ := afterFacts p19 21
  obtain ⟨pub, pubVal, ip, sp, qp, hp, dp, _⟩ := afterFacts p19 30
  obtain ⟨size, dbl, code, codeVal, off, ic, sc, qc, hc, dc, _⟩ := afterFacts p19 41
  obtain ⟨zero, lo, ia, sa, qa, ha, da, _⟩ := afterFacts p19 56
  obtain ⟨height, len, last, hi, ib, sb, qb, hb, db, _⟩ := afterFacts p19 66
  have idx : cell m (fp + 7738) = natToF 8 := by
    apply mul_left_cancel₀ (show (131072 : F) ≠ 0 by decide +kernel)
    rw [← off, dbl, ← size]
    rfl
  rw [idx] at ic
  rw [lo, zero, zero_mul, zero_add] at ia
  have endIdx : cell m (fp + 7777) = 262143 := by
    apply add_right_cancel (b := (1 : F))
    rw [← last, len, ← height]; rfl
  rw [hi, endIdx] at ib
  have bytecode := global_prefix 24 8 7 (by decide) (by decide) ic sc qc hc dc
  have left := global_prefix 24 1310720 24 (by decide) (by decide) ia sa qa ha da
  have right := global_prefix 24 1572863 24 (by decide) (by decide) ib sb qb hb db
  have memPt : lastN (busClaims m fp).2.1 19 = efs m (cell m (fp + 96)) 19 :=
    tail_point _ 23 19 (by decide) (afterFacts p1 85).1
  have codePt : lastN (busClaims m fp).2.1 17 = efs m (cell m (fp + 115)) 17 :=
    tail_point _ 23 17 (by decide) (afterFacts p1 101).1
  rw [x, y, out, reverse_eq] at val
  have pm := eqProd_of m (by decide) pubVal
  have acc := eqProd_of m (by decide) codeVal
  rw [reverse_eq] at pm acc
  rw [globals, global_prefix 24 0 5 (by decide) (by decide) i0 s0 q0 h0 d0,
    global_prefix 24 1 5 (by decide) (by decide) i1 s1 q1 h1 d1,
    global_prefix 24 0 21 (by decide) (by decide) ip sp qp hp dp, bytecode,
    endpoints, left, show 1310720 + 2 ^ 18 - 1 = 1572863 from rfl, right, memPt, codePt,
    tail_point _ 24 19 (by decide) mem, tail_point _ 24 3 (by decide) pub,
    tail_point _ 24 17 (by decide) code, ← val, ← acc]
  change [_ , _, _ * eqPoly (efs m (cell m (fp + 4813)) 3) _, _] ++ _ = _
  rw [← pm]
  rfl

end ZkGuest.Reader
