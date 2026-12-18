module

public import ZkGuest.ReaderGlobalTerms
public import ZkGuest.ReaderMaskedTerms
public import ZkGuest.MaskedEnd

@[expose] public section

/-! The two full-width positions delimit the execution table. The bytecode selector uses width eight. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def globalCells (m : Memory) (fp : F) :=
  [fieldAt m fp 17889 * fieldAt m fp 17887, fieldAt m fp 17907 * fieldAt m fp 17887,
    fieldAt m fp 17931 * ef m (fp + 17924), fieldAt m fp 17959 * ef m (fp + 17951),
    fieldAt m fp 17981, fieldAt m fp 17999]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1300000 in
theorem global_cells (b : Blocks m fp) (h : MaskedEnd.Global.Post Poseidon.permute m fp) :
    globals (efs m (cell m (fp + 17873)) 25) (point m fp) (publicPoint m fp) =
      globalCells m fp := by
  have first := h
  obtain ⟨mem, x, y, _, val, out, i0, s0, q0, h0, d0, _⟩ := first
  obtain ⟨i1, s1, q1, h1, d1, _⟩ := afterFacts h 15
  obtain ⟨pub, pubVal, ip, sp, qp, hp, dp, _⟩ := afterFacts h 24
  obtain ⟨size, dbl, code, codeVal, off, ic, sc, qc, hc, dc, _⟩ := afterFacts h 35
  obtain ⟨zero, lo, ia, sa, qa, ha, da, _⟩ := afterFacts h 50
  obtain ⟨height, len, last, hi, ib, sb, qb, hb, db, _⟩ := afterFacts h 60
  have idx : cell m (fp + 17957) = natToF 16 := by
    apply mul_left_cancel₀ (show (131072 : F) ≠ 0 by decide +kernel)
    rw [← off, dbl, ← size]
    rfl
  rw [idx] at ic
  rw [lo, zero, zero_mul, zero_add] at ia
  have endIdx : cell m (fp + 17996) = 524287 := by
    apply add_right_cancel (b := (1 : F))
    rw [← last, len, ← height]; rfl
  rw [hi, endIdx] at ib
  have bytecode := global_prefix 25 16 8 (by decide) (by decide) ic sc qc hc dc
  have left := global_prefix 25 2621440 25 (by decide) (by decide) ia sa qa ha da
  have right := global_prefix 25 3145727 25 (by decide) (by decide) ib sb qb hb db
  have memPt : lastN (point m fp) 20 = efs m (cell m (fp + 9584)) 20 :=
    tail_point _ 24 20 (by decide) b.memory.memoryPoint
  have codePt : lastN (point m fp) 17 = efs m (cell m (fp + 9621)) 17 :=
    tail_point _ 24 17 (by decide) b.code.codePoint
  rw [x, y, out, reverse_eq] at val
  have pm := eqProd_of m (by decide) pubVal
  have acc := eqProd_of m (by decide) codeVal
  rw [reverse_eq] at pm acc
  rw [globals, global_prefix 25 0 5 (by decide) (by decide) i0 s0 q0 h0 d0,
    global_prefix 25 1 5 (by decide) (by decide) i1 s1 q1 h1 d1,
    global_prefix 25 0 22 (by decide) (by decide) ip sp qp hp dp, bytecode,
    endpoints, left, show 2621440 + 2 ^ 19 - 1 = 3145727 from rfl, right, memPt, codePt,
    tail_point _ 25 20 (by decide) mem, tail_point _ 25 3 (by decide) pub,
    tail_point _ 25 17 (by decide) code, ← val, ← acc, publicPoint, ← pm]
  rfl

set_option maxRecDepth 6000 in
theorem global_sum (b : Blocks m fp) (h : MaskedEnd.Checked Poseidon.permute m fp) :
    Subtotal m (cell m (fp + 16071)) (cell m (fp + 16181)) (ef m (fp + 17880))
      (ef m (fp + 18005))
      (globals (efs m (cell m (fp + 17873)) 25) (point m fp) (publicPoint m fp)) := by
  have r := h.inputs.start
  have p := h.globals
  have n2 := (afterFacts r 14).1
  have n3 := (afterFacts r 19).1
  have n4 := (afterFacts r 22).1
  have n5 := (afterFacts r 27).1
  have n6 := (afterFacts r 36).1
  have n7 := h.inputs.exec.1
  obtain ⟨ptr, m1, w1, s1, _⟩ := afterFacts p 11
  obtain ⟨c, m2, w2, s2, _⟩ := afterFacts p 20
  obtain ⟨m3, w3, s3, _⟩ := afterFacts p 31
  obtain ⟨m4, w4, s4, _⟩ := afterFacts p 45
  obtain ⟨m5, s5, _⟩ := afterFacts p 57
  obtain ⟨m6, s6⟩ := afterFacts p 69
  rw [ptr, m1, mul_assoc] at w1
  rw [c, m2, mul_assoc] at w2
  rw [m3, mul_assoc] at w3
  rw [m4, mul_assoc] at w4
  rw [global_cells b p]
  exact Subtotal.step n2 w1 s1 (Subtotal.step n3 w2 s2 (Subtotal.step n4 w3 s3
    (Subtotal.step n5 w4 s4 (Subtotal.step n6 m5 s5 (Subtotal.step n7 m6 s6 Subtotal.nil)))))

end ZkGuest.Reader.Masked
