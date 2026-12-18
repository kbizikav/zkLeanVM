module

public import ZkGuest.ReaderMaskedProducts

@[expose] public section

/-! The first six coordinates include two unmasked counters. Shifted AIR columns consume the earlier powers in each row. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

set_option maxHeartbeats 1200000 in
theorem header_segment (b : Blocks m fp) (h : MaskedStart.Start.Post Poseidon.permute m fp)
    (ex : MaskedStart.Exec.Post Poseidon.permute m fp) (t : EF) :
    Segment m t (cell m (fp + 16071)) (cell m (fp + 16181)) 0 0 (ef m (fp + 16176))
      (ef m (fp + 16142)) (headerValues m fp t) := by
  obtain ⟨ptr, m1, a1, ptr', u1, w1, n2, m2, a2, u2, w2, n3, m3, a3, n4, m4, a4, u4, w4,
    n5, v, lo, z1, z2, z3, z4, m5, a5, n6, d, hi, y1, y2, y3, y4, m6, a6⟩ := afterFacts h 8
  rw [constant_field v lo z1 z2 z3 z4] at m5
  rw [constant_field d hi y1 y2 y3 y4] at m6
  rw [ptr, b.memory.zero, m1] at a1
  rw [ptr', b.memory.zero, u1] at w1
  constructor
  · rw [ex.1, n6, n5, n4, n3, n2]
    simp only [add_assoc]
    rfl
  · rw [a6, m6, a5, m5, a4, m4, a3, m3, a2, m2, a1, w4, u4, w2, u2, w1]
    simp only [headerValues, counters, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, fieldAt]
    rw [first_ef _ _ 5, ← n2, first_ef _ _ 4, ← n3, first_ef _ _ 3, ← n4,
      first_ef _ _ 2, ← n5, first_ef _ _ 1, ← n6, first_ef _ _ 0]
    simp only [Air.dotProduct_cons, Air.dotProduct_nil_right]
    rw [show natToF 9558 = 9558 from rfl,
        show natToF 9560 = 9560 from rfl,
        show natToF 9552 = 9552 from rfl,
        show natToF 9554 = 9554 from rfl,
        show natToF 16010 = 16010 from rfl,
        show natToF 9764 = 9764 from rfl,
        show natToF 9766 = 9766 from rfl,
        show natToF 0 = 0 from rfl,
        show natToF (2 ^ 17 - 1) = 131071 from rfl]
    ring

theorem row_length (t : EF) (i : ℕ) (v : F) (n k : ℕ) :
    (rowValues m fp t i v n k).length = k + n := by
  rw [rowValues, List.length_append, airs_length, airs_length]

theorem dot_rows (t : EF) (p v : F) (i n k : ℕ) :
    Verifier.dotProduct (efs m p (k + n)) (rowValues m fp t i v n k) =
      dotSum m false (v + natToF (5 * n)) p k + dotSum m false v (p + natToF (5 * k)) n -
        t * lineScale m fp *
          (dotSum m false (MaskedLayer.atPad (cell m (fp + 123)) i + natToF (5 * n)) p k +
            dotSum m false (MaskedLayer.atPad (cell m (fp + 123)) i) (p + natToF (5 * k)) n) := by
  rw [rowValues, efs_add, Air.dotProduct_append, airs_length, List.take_left' (length_efs _ _ _),
    List.drop_left' (length_efs _ _ _), dot_airs, dot_airs]
  simp only [MaskedLayer.atPad, Nat.mul_add, natToF_add, add_assoc]
  ring

theorem exec_segment (h : MaskedStart.Checked Poseidon.permute m fp) (t : EF) :
    Segment m t (cell m (fp + 16559) + 5) (cell m (fp + 16621)) (ef m (fp + 16565))
      (ef m (fp + 16575)) (ef m (fp + 16605)) (ef m (fp + 16627))
      (rowValues m fp t 1584 (cell m (fp + 15912)) 20 2) := by
  obtain ⟨p, pad, v, d1, a1, w, d2, next, d3, a2, d4, ptr, mask, last, term, total⟩ := h.execAir
  rw [← p, Segment, row_length, dot_rows, MaskedLayer.atPad, lineScale, ← (afterFacts h.air.line 10).1]
  constructor
  · rw [last, next, add_assoc]
    rfl
  · rw [a2, a1, total, term, ptr, mask, dotSum_of m (by decide) d1, dotSum_of m (by decide) d2,
      dotSum_of m (by decide) d3, dotSum_of m (by decide) d4, v, w, pad, next,
      show natToF (5 * 1584) = 7920 from rfl, show natToF (5 * 20) = 100 from rfl,
      show natToF (5 * 2) = 10 from rfl]
    ring

theorem ext_segment (h : MaskedStart.Checked Poseidon.permute m fp) (t : EF) :
    Segment m t (cell m (fp + 16988) + 5) (cell m (fp + 17050)) (ef m (fp + 16994))
      (ef m (fp + 17004)) (ef m (fp + 17034)) (ef m (fp + 17056))
      (rowValues m fp t 1606 (cell m (fp + 15937)) 29 13) := by
  obtain ⟨p, pad, v, d1, a1, w, d2, next, d3, a2, d4, ptr, mask, last, term, total⟩ := h.extAir
  rw [← p, Segment, row_length, dot_rows, MaskedLayer.atPad, lineScale, ← (afterFacts h.air.line 10).1]
  constructor
  · rw [last, next, add_assoc]
    rfl
  · rw [a2, a1, total, term, ptr, mask, dotSum_of m (by decide) d1, dotSum_of m (by decide) d2,
      dotSum_of m (by decide) d3, dotSum_of m (by decide) d4, v, w, pad, next,
      show natToF (5 * 1606) = 8030 from rfl, show natToF (5 * 29) = 145 from rfl,
      show natToF (5 * 13) = 65 from rfl]
    ring

theorem perm_segment (b : Blocks m fp) (h : MaskedStart.Checked Poseidon.permute m fp) (t : EF) :
    Segment m t (cell m (fp + 17795) + 5) (cell m (fp + 17840)) (ef m (fp + 17801))
      (ef m (fp + 17811)) (ef m (fp + 17823)) (ef m (fp + 17846))
      (airs m fp t 1648 (cell m (fp + 15961)) 110) := by
  obtain ⟨p, pad, d1, a1, w, d2, ptr, add, last, term, total, _⟩ := h.permAir
  rw [← p, Segment, airs_length, dot_airs, MaskedLayer.atPad, lineScale, ← (afterFacts h.air.line 10).1]
  refine ⟨last, ?_⟩
  rw [a1, total, term, ptr, add, w, b.memory.zero, dotSum_of m (by decide) d1,
    dotSum_of m (by decide) d2, pad, show natToF (5 * 1648) = 8240 from rfl]
  ring

theorem initial_segment (b : Blocks m fp) (h : MaskedStart.Checked Poseidon.permute m fp) (t : EF) :
    Segment m t (cell m (fp + 16071)) (cell m (fp + 17840)) 0 0
      (ef m (fp + 17823)) (ef m (fp + 17846)) (initialValues m fp t) := by
  have ex := (header_segment b h.start h.exec t).append (products_segment h.exec.2 t)
  have ext := (ex.append (exec_segment h t)).append (products_segment h.ext t)
  have pos := (ext.append (ext_segment h t)).append (products_segment h.perm t)
  exact pos.append (perm_segment b h t)

end ZkGuest.Reader.Masked
