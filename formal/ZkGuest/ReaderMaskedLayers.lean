module

public import ZkGuest.ReaderMaskedLayer

@[expose] public section

/-! Iteration preserves the point, both affine claims and the exact order of the two equations written by each layer. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedLayer (Row first atPad)

variable {m : Memory} {fp : F} {k n : ℕ} {x y : Row} {q : Claims} {l : Ledger}
    (zeros : cells m 8 8 = List.replicate 8 0) (zero : ef m 8 = 0) (one : ef m 32 = 1)

include zeros zero one in
theorem layer_span (lo : 5 ≤ k) (hi : k < 24)
    (post : MaskedLayer.Post Poseidon.permute m k x y fp) (row : RowAt m fp k x q l) :
    ∃ q' l', RowAt m fp (k + 1) y q' l' ∧
      Span m x.fs y.fs false false (cost k) ((layer k q).run l) (.yield q', l') := by
  obtain ⟨s, f, st, c, v, p, u, cc, pos, dst, sum, src, count, claim, wt, half, ptr, point,
    addrC, addrW, left, lp, right, rp, hp, check, con, lin, tab, nc, dc, nw, dw, lastBit⟩ := post
  obtain ⟨⟨pt, num, den⟩, entry, slots, locN, locD, kept⟩ := row
  have input : Stored m (cell m (fp + 3)) (cell m (f + 4)) (cell m (f + 5))
      (combined q (ef m (s + 8))) := by
    rw [Stored, claim, wt]
    simpa only [combined, one_mul] using num.pair den 1 (ef m (s + 8))
  have data := sum_data zeros zero one count (by omega) (by unfold P; omega) sum
  obtain ⟨r, last, lr, ll, rel, val, run⟩ := sumcheck (l := l) data (by omega) input half (ptr.trans
    (congrArg (atPad _) entry.symm)) (local_pair _ _ locN locD)
  rw [addrC, addrW] at rel
  rw [src, point] at run
  rw [eq_prod, ← pt] at con lin
  let j := first k + 4 * k
  let h := innerLine j (ef m (s + 8)) (efs m c 2, ef m (st + 8), efs m v 4)
  let beta := ef m (y.fs + 8)
  let sc := efs m y.point k
  let eq := equation q sc last h.2
  let next := (sc ++ [beta], atBeta beta h.1 0, atBeta beta h.1 2)
  let out : Ledger := ⟨first (k + 1), (l.relations ++ [r]) ++ [eq]⟩
  have step : (checkedLedger l (k * (3 + 1)) r).next = j := by
    rw [checkedLedger, entry, Nat.mul_comm k]
  refine ⟨next, out, ⟨?_, rfl, ?_, ?_⟩, ?_⟩
  · obtain ⟨num', den'⟩ := line_values (alpha := ef m (s + 8)) v (st + 8) c j tab (cell m (fp + 3))
    refine ⟨by rw [efs_succ, lastBit], ?_, ?_⟩
    · rw [nc, nw]
      exact num'
    · rw [dc, dw]
      exact den'
  · rw [show 2 * (k + 1 - 5) = 2 * (k - 5) + 1 + 1 by omega]
    exact (slots.push rel).push (line_relation (i := j) (q := q) (pt := sc) val hp check con lin)
  · have bound : out.next = j + 4 + 2 := by
      change first (k + 1) = _
      rw [first_succ lo, Nat.mul_comm k]
    have enough : l.next + k * (3 + 1) ≤ out.next := by rw [bound, ← step]; exact Nat.le_add_right _ 6
    have inner : Bounded out.next h.1 :=
      local_lineValues j (j + 4) 2 _ _ _ (efs m v 4) (by simp [efs, bound])
    have value : Local out.next h.2 := local_lineImage j (j + 4) 2 _ _ _ _ (by rw [bound])
    have prior := (kept.mono ((Nat.le_add_right _ _).trans enough)).push (lr.mono enough)
    exact ⟨local_atBeta inner beta 0, local_atBeta inner beta 2,
      prior.push (local_pair _ _ (ll.mono enough) value)⟩
  · rw [layer_run]
    refine (advanceSpan zeros (pos_duplex _ _ pos) dst).start (squeeze.start ?_)
    refine run.bind ((read_inner left lp right rp).bind (k := 0) ?_)
    refine squeeze.start ?_
    simp only [finishRow, List.reverse_reverse, step]
    have after : checkedLedger (checkedLedger l (k * (3 + 1)) r) (4 + 2) eq = out := by
      simp only [checkedLedger, out, first_succ lo, entry, Nat.add_assoc]
    rw [show equation q (efs m y.point k) last h.2 = eq from rfl, after]
    exact Span.result _

def layerCost (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cost k + layerCost (k + 1) n

include zeros zero one in
theorem layers_span (lo : 5 ≤ k) (hi : k + n ≤ 24)
    (posts : MaskedLayer.Chain Poseidon.permute m fp k n x y) (row : RowAt m fp k x q l) :
    ∃ q' l', RowAt m fp (k + n) y q' l' ∧ Span m x.fs y.fs false false (layerCost k n)
      ((forIn (List.range' k n) q layer).run l) (q', l') := by
  induction n generalizing k x q l with
  | zero =>
    rw [MaskedLayer.Chain] at posts
    subst y
    refine ⟨q, l, row, ?_⟩
    rw [List.range'_zero, List.forIn_nil, StateT.run_pure, layerCost]
    exact Span.result _
  | succ n ih =>
    rw [MaskedLayer.Chain] at posts
    obtain ⟨z, post, rest⟩ := posts
    obtain ⟨q', l', middle, pass⟩ := layer_span zeros zero one lo (by omega) post row
    obtain ⟨q'', l'', valid, span⟩ := ih (by omega) (by omega) rest middle
    rw [show k + (n + 1) = k + 1 + n by omega]
    refine ⟨q'', l'', valid, ?_⟩
    rw [List.range'_succ, List.forIn_cons, StateT.run_bind, layerCost]
    exact pass.bind span

end ZkGuest.Reader.Masked
