module

public import ZkGuest.ReaderMaskedLayers
public import ZkGuest.ReaderLine

@[expose] public section

/-! The first 64 forms describe two tables. Their common point follows the line draw and their numerator is recorded after the layers. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedLayer (Row atPad)

def topClaims (point : List EF) (xs : List Affine) : Claims :=
  (point, Affine.combine (List.zip (evalEq point) (xs.take 32)),
   Affine.combine (List.zip (evalEq point) (xs.drop 32)))

def topForms (raw : LineData) := lineForms 0 64 32 topNumerator raw.1 raw.2.1 raw.2.2

def topLedger : Ledger := ⟨96, []⟩

variable {m : Memory} {fp a v w t c p : F} {x : Row}

theorem split_values (m : Memory) (r : EF) (v : F) :
    let xs := values 0 r (efs m v 64)
    xs.take 32 = values 0 r (efs m v 32) ∧
    xs.drop 32 = values 32 r (efs m (v + 160) 32) := by
  dsimp only
  rw [show 64 = 32 + 32 from rfl, efs_add, values_append, Nat.zero_add]
  have hl : (efs m v 32).length = 32 := by simp [efs]
  have le : (values 0 r (efs m v 32)).length = 32 := by simp [values, hl]
  rw [hl, List.take_left' le, List.drop_left' le]
  exact ⟨rfl, rfl⟩

theorem at_point (a v : F) (i : ℕ) (r : EF) (table : EqTable m 5 p w) :
    Form (pad m a)
      (Affine.combine ((evalEq (efs m p 5)).zip (values i r (efs m v 32))))
      (dotSum m false v w 32) (r * dotSum m false (atPad a i) w 32) := by
  rw [← eqTable_eval, ← table]
  exact values_form _ _ _ _ _ _

def numerator (m : Memory) (fp : F) := (topForms (lineData m fp)).2

def topInput (m : Memory) (fp p : F) :=
  topClaims (efs m p 5) (topForms (lineData m fp)).1

theorem start (zero : cells m 8 8 = List.replicate 8 0)
    (h : MaskedTop.Post Poseidon.permute m x fp) :
    Stored m (cell m (fp + 3)) (atPad (cell m (fp + 4)) 38) (atPad (cell m (fp + 5)) 38)
      (numerator m fp) ∧
    RowAt m fp 5 x (topInput m fp x.point) topLedger ∧
    Span m (cell m (fp + 2)) (cell m (fp + 17)) false true lineCells topLine (lineData m fp) ∧
    Span m (cell m (fp + 17)) x.fs true false 0 (sampleEFs Poseidon.permute 5)
      (efs m x.point 5) := by
  obtain ⟨line, pow, table, hp, con, lin, sample, eq, nc, dc, nw, dw⟩ := h
  refine ⟨?_, ⟨?_, rfl, recorded.empty _ _ _ _, ?_⟩, line.run.1, squeezeMany zero rfl sample⟩
  · have h := image (d := 32) hp (cell m (fp + 14)) (cell m (fp + 3))
      (cell m (fp + 18)) 0 64 64 topNumerator
    rw [con, add_sub_cancel_left, show atPad (cell m (fp + 3)) 64 = cell m (fp + 3) + 320
      from rfl, lin, add_sub_cancel_left] at h
    exact h
  · let r := ef m (cell m (fp + 15))
    let v := cell m (fp + 18)
    let p := cell m (fp + 3)
    obtain ⟨take, drop⟩ := split_values m r v
    change MatchRow m p 5 x (topClaims (efs m x.point 5) (values 0 r (efs m v 64)))
    rw [topClaims, take, drop, MatchRow]
    dsimp only
    rw [nc, dc, nw, dw]
    have num := at_point p v 0 r eq
    rw [atPad, Nat.mul_zero, natToF_zero, add_zero] at num
    exact ⟨rfl, num, at_point p (v + 160) 32 r eq⟩
  · let z := lineData m fp
    have inv := zkGkrInv_start {} z.1 z.2.1
      (show z.2.2.length = 64 by simp [z, lineData, efs])
      (show (efs m x.point 5).length = 5 by simp [efs])
    exact ⟨inv.num, inv.den, fun _ hr => absurd hr List.not_mem_nil⟩

def readCost := lineCells + layerCost 5 19

theorem read_size : readCost = 7776 := by decide

theorem quotient_eq :
    verifyGkrQuotientZk (m := Id) Poseidon.permute 24 =
      (line Poseidon.permute 64 32 topNumerator >>= fun forms =>
        (monadLift (sampleEFs Poseidon.permute 5 : VerifierM Id (List EF)) : ZkM Id (List EF))
          >>= fun point =>
        forIn (List.range' 5 19) (topClaims point forms.1) layer >>= fun y =>
        pure (forms.2, y)) := by
  unfold verifyGkrQuotientZk
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel,
    Nat.div_one]
  rfl

theorem quotient_run :
    (verifyGkrQuotientZk (m := Id) Poseidon.permute 24).run {} =
      (do
        let raw ← topLine
        let point ← sampleEFs Poseidon.permute 5
        let y ← (forIn (List.range' 5 19) (topClaims point (topForms raw).1) layer).run topLedger
        pure (((topForms raw).2, y.1), y.2)) := by
  rw [quotient_eq]
  simp only [StateT.run_bind, line_run, StateT.run_monadLift, monadLift_self, StateT.run_pure,
    bind_assoc, pure_bind]
  rfl

def Accepted (m : Memory) (fp : F) (out : Fraction) (l : Ledger) : Prop :=
  MatchRow m (cell m (fp + 3)) 24 (MaskedTop.result m fp) out.2 ∧
    l.next = 1274 ∧
    recorded m (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5)) 39 (l.relations ++ [out.1]) ∧
    Within l.next out.2 (l.relations ++ [out.1])

theorem quotient_span (zeros : cells m 8 8 = List.replicate 8 0)
    (zero : ef m 8 = 0) (one : ef m 32 = 1) (h : MaskedTop.Quotient Poseidon.permute m fp) :
    ∃ out l, Accepted m fp out l ∧ Span m (cell m (fp + 2)) (cell m (fp + 6))
      false false readCost ((verifyGkrQuotientZk Poseidon.permute 24).run {}) (out, l) := by
  obtain ⟨x, top, posts⟩ := h
  obtain ⟨r, row, line, draw⟩ := start zeros top
  obtain ⟨y, l, ⟨valid, count, slots, ln, ld, kept⟩, span⟩ := layers_span zeros zero one
    (by decide) (by decide) posts row
  have small : Local l.next (numerator m fp) :=
    local_lineImage 0 64 32 _ _ _ _ (by rw [count]; decide)
  refine ⟨(numerator m fp, y), l, ⟨valid, count, slots.push r, ln, ld, kept.push small⟩, ?_⟩
  rw [quotient_run]
  refine line.bind (draw.start ?_)
  exact span.bind (k := 0) (Span.result _)

end ZkGuest.Reader.Masked
