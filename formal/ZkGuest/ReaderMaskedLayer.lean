module

public import ZkGuest.ReaderMaskedLine
public import ZkGuest.ReaderMaskedResume

@[expose] public section

/-! A layer consumes one masked sumcheck and a line of four values. Its two equations occupy consecutive slots in both relation arrays. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedLayer (Row first atPad)

def recorded (m : Memory) (a c w : F) (n : ℕ) (rs : List Affine) : Prop :=
  rs.length = n ∧ ∀ (i : ℕ) (r : Affine), rs[i]? = some r →
    Stored m a (atPad c i) (atPad w i) r

variable {m : Memory} {a c w f p v t b u : F} {n k : ℕ} {rs : List Affine} {r : Affine}

theorem recorded.empty (m : Memory) (a c w : F) : recorded m a c w 0 [] := by
  simp [recorded]

theorem recorded.push (h : recorded m a c w n rs) (next : Stored m a (atPad c n) (atPad w n) r) :
    recorded m a c w (n + 1) (rs ++ [r]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i q hi
  by_cases lt : i < rs.length
  · exact h.2 _ _ (by rwa [List.getElem?_append_left lt] at hi)
  rw [List.getElem?_append_right (by omega), h.1] at hi
  cases e : i - n with
  | zero =>
    have := h.1
    have same : i = n := by omega
    subst i
    have eq : r = q := by simpa using hi
    exact eq ▸ next
  | succ j => simp [e] at hi

def MatchRow (m : Memory) (a : F) (k : ℕ) (row : Row) (q : Claims) : Prop :=
  q.1 = efs m row.point k ∧ Form (pad m a) q.2.1 row.num row.numWeight ∧
    Form (pad m a) q.2.2 row.den row.denWeight

def atBeta (beta : EF) (inner : List Affine) (i : ℕ) :=
  Affine.combine [(1 - beta, inner.getD i (.const 0)), (beta, inner.getD (i + 1) (.const 0))]

def combined (q : Claims) (alpha : EF) :=
  Affine.combine [(1, q.2.1), (alpha, q.2.2)]

def equation (q : Claims) (point : List EF) (summand image : Affine) :=
  Affine.combine [(1, summand), (0 - eqPoly q.1 point, image)]

def layer (k : ℕ) (q : Claims) : ZkM Id (ForInStep Claims) := do
  let alpha ← (do Verifier.duplex Poseidon.permute; sampleEF Poseidon.permute : VerifierM Id EF)
  let (scPoint, last) ← zkSumcheck Poseidon.permute k 3 (combined q alpha)
  let (inner, img) ← line Poseidon.permute 4 2 (layerCheck alpha)
  let beta ← (sampleEF Poseidon.permute : VerifierM Id EF)
  assertZero (equation q scPoint.reverse last img)
  pure (.yield (scPoint.reverse ++ [beta], atBeta beta inner 0, atBeta beta inner 2))

theorem first_succ (h : 5 ≤ k) : first (k + 1) = first k + k * (3 + 1) + 4 + 2 := by
  have e : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
    rw [Nat.add_sub_cancel, Nat.mul_sub, Nat.mul_one, Nat.add_mul, one_mul]
    have := Nat.le_mul_of_pos_right k (show 0 < k by omega)
    omega
  have ge : 20 ≤ k * (k - 1) := Nat.mul_le_mul h (show 4 ≤ k - 1 by omega)
  unfold first
  rw [e]
  omega

theorem beta_pair (tab : EqTable m 1 b u) (a v : F) (i : ℕ) (r : EF) :
    Form (pad m a)
      (Affine.combine [(1 - ef m b, value i r (ef m v)), (ef m b, value (i + 1) r (ef m (v + 5)))])
      (dotSum m false v u 2) (r * dotSum m false (atPad a i) u 2) := by
  have h := (value_form (m := m) a i r (ef m v)).pair
    (value_form a (i + 1) r (ef m (v + 5))) (1 - ef m b) (ef m b)
  rw [dot_pair tab, dot_pair tab]
  rw [pad_at, show natToF (5 * 1) = 5 from rfl] at h
  convert h using 1
  unfold pad atPad
  ring

def innerLine (j : ℕ) (alpha : EF) (raw : List EF × EF × List EF) :=
  lineForms j (j + 4) 2 (layerCheck alpha) raw.1 raw.2.1 raw.2.2

def finishRow (q : Claims) (sc : (List EF × Affine) × Ledger) (inner : List Affine × Affine)
    (beta : EF) : ForInStep Claims × Ledger :=
  (.yield (sc.1.1.reverse ++ [beta], atBeta beta inner.1 0, atBeta beta inner.1 2),
    checkedLedger sc.2 (4 + 2) (equation q sc.1.1.reverse sc.1.2 inner.2))

theorem layer_run (k : ℕ) (q : Claims) (l : Ledger) :
    (layer k q).run l = (do
      Verifier.duplex Poseidon.permute
      let alpha ← sampleEF Poseidon.permute
      let sc ← (zkSumcheck Poseidon.permute k 3 (combined q alpha)).run l
      let raw ← lineRead 4 2
      let beta ← sampleEF Poseidon.permute
      pure (finishRow q sc (innerLine sc.2.next alpha raw) beta)) := by
  simp only [layer, assertZero, modify, StateT.run_bind, StateT.run_modifyGet, StateT.run_monadLift,
    StateT.run_pure, line_run, monadLift_self, bind_assoc, pure_bind, finishRow, checkedLedger]
  rfl

theorem line_values {alpha : EF} (v t c : F) (j : ℕ) (tab : EqTable m 1 b u) (a : F) :
    let inner := (innerLine j alpha (efs m c 2, ef m t, efs m v 4)).1
    Form (pad m a) (atBeta (ef m b) inner 0) (dotSum m false v u 2)
      (ef m t * dotSum m false (atPad a j) u 2) ∧
    Form (pad m a) (atBeta (ef m b) inner 2) (dotSum m false (v + 10) u 2)
      (ef m t * dotSum m false (atPad a (j + 2)) u 2) := by
  dsimp only [innerLine, lineForms]
  rw [efs_four]
  refine ⟨beta_pair tab a v j _, ?_⟩
  have h := beta_pair tab a (v + 10) (j + 2) (ef m t)
  rw [add_assoc v, show (10 : F) + 5 = 15 from rfl] at h
  exact h

theorem line_check (m : Memory) (v : F) (alpha : EF) :
    layerCheck alpha (efs m v 4) = MaskedLayer.check m v alpha := by
  rw [efs_four, MaskedLayer.check, layerCheck]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

theorem line_relation {i : ℕ} {alpha cc : EF} {pt : List EF} {q : Claims}
    {last : Affine} {lc lw : EF}
    (hl : Form (pad m a) last lc lw)
    (hp : Powers m 3 t p)
    (check : MaskedLayer.check m v alpha = dotSum m false c (p + 5) 2 + cc)
    (con : lc = eqPoly q.1 pt * cc + ef m b)
    (lin : ef m u = lw + eqPoly q.1 pt * dotSum m false (atPad a (i + 4)) (p + 5) 2) :
    Stored m a b u (equation q pt last
      (innerLine i alpha (efs m c 2, ef m t, efs m v 4)).2) := by
  have chk := image (d := 2) hp c a v i (i + 4) 4 (layerCheck alpha)
  rw [line_check, check, add_sub_cancel_left] at chk
  have rel := hl.pair chk 1 (0 - eqPoly q.1 pt)
  rw [con, show 1 * (eqPoly q.1 pt * cc + ef m b) + (0 - eqPoly q.1 pt) * cc =
    ef m b by ring, show 1 * lw + (0 - eqPoly q.1 pt) *
      (0 - dotSum m false (atPad a (i + 4)) (p + 5) 2) = ef m u by rw [lin]; ring] at rel
  exact rel

theorem read_inner {fs st dst : F}
    (one : Receipt Poseidon.permute m 2 fs st c)
    (left : ∀ i, 10 ≤ i → i < 16 → cell m (c + natToF i) = 0)
    (two : Receipt Poseidon.permute m 3 st dst v)
    (right : ∀ i, 20 ≤ i → i < 24 → cell m (v + natToF i) = 0) :
    Span m fs dst false true 40 (lineRead 4 2) (efs m c 2, ef m (st + 8), efs m v 4) := by
  rw [lineRead]
  refine (receive (n := 2) (k := 1) rfl one.1 left).bind (k := 24) ?_
  refine squeeze.start ((receive (n := 4) (k := 2) rfl two.1 right).bind (k := 0) ?_)
  exact Span.result _

def Bounded (N : ℕ) (rs : List Affine) : Prop := ∀ r ∈ rs, Local N r

theorem Bounded.mono {N N' : ℕ} (h : Bounded N rs) (le : N ≤ N') : Bounded N' rs :=
  fun r hr => (h r hr).mono le

theorem Bounded.push {N : ℕ} (h : Bounded N rs) (next : Local N r) : Bounded N (rs ++ [r]) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · exact (List.mem_singleton.mp ha).symm ▸ next

def Within (N : ℕ) (q : Claims) (rs : List Affine) :=
  Local N q.2.1 ∧ Local N q.2.2 ∧ Bounded N rs

theorem local_atBeta {N : ℕ} {forms : List Affine} (h : Bounded N forms) (beta : EF) (i : ℕ) :
    Local N (atBeta beta forms i) :=
  local_pair _ _ (local_getD h _) (local_getD h _)

def RowAt (m : Memory) (fp : F) (k : ℕ) (x : Row) (q : Claims) (l : Ledger) : Prop :=
  MatchRow m (cell m (fp + 3)) k x q ∧ l.next = first k ∧
    recorded m (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5)) (2 * (k - 5)) l.relations ∧
    Within l.next q l.relations

def cost (k : ℕ) := sumCells 3 k + 40

end ZkGuest.Reader.Masked
