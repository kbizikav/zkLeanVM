module

public import LeanVM.Hiding.StepTrees
public import LeanVM.Hiding.Stages

@[expose] public section

/-!
# The honest prover, written as it runs

The algebraic model's view is a function of all the challenges. The honest prover computes each
message from the challenges read before it, so its moves are on the schedule by construction;
they are the view's moves because each message of the view reads only those challenges.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs LeanVM.ZeroKnowledge

variable {α β : Type}

theorem Seg.mv_bind (s : Seg α) (f : α → Seg β) (R : List Half) :
    (s.bind f).mv R = s.mv (R.take (draws s.pat)) ++
      (f (s.val (R.take (draws s.pat)))).mv (R.drop (draws s.pat)) := rfl

theorem Seg.val_bind (s : Seg α) (f : α → Seg β) (R : List Half) :
    (s.bind f).val R = (f (s.val (R.take (draws s.pat)))).val (R.drop (draws s.pat)) := rfl

/-- Two continuations that make the same moves on what the first segment read. -/
theorem Seg.mv_bind_congr (s : Seg α) {f g : α → Seg β} {R : List Half}
    (h : (f (s.val (R.take (draws s.pat)))).mv (R.drop (draws s.pat)) =
      (g (s.val (R.take (draws s.pat)))).mv (R.drop (draws s.pat))) :
    (s.bind f).mv R = (s.bind g).mv R := by
  rw [Seg.mv_bind, Seg.mv_bind, h]

namespace Seg

/-- A line on its inputs and pads (`Line.sent`), the point computed once the challenge is read. -/
def lineH {n d : ℕ} (v : Line.Input n d) (r : Line.Coins n d EF) : Seg EF :=
  (sendEFs d (List.ofFn (v.coeffs r.1 + r.2))).bind fun _ => ef.bind fun t =>
    (sendEFs n (List.ofFn fun i => v.values i + t * r.1 i)).bind fun _ => ret t

/-- A masked sumcheck after its multiplier is read. -/
def batchRest {n d : ℕ} (m : Batch.View n d) (eps : EF) : Seg (EF × List EF) :=
  (sendEFs 1 [m.2]).bind fun _ =>
    (rounds d 0 (List.ofFn fun j => List.ofFn (m.1 j)) m.2).bind fun xs => ret (eps, xs)

/-- A masked sumcheck on its input and masks (`Batch.sent`), the multiplier its own. -/
def batchH {n d : ℕ} (v : Batch.Input n d) (r : Batch.Coins n d EF) : Seg (EF × List EF) :=
  (act .dup).bind fun _ => ef.bind fun eps => batchRest (Batch.sent { v with eps } r) eps

def layerH {n : ℕ} (v : Batch.Input n 3 × Line.Input 4 2) (r : Batch.Coins n 3 EF × Line.Coins 4 2 EF) :
    Seg LayerDraws :=
  (act .dup).bind fun _ => ef.bind fun alpha => (batchH v.1 r.1).bind fun ep =>
    (lineH v.2 r.2).bind fun t => ef.bind fun beta => ret (alpha, ep.1, ep.2, t, beta)

end Seg

/-- Segments in turn whose first parts draw alike and move alike on the challenges given. -/
theorem Seg.mv_bind_same {s t : Seg α} {f g : α → Seg β} (hst : Same s t) {R : List Half}
    (h1 : s.mv (R.take (draws t.pat)) = t.mv (R.take (draws t.pat)))
    (h2 : (f (t.val (R.take (draws t.pat)))).mv (R.drop (draws t.pat)) =
      (g (t.val (R.take (draws t.pat)))).mv (R.drop (draws t.pat))) :
    (s.bind f).mv R = (t.bind g).mv R := by
  obtain ⟨hp, hv⟩ := hst
  rw [Seg.mv_bind, Seg.mv_bind, hp, hv, h1, h2]

theorem batch_eq {n d : ℕ} (m : Batch.View n d) :
    Seg.batch m = (Seg.act .dup).bind fun _ => Seg.ef.bind fun eps => Seg.batchRest m eps := rfl

theorem same_lineH {n d : ℕ} (v : Line.Input n d) (r : Line.Coins n d EF) (m : Line.Coins n d EF) :
    Same (Seg.lineH v r) (Seg.line m) :=
  (same_send _ _ _).bind fun _ => (Same.refl _).bind fun _ => (same_send _ _ _).bind fun _ => Same.refl _

theorem same_batchH {n d : ℕ} (v : Batch.Input n d) (r : Batch.Coins n d EF) (m : Batch.View n d) :
    Same (Seg.batchH v r) (Seg.batch m) :=
  (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (same_send _ _ _).bind fun _ =>
    (same_rounds _ _ _ _ _ _ (by simp)).bind fun _ => Same.refl _

/-! What a wire segment reads and when, written on one choice of its messages. -/

theorem line_pat {n d : ℕ} (m : Line.Coins n d EF) : (Seg.line m).pat = (Seg.line (n := n) (d := d) 0).pat :=
  (same_line _ _).1
theorem line_val {n d : ℕ} (m : Line.Coins n d EF) : (Seg.line m).val = (Seg.line (n := n) (d := d) 0).val :=
  (same_line _ _).2
theorem batch_pat {n d : ℕ} (m : Batch.View n d) : (Seg.batch m).pat = (Seg.batch (n := n) (d := d) 0).pat :=
  (same_batch _ _).1
theorem batch_val {n d : ℕ} (m : Batch.View n d) : (Seg.batch m).val = (Seg.batch (n := n) (d := d) 0).val :=
  (same_batch _ _).2

theorem lineH_eq {n d : ℕ} (v : Line.Input n d) (r : Line.Coins n d EF) (m₀ : Line.Coins n d EF)
    {R : List Half} {t : EF} (ht : t = (Seg.line m₀).val R) :
    (Seg.lineH v r).mv R = (Seg.line (Line.sent v t r)).mv R := by
  subst ht
  simp only [Seg.lineH, Seg.line, Seg.bind, Seg.ret, Line.sent]
  rfl

theorem batchH_eq {n d : ℕ} (v : Batch.Input n d) (r : Batch.Coins n d EF) (m₀ : Batch.View n d)
    {R : List Half} {e : EF} (he : e = ((Seg.batch m₀).val R).1) :
    (Seg.batchH v r).mv R = (Seg.batch (Batch.sent { v with eps := e } r)).mv R := by
  subst he
  simp only [Seg.batchH, batch_eq, Seg.batchRest, Seg.bind, Seg.ret]

theorem layerH_eq {n : ℕ} (v : Batch.Input n 3 × Line.Input 4 2)
    (r : Batch.Coins n 3 EF × Line.Coins 4 2 EF) (m₀ : Batch.View n 3 × Line.Coins 4 2 EF)
    {R : List Half} {e t : EF} (he : e = ((Seg.layer m₀).val R).2.1)
    (ht : t = ((Seg.layer m₀).val R).2.2.2.1) :
    (Seg.layerH v r).mv R =
      (Seg.layer (Batch.sent { v.1 with eps := e } r.1, Line.sent v.2 t r.2)).mv R := by
  refine Seg.mv_bind_congr _ (Seg.mv_bind_congr _ ?_)
  refine Seg.mv_bind_same (same_batchH _ _ _) (batchH_eq _ _ 0 ?_) ?_
  · rw [he]; simp only [Seg.layer, Seg.val_bind, batch_pat, batch_val, line_pat, line_val]; rfl
  refine Seg.mv_bind_same (same_lineH _ _ _) (lineH_eq _ _ 0 ?_) rfl
  rw [ht]; simp only [Seg.layer, Seg.val_bind, batch_pat, batch_val, line_pat, line_val]; rfl

theorem layer_pat {n : ℕ} (m : Batch.View n 3 × Line.Coins 4 2 EF) :
    (Seg.layer m).pat = (Seg.layer (n := n) 0).pat := (same_layer _ _).1
theorem layer_val {n : ℕ} (m : Batch.View n 3 × Line.Coins 4 2 EF) :
    (Seg.layer m).val = (Seg.layer (n := n) 0).val := (same_layer _ _).2

theorem same_layerH {n : ℕ} (v : Batch.Input n 3 × Line.Input 4 2)
    (r : Batch.Coins n 3 EF × Line.Coins 4 2 EF) (m : Batch.View n 3 × Line.Coins 4 2 EF) :
    Same (Seg.layerH v r) (Seg.layer m) :=
  (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (same_batchH _ _ _).bind fun _ =>
    (same_lineH _ _ _).bind fun _ => (Same.refl _).bind fun _ => Same.refl _

/-- **Segments in turn move alike** when each moves alike wherever it reads what the whole read
there. -/
theorem seq_mv_eq {P : ℕ → α → Prop} (d₀ : α) : ∀ {ss ts : List (Seg α)} (hst : List.Forall₂ Same ss ts),
    (∀ i (h : i < ts.length) R, P i ((ts[i]'h).val R) →
      (ss[i]'(by rw [hst.length_eq]; exact h)).mv R = (ts[i]'h).mv R) →
    ∀ R, (∀ i, i < ts.length → P i (((Seg.seq ts).val R).getD i d₀)) →
      (Seg.seq ss).mv R = (Seg.seq ts).mv R
  | [], [], .nil, _, _, _ => rfl
  | s :: ss, t :: ts, .cons hst hsts, h, R, hP => by
    refine Seg.mv_bind_same hst (h 0 (by simp) _ (by simpa [Seg.seq, Seg.val_bind, Seg.ret] using hP 0 (by simp))) ?_
    refine Seg.mv_bind_same (same_seq _ _ hsts) ?_ rfl
    refine seq_mv_eq (P := fun i => P (i + 1)) d₀ hsts (fun i hi R' hR' => h (i + 1) (by simp; omega) R' hR')
      _ fun i hi => ?_
    simpa [Seg.seq, Seg.val_bind, Seg.ret] using hP (i + 1) (by simp; omega)

variable {s : Piop.Shape} {c : WhirConfig}

/-- The argument on the honest inputs `w` and the pads `pd` (`Piop.messages`). -/
def Seg.argumentH (w : Piop.Input s) (pd : Piop.Coins s EF) : Seg ArgDraws :=
  (lineH w.top pd.1).bind fun top => (efs 5).bind fun topPoint =>
  (seq ((List.finRange s.layers).map fun i => layerH (w.layer i) (pd.2.1 i))).bind fun ls =>
  (seq ((List.ofFn (w.values + pd.2.2.1)).map fun x => sendEFs 1 [x])).bind fun _ =>
  ef.bind fun alpha => (batchH w.air pd.2.2.2.1).bind fun ep =>
  (lineH w.columns pd.2.2.2.2).bind fun last =>
  (efs 3).bind fun memory => (act .dup).bind fun _ => ef.bind fun eta =>
  ret ⟨top, topPoint, ls, alpha, ep.1, ep.2, last, memory, eta⟩

theorem argument_pat (v : Piop.View s) : (Seg.argument v).pat = (Seg.argument (s := s) 0).pat :=
  (same_argument _ _).1
theorem argument_val (v : Piop.View s) : (Seg.argument v).val = (Seg.argument (s := s) 0).val :=
  (same_argument _ _).2

/-- The layers of a shape on one choice of their messages. -/
def layersRef (n : ℕ) : Seg (List Seg.LayerDraws) :=
  Seg.seq ((List.finRange n).map fun i => Seg.layer (n := 5 + i.val) 0)

theorem same_seq_layer {n : ℕ} (f : ∀ i : Fin n, Batch.View (5 + i.val) 3 × Line.Coins 4 2 EF) :
    Same (Seg.seq ((List.finRange n).map fun i => Seg.layer (f i))) (layersRef n) := by
  refine same_seq _ _ ?_
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun _ _ => same_layer _ _

/-- Sealed values on one choice of them. -/
def sealedRef (n : ℕ) : Seg (List Unit) := Seg.seq ((List.ofFn (0 : Vec n EF)).map fun x => Seg.sendEFs 1 [x])

theorem same_sealed {n : ℕ} (v : Vec n EF) :
    Same (Seg.seq ((List.ofFn v).map fun x => Seg.sendEFs 1 [x])) (sealedRef n) := by
  refine same_seq _ _ ?_
  rw [List.forall₂_iff_get]
  exact ⟨by simp, fun i _ _ => by simp only [List.get_eq_getElem, List.getElem_map]; exact same_send _ _ _⟩

theorem lines_tapeOf_zero (sd : StepDraws) : lines (tapeOf (s := s) (c := c) sd) 0 = sd.arg.top := rfl

theorem lines_tapeOf_layer (sd : StepDraws) (i : Fin s.layers) :
    lines (tapeOf (s := s) (c := c) sd) i.succ.castSucc =
      (sd.arg.layers.getD i.val (0, 0, [], 0, 0)).2.2.2.1 := by
  simp [lines, tapeOf, Nat.succ_le_of_lt i.isLt]

theorem lines_tapeOf_last (sd : StepDraws) :
    lines (tapeOf (s := s) (c := c) sd) (Fin.last _) = sd.arg.last := by
  simp [lines, tapeOf]

/-- **The honest argument moves as the view's** on the challenges `sd`, wherever the argument
reads `sd`'s. -/
theorem argumentH_eq (w : Piop.Input s) (pd : Piop.Coins s EF) (sd : StepDraws) {R : List Half}
    (hsd : sd.arg = (Seg.argument (s := s) 0).val R) :
    (Seg.argumentH w pd).mv R = (Seg.argument (Piop.messages (Piop.withDraws (piopOf sd) w)
      (lines (tapeOf (c := c) sd)) pd)).mv R := by
  have hv := congrArg (fun ad => ad) hsd
  simp only [Seg.argument, Seg.val_bind, Seg.ret, line_pat, line_val, batch_pat, batch_val] at hv
  unfold Seg.argumentH Seg.argument
  refine Seg.mv_bind_same (same_lineH _ _ _) (lineH_eq _ _ 0 ?_) ?_
  · simp only [lines_tapeOf_zero, hv, line_pat]
  refine Seg.mv_bind_congr _ ?_
  have hst : List.Forall₂ Same ((List.finRange s.layers).map fun i => Seg.layerH (w.layer i) (pd.2.1 i))
      ((List.finRange s.layers).map fun i => Seg.layer
        ((Piop.messages (Piop.withDraws (piopOf sd) w) (lines (tapeOf (c := c) sd)) pd).2.1 i)) := by
    simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun i _ => same_layerH _ _ _
  refine Seg.mv_bind_same (same_seq _ _ hst) (seq_mv_eq (P := fun i ld => ∀ h : i < s.layers,
    ((piopOf (s := s) sd).layer ⟨i, h⟩).eps = ld.2.1 ∧
      lines (tapeOf (c := c) sd) (Fin.succ ⟨i, h⟩).castSucc = ld.2.2.2.1)
    ((0, 0, [], 0, 0) : Seg.LayerDraws) hst ?_ _ ?_) ?_
  · intro i hi R' hR'
    have hi' : i < s.layers := by simpa using hi
    simp only [List.getElem_map] at hR' ⊢
    generalize hk : (List.finRange s.layers)[i]'(by simpa using hi) = k at *
    obtain rfl : k = ⟨i, hi'⟩ := by rw [← hk]; ext; simp
    obtain ⟨he, ht⟩ := hR' hi'
    rw [layer_val] at he ht
    exact layerH_eq _ _ 0 he ht
  · intro i _ h
    have hl := congrArg (fun ad => ad.layers.getD i ((0, 0, [], 0, 0) : Seg.LayerDraws)) hv
    simp only [(same_seq_layer _).1, (same_seq_layer _).2, line_pat] at hl ⊢
    exact ⟨hl ▸ rfl, by rw [lines_tapeOf_layer, hl]⟩
  refine Seg.mv_bind_same (Same.refl _) rfl (Seg.mv_bind_congr _ ?_)
  refine Seg.mv_bind_same (same_batchH _ _ _) (batchH_eq _ _ 0 ?_) ?_
  · show sd.arg.eps = _
    simp only [hv, (same_seq_layer _).1, (same_sealed _).1, line_pat, batch_pat]
  refine Seg.mv_bind_same (same_lineH _ _ _) (lineH_eq _ _ 0 ?_) rfl
  simp only [lines_tapeOf_last, hv, (same_seq_layer _).1, (same_sealed _).1, line_pat, batch_pat]

theorem same_argumentH (w : Piop.Input s) (pd : Piop.Coins s EF) (v : Piop.View s) :
    Same (Seg.argumentH w pd) (Seg.argument v) := by
  unfold Seg.argumentH Seg.argument
  refine (same_lineH _ _ _).bind fun _ => (Same.refl _).bind fun _ => ?_
  refine (same_seq _ _ ?_).bind fun _ => ?_
  · simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun i _ => same_layerH _ _ _
  refine (same_seq _ _ ?_).bind fun _ => ?_
  · rw [List.forall₂_iff_get]
    exact ⟨by simp, fun i _ _ => by simp only [List.get_eq_getElem, List.getElem_map]; exact same_send _ _ _⟩
  exact (Same.refl _).bind fun _ => (same_batchH _ _ _).bind fun _ => (same_lineH _ _ _).bind fun _ =>
    (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => Same.refl _

theorem full_lineH {n d : ℕ} (v : Line.Input n d) (r : Line.Coins n d EF) : Full (Seg.lineH v r) :=
  (full_sendEFs _ _).bind' (fun _ => rfl) fun _ => full_ef.bind' (fun _ => rfl) fun _ =>
    (full_sendEFs _ _).bind' (fun _ => rfl) fun _ => full_ret _

theorem batchRest_pat {n d : ℕ} (m m' : Batch.View n d) (eps eps' : EF) :
    (Seg.batchRest m eps).pat = (Seg.batchRest m' eps').pat := by
  simp only [Seg.batchRest, Seg.bind, Seg.ret, (same_rounds d 0 (List.ofFn fun j => List.ofFn (m.1 j))
    (List.ofFn fun j => List.ofFn (m'.1 j)) m.2 m'.2 (by simp)).1]
  rfl

theorem full_batchH {n d : ℕ} (v : Batch.Input n d) (r : Batch.Coins n d EF) : Full (Seg.batchH v r) :=
  (full_act _).bind' (fun _ => rfl) fun _ => full_ef.bind' (fun _ => batchRest_pat _ _ _ _) fun _ =>
    (full_sendEFs _ _).bind' (fun _ => rfl) fun _ => (full_rounds _ _ _ _).bind' (fun _ => rfl)
      fun _ => full_ret _

theorem full_layerH {n : ℕ} (v : Batch.Input n 3 × Line.Input 4 2)
    (r : Batch.Coins n 3 EF × Line.Coins 4 2 EF) : Full (Seg.layerH v r) :=
  (full_act _).bind' (fun _ => rfl) fun _ => full_ef.bind' (fun _ => rfl) fun _ =>
    (full_batchH _ _).bind' (fun _ => rfl) fun _ => (full_lineH _ _).bind' (fun _ => rfl) fun _ =>
      full_ef.bind' (fun _ => rfl) fun _ => full_ret _

theorem full_argumentH (w : Piop.Input s) (pd : Piop.Coins s EF) : Full (Seg.argumentH w pd) := by
  unfold Seg.argumentH
  refine (full_lineH _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_efs _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_seq _ ?_).bind' (fun _ => rfl) fun _ => ?_
  · simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact full_layerH _ _
  refine (full_seq _ ?_).bind' (fun _ => rfl) fun _ => ?_
  · simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact full_sendEFs _ _
  refine full_ef.bind' (fun _ => rfl) fun _ => ?_
  refine (full_batchH _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_lineH _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_efs _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_act _).bind' (fun _ => rfl) fun _ => ?_
  exact full_ef.bind' (fun _ => rfl) fun _ => full_ret _

/-! ## The opening -/

/-- Sumcheck rounds whose `j`-th tail is `tail` of the `j` challenges read before it, after the
challenges `xs`. -/
def Seg.roundsH (d bits : ℕ) (tail : List EF → List EF) : ℕ → List EF → EF → Seg (List EF)
  | 0, _, _ => ret []
  | k + 1, xs, target =>
    let coeffs := Batch.restore target (tail xs)
    (sendEFs (d + 1) coeffs).bind fun _ => (grind bits).bind fun _ => ef.bind fun x =>
      (roundsH d bits tail k (xs ++ [x]) (evalUnivariate coeffs x)).bind fun rest => ret (x :: rest)

theorem same_roundsH (d bits : ℕ) (tail : List EF → List EF) : ∀ (ts : List (List EF)) (xs : List EF)
    (target target' : EF), Same (Seg.roundsH d bits tail ts.length xs target) (Seg.rounds d bits ts target')
  | [], _, _, _ => Same.refl _
  | _ :: ts, xs, _, _ => (same_send _ _ _).bind fun _ => (Same.refl _).bind fun _ =>
      (Same.refl _).bind fun x => (same_roundsH d bits tail ts (xs ++ [x]) _ _).bind fun _ => Same.refl _

/-- **Rounds whose tails read only the challenges before them move as the rounds on all the
tails.** -/
theorem roundsH_eq (d bits : ℕ) (tail : List EF → List EF) : ∀ (ts : List (List EF)) (xs : List EF)
    (target : EF) (R : List Half),
    (∀ j (h : j < ts.length), tail (xs ++ ((Seg.rounds d bits ts target).val R).take j) = ts[j]) →
    (Seg.roundsH d bits tail ts.length xs target).mv R = (Seg.rounds d bits ts target).mv R
  | [], _, _, _, _ => rfl
  | t :: ts, xs, target, R, h => by
    have h0 : tail xs = t := by have := h 0 (by simp); rwa [List.take_zero, List.append_nil] at this
    simp only [List.length_cons, Seg.roundsH, Seg.rounds, h0]
    refine Seg.mv_bind_congr _ (Seg.mv_bind_congr _ (Seg.mv_bind_congr _ ?_))
    refine Seg.mv_bind_same (same_roundsH _ _ _ _ _ _ _) (roundsH_eq d bits tail ts _ _ _ fun j hj => ?_) rfl
    have := h (j + 1) (by simp; omega)
    simp only [Seg.rounds, Seg.val_bind, Seg.ret, List.take_succ_cons, List.getElem_cons_succ] at this
    simpa [List.append_assoc] using this

/-- **An honest round's tail reads only the challenges before it.** -/
theorem plain_prefix (g : List EF → EF) : ∀ {n : ℕ} (bound : List EF) (xs ys : Vec n EF) (k : Fin n),
    (∀ i : Fin n, i.val < k.val → xs i = ys i) → Batch.plain g bound xs k = Batch.plain g bound ys k
  | 0, _, _, _, k, _ => k.elim0
  | n + 1, bound, xs, ys, k, h => by
    revert h
    refine Fin.cases (fun _ => rfl) (fun k h => ?_) k
    simp only [Batch.plain, Fin.cons_succ]
    rw [h 0 (by simp)]
    exact plain_prefix g _ _ _ k fun i hi => h i.succ (by simpa using hi)

theorem product_take (m : ℕ) (rel : Relation) (T : List EF) (xs : List EF) {n j : ℕ} (hj : j < n) :
    Batch.product m rel T (fun i : Fin n => (xs.take j).getD i.val 0) ⟨j, hj⟩ =
      Batch.product m rel T (fun i : Fin n => xs.getD i.val 0) ⟨j, hj⟩ :=
  plain_prefix _ _ _ _ _ fun i hi => by simp [List.getD_eq_getElem?_getD, hi]

theorem rounds_val_length (d bits : ℕ) : ∀ (ts : List (List EF)) (target : EF) (R : List Half),
    ((Seg.rounds d bits ts target).val R).length = ts.length
  | [], _, _ => rfl
  | _ :: ts, _, _ => by
    simp only [Seg.rounds, Seg.val_bind, Seg.ret, List.length_cons, rounds_val_length d bits ts]

/-- The honest tail of round `xs.length` of a masked batch on the product sumcheck of `rel` and
`T`, its multiplier `eps` and its masks `r`. -/
def openingTail {n : ℕ} (m : ℕ) (rel : Relation) (T : List EF) (eps : EF)
    (r : Batch.Coins n (zkWhirEll - 1) EF) (xs : List EF) : List EF :=
  if h : xs.length < n then List.ofFn fun k => eps * Batch.product m rel T (fun i => xs.getD i.val 0)
    ⟨xs.length, h⟩ k + 2 ^ (n - 1 - xs.length) * r.1 ⟨xs.length, h⟩ k else []

/-- A masked batch of the opening on the honest product sumcheck (`Opening.honest`). -/
def Seg.openingH {n : ℕ} (bits : ℕ) (target : EF) (m : ℕ) (rel : Relation) (T : List EF)
    (r : Batch.Coins n (zkWhirEll - 1) EF) : Seg (EF × List EF) :=
  (sendEFs 1 [Batch.total r]).bind fun _ => ef.bind fun eps =>
    (roundsH (zkWhirEll - 1) bits (openingTail m rel T eps r) n [] (eps * target + Batch.total r)).bind
      fun xs => ret (eps, xs)

theorem sendEFs_pat (n : ℕ) (xs : List EF) : (Seg.sendEFs n xs).pat = (Seg.sendEFs n []).pat := rfl

theorem same_rounds_ofFn {n : ℕ} (d bits : ℕ) (f : Fin n → List EF) (target : EF) :
    Same (Seg.rounds d bits (List.ofFn f) target) (Seg.rounds d bits (List.replicate n []) 0) :=
  same_rounds _ _ _ _ _ _ (by simp)

theorem roundsH_pat (d bits : ℕ) (tail : List EF → List EF) (k : ℕ) (xs : List EF) (target : EF) :
    (Seg.roundsH d bits tail k xs target).pat = (Seg.rounds d bits (List.replicate k []) 0).pat := by
  have := (same_roundsH d bits tail (List.replicate k []) xs target 0).1
  rwa [List.length_replicate] at this

theorem full_roundsH (d bits : ℕ) (tail : List EF → List EF) : ∀ (k : ℕ) (xs : List EF) (target : EF),
    Full (Seg.roundsH d bits tail k xs target)
  | 0, _, _ => full_ret _
  | k + 1, xs, target => (full_sendEFs _ _).bind' (fun _ => rfl) fun _ =>
      (full_grind _).bind' (fun _ => rfl) fun _ =>
      full_ef.bind' (fun _ => by simp only [Seg.bind, roundsH_pat, Seg.ret]) fun _ =>
        (full_roundsH d bits tail k _ _).bind' (fun _ => rfl) fun _ => full_ret _

theorem full_openingH {n : ℕ} (bits : ℕ) (target : EF) (m : ℕ) (rel : Relation) (T : List EF)
    (r : Batch.Coins n (zkWhirEll - 1) EF) : Full (Seg.openingH bits target m rel T r) :=
  (full_sendEFs _ _).bind' (fun _ => rfl) fun _ =>
    full_ef.bind' (fun _ => by simp only [Seg.bind, roundsH_pat, Seg.ret]) fun _ =>
      (full_roundsH _ _ _ _ _ _).bind' (fun _ => rfl) fun _ => full_ret _

theorem openingH_eq {n : ℕ} (bits : ℕ) (target : EF) (m : ℕ) (rel : Relation) (T : List EF)
    (r : Batch.Coins n (zkWhirEll - 1) EF) (m₀ : Batch.View n (zkWhirEll - 1)) {R : List Half}
    {E : EF} {P : Batch.Tails n (zkWhirEll - 1) EF} (hE : E = ((Seg.opening bits target m₀).val R).1)
    (hP : ∀ j k, P j k = Batch.product m rel T
      (fun i => ((Seg.opening bits target m₀).val R).2.getD i.val 0) j k) :
    (Seg.openingH bits target m rel T r).mv R =
      (Seg.opening bits target (Batch.sent ⟨0, E, P⟩ r)).mv R := by
  have hm : (Batch.sent ⟨0, E, P⟩ r).2 = Batch.total r := by
    simp only [Batch.sent, mul_zero, zero_add]
  unfold Seg.openingH Seg.opening
  simp only [hm]
  have hs := fun x target' => same_roundsH (zkWhirEll - 1) bits (openingTail m rel T x r)
    (List.ofFn fun j => List.ofFn ((Batch.sent ⟨0, E, P⟩ r).1 j)) [] (x * target + Batch.total r) target'
  simp only [List.length_ofFn] at hs
  refine Seg.mv_bind_congr _ (Seg.mv_bind_congr _ (Seg.mv_bind_same (hs _ _) ?_ rfl))
  have := fun x => roundsH_eq (zkWhirEll - 1) bits (openingTail m rel T x r)
    (List.ofFn fun j => List.ofFn ((Batch.sent ⟨0, E, P⟩ r).1 j)) []
  simp only [List.length_ofFn] at this
  refine this _ _ _ fun j hj => ?_
  simp only [Seg.opening, Seg.val_bind, Seg.ret, (same_rounds_ofFn _ _ _ _).1, (same_rounds_ofFn _ _ _ _).2,
    sendEFs_pat] at hE hP ⊢
  generalize hx : ((Seg.rounds (zkWhirEll - 1) bits (List.replicate n []) 0).val _) = xs at hE hP ⊢
  have hlen : xs.length = n := by rw [← hx, rounds_val_length, List.length_replicate]
  subst hE
  have hj' : (List.take j xs).length = j := by simp; omega
  simp only [List.nil_append, openingTail, hj', hj, dite_true, List.getElem_ofFn, Batch.sent, hP,
    product_take]
  rfl

/-! ## Rows put in as the trees are committed -/

theorem withRows_append (A : ℕ → ℕ → List F) : ∀ (k : ℕ) (ms ms' : List Move),
    withRows A k (ms ++ ms') = withRows A k ms ++ withRows A (k + (trees ms).length) ms'
  | _, [], _ => rfl
  | k, .commit .. :: ms, ms' => by
    simp only [List.cons_append, withRows, trees, List.length_cons, withRows_append A (k + 1) ms ms']
    rw [Nat.add_assoc, Nat.add_comm 1]
  | k, .send _ :: ms, ms' => by simp only [List.cons_append, withRows, trees, withRows_append A k ms ms']
  | k, .dup :: ms, ms' => by simp only [List.cons_append, withRows, trees, withRows_append A k ms ms']
  | k, .grind _ :: ms, ms' => by simp only [List.cons_append, withRows, trees, withRows_append A k ms ms']
  | k, .reveal .. :: ms, ms' => by simp only [List.cons_append, withRows, trees, withRows_append A k ms ms']

theorem withRows_of_trees (A : ℕ → ℕ → List F) : ∀ (k : ℕ) (ms : List Move), trees ms = [] →
    withRows A k ms = ms
  | _, [], _ => rfl
  | _, .commit .. :: _, h => by simp [trees] at h
  | k, .send _ :: ms, h => by simp only [withRows, withRows_of_trees A k ms h]
  | k, .dup :: ms, h => by simp only [withRows, withRows_of_trees A k ms h]
  | k, .grind _ :: ms, h => by simp only [withRows, withRows_of_trees A k ms h]
  | k, .reveal .. :: ms, h => by simp only [withRows, withRows_of_trees A k ms h]

/-- `Seg.mv_bind_same` with the rows of the second's trees put in, from tree `k` on. -/
theorem Seg.mv_bind_rows {s t : Seg α} {f g : α → Seg β} {ts : List Shape} (hst : Same s t)
    (ht : HasTrees t ts) {A : ℕ → ℕ → List F} {k : ℕ} {R : List Half}
    (h1 : s.mv (R.take (draws t.pat)) = withRows A k (t.mv (R.take (draws t.pat))))
    (h2 : (f (t.val (R.take (draws t.pat)))).mv (R.drop (draws t.pat)) =
      withRows A (k + ts.length) ((g (t.val (R.take (draws t.pat)))).mv (R.drop (draws t.pat)))) :
    (s.bind f).mv R = withRows A k ((t.bind g).mv R) := by
  obtain ⟨hp, hv⟩ := hst
  rw [Seg.mv_bind, Seg.mv_bind, hp, hv, h1, h2, withRows_append, ht]

/-- `Seg.mv_bind_rows` after a segment with no trees that moves alike. -/
theorem Seg.mv_bind_rows_skip {s t : Seg α} {f g : α → Seg β} (hst : Same s t) (ht : HasTrees t [])
    {A : ℕ → ℕ → List F} {k : ℕ} {R : List Half}
    (h1 : s.mv (R.take (draws t.pat)) = t.mv (R.take (draws t.pat)))
    (h2 : (f (t.val (R.take (draws t.pat)))).mv (R.drop (draws t.pat)) =
      withRows A k ((g (t.val (R.take (draws t.pat)))).mv (R.drop (draws t.pat)))) :
    (s.bind f).mv R = withRows A k ((t.bind g).mv R) :=
  Seg.mv_bind_rows hst ht (by rw [h1, withRows_of_trees _ _ _ (ht _)]) (by simpa using h2)

/-! ## Segments in turn, each on what those before it read -/

/-- Segments in turn, the one at `i` chosen by what those before it read. -/
def Seg.seqH {ι : Type} (f : List α → ι → Seg α) : List ι → List α → Seg (List α)
  | [], _ => ret []
  | i :: is, acc => (f acc i).bind fun a => (seqH f is (acc ++ [a])).bind fun as => ret (a :: as)

theorem same_seqH {ι : Type} {f : List α → ι → Seg α} {g : ι → Seg α} (hf : ∀ acc i, Same (f acc i) (g i)) :
    ∀ (is : List ι) (acc : List α), Same (Seg.seqH f is acc) (Seg.seq (is.map g))
  | [], _ => Same.refl _
  | _ :: is, _ => (hf _ _).bind fun _ => (same_seqH hf is _).bind fun _ => Same.refl _

/-- `Seg.mv_bind_rows` before a value only. -/
theorem Seg.mv_bind_rows_ret {γ δ : Type} {s t : Seg α} {f : α → γ} {g : α → δ} (hst : Same s t)
    {A : ℕ → ℕ → List F} {k : ℕ} {R : List Half}
    (h1 : s.mv (R.take (draws t.pat)) = withRows A k (t.mv (R.take (draws t.pat)))) :
    (s.bind fun a => ret (f a)).mv R = withRows A k ((t.bind fun a => ret (g a)).mv R) := by
  obtain ⟨hp, -⟩ := hst
  rw [Seg.mv_bind, Seg.mv_bind, hp, h1]
  simp only [Seg.ret, List.append_nil]

theorem seq_val_cons (t : Seg α) (ts : List (Seg α)) (R : List Half) :
    (Seg.seq (t :: ts)).val R =
      t.val (R.take (draws t.pat)) :: (Seg.seq ts).val ((R.drop (draws t.pat)).take (draws (Seg.seq ts).pat)) := rfl

/-- **Segments in turn, each on what those before it read, move as the segments on what the
whole read**, with the rows of their trees put in: each of `m` trees, from tree `k₀` on. -/
theorem seqH_eq {ι : Type} {f : List α → ι → Seg α} {g : ι → Seg α} (hf : ∀ acc i, Same (f acc i) (g i))
    {A : ℕ → ℕ → List F} {k₀ m : ℕ} (d₀ : α) (P : List α → ι → α → Prop)
    (ht : ∀ i, ∃ ts, HasTrees (g i) ts ∧ ts.length = m)
    (h : ∀ acc i R, P acc i ((g i).val R) → (f acc i).mv R = withRows A (k₀ + m * acc.length) ((g i).mv R)) :
    ∀ (is : List ι) (acc : List α) (R : List Half),
      (∀ k (hk : k < is.length), P (acc ++ ((Seg.seq (is.map g)).val R).take k) is[k]
        (((Seg.seq (is.map g)).val R).getD k d₀)) →
      (Seg.seqH f is acc).mv R = withRows A (k₀ + m * acc.length) ((Seg.seq (is.map g)).mv R)
  | [], _, _, _ => rfl
  | i :: is, acc, R, hP => by
    obtain ⟨ts, hts, hlen⟩ := ht i
    have h0 := hP 0 (by simp)
    simp only [List.map_cons, seq_val_cons, List.take_zero, List.append_nil, List.getD_cons_zero] at h0
    refine Seg.mv_bind_rows (hf acc i) hts (h _ _ _ h0) ?_
    refine Seg.mv_bind_rows_ret (same_seqH hf is _) ?_
    rw [hlen, show k₀ + m * acc.length + m = k₀ + m * (acc ++ [(g i).val (R.take (draws (g i).pat))]).length by
      simp [Nat.mul_add, Nat.add_assoc]]
    refine seqH_eq hf d₀ P ht h is _ _ fun k hk => ?_
    have := hP (k + 1) (by simp; omega)
    simp only [List.map_cons, seq_val_cons, List.take_succ_cons, List.getElem_cons_succ,
      List.getD_cons_succ] at this
    simpa [List.append_assoc] using this

end LeanVM.Hiding
