module

public import LeanVM.Hiding.StepTrees
public import LeanVM.Hiding.Stages

@[expose] public section

/-!
# The honest prover, written as it runs

The algebraic model's view is a function of all the challenges. The honest prover computes each
message from the challenges read before it, so its moves are on the schedule by construction. The
argument's inputs are the prover's on the challenges read so far (`inputOf`); the opening's are
the honest opening's, which reads only the challenges before each value (`Upto`). Its moves are
then the view's on the challenges the proof reads.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs LeanVM.ZeroKnowledge

variable {α β : Type}

/-- Two continuations that make the same moves on what the first segment read. -/
theorem Seg.mv_bind_congr (s : Seg α) {f g : α → Seg β} {R : List Half}
    (h : (f (s.val (R.take (draws s.pat)))).mv (R.drop (draws s.pat)) =
      (g (s.val (R.take (draws s.pat)))).mv (R.drop (draws s.pat))) :
    (s.bind f).mv R = (s.bind g).mv R := by
  rw [Seg.mv_bind, Seg.mv_bind, h]

/-- Segments in turn whose first parts draw alike and move alike on the challenges given. -/
theorem Seg.mv_bind_same {s t : Seg α} {f g : α → Seg β} (hst : Same s t) {R : List Half}
    (h1 : s.mv (R.take (draws t.pat)) = t.mv (R.take (draws t.pat)))
    (h2 : (f (t.val (R.take (draws t.pat)))).mv (R.drop (draws t.pat)) =
      (g (t.val (R.take (draws t.pat)))).mv (R.drop (draws t.pat))) :
    (s.bind f).mv R = (t.bind g).mv R := by
  obtain ⟨hp, hv⟩ := hst
  rw [Seg.mv_bind, Seg.mv_bind, hp, hv, h1, h2]

/-! ## Sumcheck rounds, each on the challenges read before it -/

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

theorem rounds_val_length (d bits : ℕ) : ∀ (ts : List (List EF)) (target : EF) (R : List Half),
    ((Seg.rounds d bits ts target).val R).length = ts.length
  | [], _, _ => rfl
  | _ :: ts, _, _ => by
    simp only [Seg.rounds, Seg.val_bind, Seg.ret, List.length_cons, rounds_val_length d bits ts]

theorem same_rounds_ofFn {n : ℕ} (d bits : ℕ) (f : Fin n → List EF) (target : EF) :
    Same (Seg.rounds d bits (List.ofFn f) target) (Seg.rounds d bits (List.replicate n []) 0) :=
  same_rounds _ _ _ _ _ _ (by simp)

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

/-! ## The argument's parts, each input on the challenges read before it -/

namespace Seg

/-- A line on its inputs and pads (`Line.sent`), the point computed once the challenge is read. -/
def lineH {n d : ℕ} (v : Line.Input n d) (r : Line.Coins n d EF) : Seg EF :=
  (sendEFs d (List.ofFn (v.coeffs r.1 + r.2))).bind fun _ => ef.bind fun t =>
    (sendEFs n (List.ofFn fun i => v.values i + t * r.1 i)).bind fun _ => ret t

/-- The masked tail (`Batch.sent`) of round `xs.length` of a sumcheck whose input `v` reads the
challenges `h`, then the rounds' `xs`, on the multiplier `eps` and the masks `r`. -/
def batchTail {n d : ℕ} (v : List EF → Batch.Input n d) (h : List EF) (eps : EF)
    (r : Batch.Coins n d EF) (xs : List EF) : List EF :=
  if hx : xs.length < n then List.ofFn fun k => eps * (v (h ++ xs)).plain ⟨xs.length, hx⟩ k +
    2 ^ (n - 1 - xs.length) * r.1 ⟨xs.length, hx⟩ k else []

/-- A masked sumcheck (`Batch.sent`) whose input `v` reads the challenges `h` read before it, then
its multiplier, then its rounds' challenges. -/
def batchH {n d : ℕ} (v : List EF → Batch.Input n d) (h : List EF) (r : Batch.Coins n d EF) :
    Seg (EF × List EF) :=
  (act .dup).bind fun _ => ef.bind fun eps =>
    let target := eps * (v (h ++ [eps])).claim + Batch.total r
    (sendEFs 1 [target]).bind fun _ =>
      (roundsH d 0 (batchTail v (h ++ [eps]) eps r) n [] target).bind fun xs => ret (eps, xs)

/-- A GKR layer whose inputs `v` read the challenges `h` read before it, then its own. -/
def layerH {n : ℕ} (v : List EF → Batch.Input n 3 × Line.Input 4 2) (h : List EF)
    (r : Batch.Coins n 3 EF × Line.Coins 4 2 EF) : Seg LayerDraws :=
  (act .dup).bind fun _ => ef.bind fun alpha =>
    (batchH (fun h => (v h).1) (h ++ [alpha]) r.1).bind fun ep =>
    (lineH (v (h ++ [alpha, ep.1] ++ ep.2)).2 r.2).bind fun t => ef.bind fun beta =>
      ret (alpha, ep.1, ep.2, t, beta)

end Seg

/-- The input a sumcheck sends on the challenges `h` read before it, its multiplier `eps` and its
rounds' challenges `xs`: each round's tail is `v`'s on the challenges read before that round. -/
def batchOn {n d : ℕ} (v : List EF → Batch.Input n d) (h : List EF) (eps : EF) (xs : List EF) :
    Batch.Input n d :=
  { v (h ++ [eps]) with plain := fun j => (v (h ++ [eps] ++ xs.take j)).plain j }

/-- The inputs a GKR layer sends on the challenges `h` read before it and its own `l`. -/
def layerOn {n : ℕ} (v : List EF → Batch.Input n 3 × Line.Input 4 2) (h : List EF) (l : Seg.LayerDraws) :
    Batch.Input n 3 × Line.Input 4 2 :=
  (batchOn (fun h => (v h).1) (h ++ [l.1]) l.2.1 l.2.2.1, (v (h ++ [l.1, l.2.1] ++ l.2.2.1)).2)

/-- What a GKR layer reads, in order. -/
def layerReads (l : Seg.LayerDraws) : List EF := [l.1, l.2.1] ++ l.2.2.1 ++ [l.2.2.2.1, l.2.2.2.2]

theorem sendEFs_pat (n : ℕ) (xs : List EF) : (Seg.sendEFs n xs).pat = (Seg.sendEFs n []).pat := rfl

/-- `same_send` stated on sends of extension elements, so that what follows splits the rates by them. -/
theorem same_sendEFs (n : ℕ) (xs ys : List EF) : Same (Seg.sendEFs n xs) (Seg.sendEFs n ys) :=
  same_send _ _ _

/-! What a wire segment reads and when, written on one choice of its messages. -/

theorem line_pat {n d : ℕ} (m : Line.Coins n d EF) : (Seg.line m).pat = (Seg.line (n := n) (d := d) 0).pat :=
  (same_line _ _).1
theorem line_val {n d : ℕ} (m : Line.Coins n d EF) : (Seg.line m).val = (Seg.line (n := n) (d := d) 0).val :=
  (same_line _ _).2
theorem batch_pat {n d : ℕ} (m : Batch.View n d) : (Seg.batch m).pat = (Seg.batch (n := n) (d := d) 0).pat :=
  (same_batch _ _).1
theorem batch_val {n d : ℕ} (m : Batch.View n d) : (Seg.batch m).val = (Seg.batch (n := n) (d := d) 0).val :=
  (same_batch _ _).2
theorem layer_val {n : ℕ} (m : Batch.View n 3 × Line.Coins 4 2 EF) :
    (Seg.layer m).val = (Seg.layer (n := n) 0).val := (same_layer _ _).2

/-- `s` makes moves fixed by the challenges before them, on the schedule and reads of `t`. -/
def FullLike {α : Type} (s t : Seg α) : Prop := Full s ∧ Same s t

theorem FullLike.bind {α β : Type} {s t : Seg α} {f g : α → Seg β} (hs : FullLike s t)
    (hf : ∀ a, FullLike (f a) (g a))
    (hg : ∀ a, (g a).pat = (g (t.val (List.replicate (draws t.pat) default))).pat) :
    FullLike (s.bind f) (t.bind g) := by
  obtain ⟨hfs, hp, hv⟩ := hs
  refine ⟨hfs.bind' (fun a => ?_) fun a => (hf a).1, Same.bind (s := s) ⟨hp, hv⟩ fun a => (hf a).2⟩
  rw [(hf a).2.1, hg a, hp, hv, ← (hf _).2.1]

theorem causal_bind_like {α β : Type} {s t : Seg α} {f g : α → Seg β} (hs : FullLike s t)
    (hf : ∀ a, Causal (f a).pat (f a).mv ∧ Same (f a) (g a))
    (hg : ∀ a, (g a).pat = (g (t.val (List.replicate (draws t.pat) default))).pat) :
    Causal (s.bind f).pat (s.bind f).mv ∧ Same (s.bind f) (t.bind g) := by
  obtain ⟨hfs, hp, hv⟩ := hs
  refine ⟨causal_bind hfs (fun a => ?_) fun a => (hf a).1, Same.bind (s := s) ⟨hp, hv⟩ fun a => (hf a).2⟩
  rw [(hf a).2.1, hg a, hp, hv, ← (hf _).2.1]

theorem fullLike_refl {α : Type} {s : Seg α} (hs : Full s) : FullLike s s := ⟨hs, Same.refl _⟩

theorem fullLike_ret {α : Type} (a : α) : FullLike (Seg.ret a) (Seg.ret a) := fullLike_refl (full_ret _)

theorem fullLike_lineH {n d : ℕ} (v : Line.Input n d) (r : Line.Coins n d EF) (m : Line.Coins n d EF) :
    FullLike (Seg.lineH v r) (Seg.line m) :=
  FullLike.bind ⟨full_sendEFs _ _, same_send _ _ _⟩ (fun _ => FullLike.bind (fullLike_refl full_ef)
    (fun _ => FullLike.bind ⟨full_sendEFs _ _, same_send _ _ _⟩ (fun _ => fullLike_ret _) fun _ => rfl)
    fun _ => rfl) fun _ => rfl

theorem fullLike_batchH {n d : ℕ} (v : List EF → Batch.Input n d) (h : List EF) (r : Batch.Coins n d EF)
    (m : Batch.View n d) : FullLike (Seg.batchH v h r) (Seg.batch m) := by
  have hs := fun eps target => same_roundsH d 0 (Seg.batchTail v (h ++ [eps]) eps r)
    (List.ofFn fun j => List.ofFn (m.1 j)) [] target m.2
  simp only [List.length_ofFn] at hs
  exact FullLike.bind (fullLike_refl (full_act _)) (fun _ => FullLike.bind (fullLike_refl full_ef)
    (fun _ => FullLike.bind ⟨full_sendEFs _ _, same_send _ _ _⟩ (fun _ => FullLike.bind
      ⟨full_roundsH _ _ _ _ _ _, hs _ _⟩ (fun _ => fullLike_ret _) fun _ => rfl) fun _ => rfl)
    fun _ => rfl) fun _ => rfl

theorem fullLike_layerH {n : ℕ} (v : List EF → Batch.Input n 3 × Line.Input 4 2) (h : List EF)
    (r : Batch.Coins n 3 EF × Line.Coins 4 2 EF) (m : Batch.View n 3 × Line.Coins 4 2 EF) :
    FullLike (Seg.layerH v h r) (Seg.layer m) :=
  FullLike.bind (fullLike_refl (full_act _)) (fun _ => FullLike.bind (fullLike_refl full_ef)
    (fun _ => FullLike.bind (fullLike_batchH _ _ _ _) (fun _ => FullLike.bind (fullLike_lineH _ _ _)
      (fun _ => FullLike.bind (fullLike_refl full_ef) (fun _ => fullLike_ret _) fun _ => rfl)
      fun _ => rfl) fun _ => rfl) fun _ => rfl) fun _ => rfl

theorem lineH_eq {n d : ℕ} (v : Line.Input n d) (r : Line.Coins n d EF) (m₀ : Line.Coins n d EF)
    {R : List Half} {t : EF} (ht : t = (Seg.line m₀).val R) :
    (Seg.lineH v r).mv R = (Seg.line (Line.sent v t r)).mv R := by
  subst ht
  simp only [Seg.lineH, Seg.line, Seg.bind, Seg.ret, Line.sent]
  rfl

/-- **Masked rounds whose tails read the challenges before them move as the rounds on the sent
tails**, when each tail `B` sends is `v`'s on the challenges read before its round. -/
theorem roundsH_batchTail {n d : ℕ} (bits : ℕ) (v : List EF → Batch.Input n d) (h : List EF) (eps : EF)
    (r : Batch.Coins n d EF) (B : Batch.Input n d) (target : EF) (R : List Half)
    (hB : ∀ j, B.plain j = (v (h ++ ((Seg.rounds d bits (List.replicate n []) 0).val R).take j)).plain j) :
    (Seg.roundsH d bits (Seg.batchTail v h eps r) n [] target).mv R =
      (Seg.rounds d bits (List.ofFn fun j => List.ofFn ((Batch.sent { B with eps } r).1 j)) target).mv R := by
  have := roundsH_eq d bits (Seg.batchTail v h eps r)
    (List.ofFn fun j => List.ofFn ((Batch.sent { B with eps } r).1 j)) [] target R
  simp only [List.length_ofFn] at this
  refine this fun j hj => ?_
  have hlen : ((Seg.rounds d bits (List.replicate n []) 0).val R).length = n := by
    rw [rounds_val_length, List.length_replicate]
  rw [(same_rounds_ofFn _ _ _ _).2]
  generalize (Seg.rounds d bits (List.replicate n []) 0).val R = ys at hlen hB ⊢
  have hj' : (List.take j ys).length = j := by simp; omega
  simp only [List.nil_append, Seg.batchTail, hj', hj, dite_true, List.getElem_ofFn, Batch.sent, hB]

theorem batchH_eq {n d : ℕ} (v : List EF → Batch.Input n d) (h : List EF) (r : Batch.Coins n d EF)
    (m₀ : Batch.View n d) {R : List Half} {e : EF} {xs : List EF} (he : e = ((Seg.batch m₀).val R).1)
    (hx : xs = ((Seg.batch m₀).val R).2) :
    (Seg.batchH v h r).mv R = (Seg.batch (Batch.sent { batchOn v h e xs with eps := e } r)).mv R := by
  simp only [Seg.batch, Seg.val_bind, Seg.ret, (same_rounds_ofFn _ _ _ _).1, (same_rounds_ofFn _ _ _ _).2,
    sendEFs_pat] at he hx
  unfold Seg.batchH Seg.batch
  refine Seg.mv_bind_congr _ (Seg.mv_bind_congr _ ?_)
  generalize Seg.ef.val _ = E at he hx ⊢
  subst he
  have hs := same_roundsH d 0 (Seg.batchTail v (h ++ [e]) e r)
    (List.ofFn fun j => List.ofFn ((Batch.sent { batchOn v h e xs with eps := e } r).1 j)) []
    (Batch.sent { batchOn v h e xs with eps := e } r).2 (Batch.sent { batchOn v h e xs with eps := e } r).2
  simp only [List.length_ofFn] at hs
  refine Seg.mv_bind_same (same_sendEFs _ _ _) rfl
    (Seg.mv_bind_same hs (roundsH_batchTail _ _ _ _ _ _ _ _ fun j => ?_) rfl)
  simp only [(same_rounds_ofFn _ _ _ _).1, sendEFs_pat]
  rw [← hx]
  rfl

theorem layerH_eq {n : ℕ} (v : List EF → Batch.Input n 3 × Line.Input 4 2) (h : List EF)
    (r : Batch.Coins n 3 EF × Line.Coins 4 2 EF) (m₀ : Batch.View n 3 × Line.Coins 4 2 EF)
    {R : List Half} {l : Seg.LayerDraws} {t : EF} (hl : l = (Seg.layer m₀).val R) (ht : t = l.2.2.2.1) :
    (Seg.layerH v h r).mv R = (Seg.layer (Batch.sent { (layerOn v h l).1 with eps := l.2.1 } r.1,
      Line.sent (layerOn v h l).2 t r.2)).mv R := by
  subst ht
  rw [layer_val] at hl
  unfold Seg.layer at hl
  simp only [Seg.val_bind, Seg.ret, batch_pat, batch_val, line_pat, line_val] at hl
  unfold Seg.layerH Seg.layer
  refine Seg.mv_bind_congr _ (Seg.mv_bind_congr _ ?_)
  generalize Seg.ef.val _ = alpha at hl ⊢
  generalize List.drop _ (List.drop _ R) = R at hl ⊢
  subst hl
  refine Seg.mv_bind_same (fullLike_batchH _ _ _ _).2 (batchH_eq _ _ _ 0 ?_ ?_) ?_
  · simp only [batch_pat]
  · simp only [batch_pat]
  simp only [batch_pat, batch_val]
  refine Seg.mv_bind_same (fullLike_lineH _ _ _).2 (lineH_eq _ _ 0 ?_) rfl
  simp only [line_pat]

/-! ## Segments in turn, each on what those before it read -/

/-- Segments in turn, the one at `i` chosen by what those before it read. -/
def Seg.seqH {ι : Type} (f : List α → ι → Seg α) : List ι → List α → Seg (List α)
  | [], _ => ret []
  | i :: is, acc => (f acc i).bind fun a => (seqH f is (acc ++ [a])).bind fun as => ret (a :: as)

theorem same_seqH {ι : Type} {f : List α → ι → Seg α} {g : ι → Seg α} (hf : ∀ acc i, Same (f acc i) (g i)) :
    ∀ (is : List ι) (acc : List α), Same (Seg.seqH f is acc) (Seg.seq (is.map g))
  | [], _ => Same.refl _
  | _ :: is, _ => (hf _ _).bind fun _ => (same_seqH hf is _).bind fun _ => Same.refl _

theorem full_seqH {ι : Type} {f : List α → ι → Seg α} {g : ι → Seg α} (hs : ∀ acc i, Same (f acc i) (g i))
    (hf : ∀ acc i, Full (f acc i)) : ∀ (is : List ι) (acc : List α), Full (Seg.seqH f is acc)
  | [], _ => full_ret _
  | i :: is, acc => (hf acc i).bind' (fun a => by
        simp only [Seg.bind, Seg.ret, (same_seqH hs is (acc ++ [a])).1, (same_seqH hs is (acc ++ [_])).1])
      fun a => (full_seqH hs hf is _).bind' (fun _ => rfl) fun _ => full_ret _

theorem fullLike_seqH {ι : Type} {f : List α → ι → Seg α} {g : ι → Seg α} (hs : ∀ acc i, Same (f acc i) (g i))
    (hf : ∀ acc i, Full (f acc i)) (is : List ι) (acc : List α) :
    FullLike (Seg.seqH f is acc) (Seg.seq (is.map g)) :=
  ⟨full_seqH hs hf is acc, same_seqH hs is acc⟩

theorem seq_val_cons (t : Seg α) (ts : List (Seg α)) (R : List Half) :
    (Seg.seq (t :: ts)).val R =
      t.val (R.take (draws t.pat)) :: (Seg.seq ts).val ((R.drop (draws t.pat)).take (draws (Seg.seq ts).pat)) := rfl

/-- **Segments in turn, each on what those before it read, move as the segments on what the
whole read**, when each moves as its segment wherever it reads what the whole read there. -/
theorem seqH_mv_eq {ι : Type} {f : List α → ι → Seg α} {g : ι → Seg α} (hf : ∀ acc i, Same (f acc i) (g i))
    (d₀ : α) (P : List α → ι → α → Prop) (h : ∀ acc i R, P acc i ((g i).val R) → (f acc i).mv R = (g i).mv R) :
    ∀ (is : List ι) (acc : List α) (R : List Half),
      (∀ k (hk : k < is.length), P (acc ++ ((Seg.seq (is.map g)).val R).take k) is[k]
        (((Seg.seq (is.map g)).val R).getD k d₀)) →
      (Seg.seqH f is acc).mv R = (Seg.seq (is.map g)).mv R
  | [], _, _, _ => rfl
  | i :: is, acc, R, hP => by
    have h0 := hP 0 (by simp)
    simp only [List.map_cons, seq_val_cons, List.take_zero, List.append_nil, List.getD_cons_zero] at h0
    refine Seg.mv_bind_same (hf acc i) (h _ _ _ h0) (Seg.mv_bind_same (same_seqH hf is _) ?_ rfl)
    refine seqH_mv_eq hf d₀ P h is _ _ fun k hk => ?_
    have := hP (k + 1) (by simp; omega)
    simp only [List.map_cons, seq_val_cons, List.take_succ_cons, List.getElem_cons_succ,
      List.getD_cons_succ] at this
    simpa [List.append_assoc] using this

variable {s : Piop.Shape} {c : WhirConfig}

/-! ## The argument -/

/-- **The inputs the prover `w` sends** on the challenges `sd`: each is `w`'s on the challenges read
before it is sent. -/
def inputOf (w : List EF → Piop.Input s) (sd : StepDraws) : Piop.Input s :=
  let h := sd.zeta ++ [sd.gamma] ++ sd.beta
  let h₁ := h ++ sd.arg.top :: sd.arg.topPoint
  let h₂ := h₁ ++ sd.arg.layers.flatMap layerReads
  { top := (w h).top
    layer := fun i => layerOn (fun h => (w h).layer i) (h₁ ++ (sd.arg.layers.take i).flatMap layerReads)
      (sd.arg.layers.getD i (0, 0, [], 0, 0))
    values := (w h₂).values
    air := batchOn (fun h => (w h).air) (h₂ ++ [sd.arg.alpha]) sd.arg.eps sd.arg.point
    columns := (w (h₂ ++ [sd.arg.alpha, sd.arg.eps] ++ sd.arg.point)).columns }

/-- The argument on the pads `pd` (`Piop.messages`), each input `w`'s on the challenges read so far:
`h` before the argument, then its own. -/
def Seg.argumentH (w : List EF → Piop.Input s) (h : List EF) (pd : Piop.Coins s EF) : Seg ArgDraws :=
  (lineH (w h).top pd.1).bind fun top => (efs 5).bind fun topPoint =>
  let h₁ := h ++ top :: topPoint
  (seqH (fun acc i => layerH (fun h => (w h).layer i) (h₁ ++ acc.flatMap layerReads) (pd.2.1 i))
    (List.finRange s.layers) []).bind fun ls =>
  let h₂ := h₁ ++ ls.flatMap layerReads
  (seq ((List.ofFn ((w h₂).values + pd.2.2.1)).map fun x => sendEFs 1 [x])).bind fun _ =>
  ef.bind fun alpha => (batchH (fun h => (w h).air) (h₂ ++ [alpha]) pd.2.2.2.1).bind fun ep =>
  (lineH (w (h₂ ++ [alpha, ep.1] ++ ep.2)).columns pd.2.2.2.2).bind fun last =>
  (efs 3).bind fun memory => (act .dup).bind fun _ => ef.bind fun eta =>
  ret ⟨top, topPoint, ls, alpha, ep.1, ep.2, last, memory, eta⟩

theorem fullLike_sealed {n : ℕ} (v v' : Vec n EF) :
    FullLike (Seg.seq ((List.ofFn v).map fun x => Seg.sendEFs 1 [x]))
      (Seg.seq ((List.ofFn v').map fun x => Seg.sendEFs 1 [x])) := by
  refine ⟨full_seq _ ?_, same_seq _ _ ?_⟩
  · simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact full_sendEFs _ _
  · rw [List.forall₂_iff_get]
    exact ⟨by simp, fun i _ _ => by simp only [List.get_eq_getElem, List.getElem_map]; exact same_send _ _ _⟩

theorem fullLike_argumentH (w : List EF → Piop.Input s) (h : List EF) (pd : Piop.Coins s EF)
    (v : Piop.View s) : FullLike (Seg.argumentH w h pd) (Seg.argument v) := by
  unfold Seg.argumentH Seg.argument
  refine (fullLike_lineH _ _ _).bind (fun _ => ?_) fun _ => rfl
  refine (fullLike_refl (full_efs _)).bind (fun _ => ?_) fun _ => rfl
  refine (fullLike_seqH (fun _ i => (fullLike_layerH _ _ _ (v.2.1 i)).2) (fun _ i => (fullLike_layerH _ _ _ 0).1)
    _ _).bind (fun _ => ?_) fun _ => rfl
  refine (fullLike_sealed _ _).bind (fun _ => ?_) fun _ => rfl
  refine (fullLike_refl full_ef).bind (fun _ => ?_) fun _ => rfl
  refine (fullLike_batchH _ _ _ _).bind (fun _ => ?_) fun _ => rfl
  refine (fullLike_lineH _ _ _).bind (fun _ => ?_) fun _ => rfl
  refine (fullLike_refl (full_efs _)).bind (fun _ => ?_) fun _ => rfl
  refine (fullLike_refl (full_act _)).bind (fun _ => ?_) fun _ => rfl
  exact (fullLike_refl full_ef).bind (fun _ => fullLike_ret _) fun _ => rfl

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
theorem argumentH_eq (w : List EF → Piop.Input s) (pd : Piop.Coins s EF) (sd : StepDraws) {R : List Half}
    (hsd : sd.arg = (Seg.argument (s := s) 0).val R) :
    (Seg.argumentH w (sd.zeta ++ [sd.gamma] ++ sd.beta) pd).mv R =
      (Seg.argument (Piop.messages (Piop.withDraws (piopOf sd) (inputOf w sd))
        (lines (tapeOf (c := c) sd)) pd)).mv R := by
  rw [← (same_argument (Piop.messages (Piop.withDraws (piopOf sd) (inputOf w sd))
    (lines (tapeOf (c := c) sd)) pd) 0).2] at hsd
  set M := Piop.messages (Piop.withDraws (piopOf sd) (inputOf w sd)) (lines (tapeOf (c := c) sd)) pd
  unfold Seg.argument at hsd ⊢
  unfold Seg.argumentH
  rw [Seg.val_bind] at hsd
  generalize htop : (Seg.line _).val _ = top at hsd
  refine Seg.mv_bind_same (fullLike_lineH _ _ _).2 (lineH_eq _ _ M.1 ?_) ?_
  · rw [htop, lines_tapeOf_zero, hsd]; rfl
  rw [htop]
  have h1 : sd.arg.top = top := by rw [hsd]; rfl
  subst h1
  rw [Seg.val_bind] at hsd
  generalize htp : (Seg.efs 5).val _ = topPoint at hsd
  refine Seg.mv_bind_same (Same.refl _) rfl ?_
  rw [htp]
  have h2 : sd.arg.topPoint = topPoint := by rw [hsd]; rfl
  subst h2
  rw [Seg.val_bind] at hsd
  generalize hL : (Seg.seq _).val _ = ls at hsd
  have h3 : sd.arg.layers = ls := by rw [hsd]; rfl
  refine Seg.mv_bind_same (same_seqH (fun _ i => (fullLike_layerH _ _ _ (M.2.1 i)).2) _ _)
    (seqH_mv_eq (fun _ i => (fullLike_layerH _ _ _ (M.2.1 i)).2) ((0, 0, [], 0, 0) : Seg.LayerDraws)
      (fun acc i l => acc = sd.arg.layers.take i ∧ l = sd.arg.layers.getD i (0, 0, [], 0, 0)) ?_ _ _ _ ?_) ?_
  · rintro acc i R' ⟨rfl, hl⟩
    exact layerH_eq _ _ _ _ hl.symm (lines_tapeOf_layer sd i)
  · intro k hk
    rw [hL, ← h3]
    simp only [List.length_finRange] at hk
    simp [List.getElem_finRange]
  rw [hL]
  subst h3
  rw [Seg.val_bind] at hsd
  refine Seg.mv_bind_same (fullLike_sealed _ _).2 rfl ?_
  rw [Seg.val_bind] at hsd
  generalize ha : Seg.ef.val _ = alpha at hsd
  refine Seg.mv_bind_same (Same.refl _) rfl ?_
  rw [ha]
  have h4 : sd.arg.alpha = alpha := by rw [hsd]; rfl
  subst h4
  rw [Seg.val_bind] at hsd
  generalize hB : (Seg.batch _).val _ = ep at hsd
  have h5 : ep = (sd.arg.eps, sd.arg.point) := by rw [hsd]; rfl
  subst h5
  refine Seg.mv_bind_same (fullLike_batchH _ _ _ _).2 (batchH_eq _ _ _ _ (by rw [hB]) (by rw [hB])) ?_
  rw [hB]
  rw [Seg.val_bind] at hsd
  generalize hl : (Seg.line _).val _ = last at hsd
  exact Seg.mv_bind_same (fullLike_lineH _ _ _).2
    (lineH_eq _ _ M.2.2.2.2 (by rw [hl, lines_tapeOf_last, hsd]; rfl)) rfl

/-! ## The opening -/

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

/-- The honest tails of a masked batch on the product sumcheck of `rel` and `T`, its multiplier
`eps` and its masks `r`. -/
def openingTail {n : ℕ} (m : ℕ) (rel : Relation) (T : List EF) (eps : EF)
    (r : Batch.Coins n (zkWhirEll - 1) EF) : List EF → List EF :=
  Seg.batchTail (fun xs => ⟨0, 0, Batch.product m rel T fun i => xs.getD i.val 0⟩) [] eps r

/-- A masked batch of the opening on the honest product sumcheck (`Opening.honest`). -/
def Seg.openingH {n : ℕ} (bits : ℕ) (target : EF) (m : ℕ) (rel : Relation) (T : List EF)
    (r : Batch.Coins n (zkWhirEll - 1) EF) : Seg (EF × List EF) :=
  (sendEFs 1 [Batch.total r]).bind fun _ => ef.bind fun eps =>
    (roundsH (zkWhirEll - 1) bits (openingTail m rel T eps r) n [] (eps * target + Batch.total r)).bind
      fun xs => ret (eps, xs)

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
  simp only [Seg.opening, Seg.val_bind, Seg.ret, (same_rounds_ofFn _ _ _ _).1, (same_rounds_ofFn _ _ _ _).2,
    sendEFs_pat] at hE hP
  unfold Seg.openingH Seg.opening
  simp only [hm]
  refine Seg.mv_bind_congr _ (Seg.mv_bind_congr _ ?_)
  simp only [sendEFs_pat] at hE hP ⊢
  generalize Seg.ef.val _ = X at hE hP ⊢
  subst hE
  have hs := same_roundsH (zkWhirEll - 1) bits (openingTail m rel T E r)
    (List.ofFn fun j => List.ofFn ((Batch.sent ⟨0, E, P⟩ r).1 j)) [] (E * target + Batch.total r)
    (E * target + Batch.total r)
  simp only [List.length_ofFn] at hs
  refine Seg.mv_bind_same hs (roundsH_batchTail _ _ _ _ _ ⟨0, E, P⟩ _ _ fun j => funext fun k => ?_) rfl
  simp only [(same_rounds_ofFn _ _ _ _).1, hP, List.nil_append]
  exact congrFun (product_take m rel T _ j.isLt).symm k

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

/-! ## Segments in turn, each on what those before it read, with the rows of their trees -/

/-- `Seg.mv_bind_rows` before a value only. -/
theorem Seg.mv_bind_rows_ret {γ δ : Type} {s t : Seg α} {f : α → γ} {g : α → δ} (hst : Same s t)
    {A : ℕ → ℕ → List F} {k : ℕ} {R : List Half}
    (h1 : s.mv (R.take (draws t.pat)) = withRows A k (t.mv (R.take (draws t.pat)))) :
    (s.bind fun a => ret (f a)).mv R = withRows A k ((t.bind fun a => ret (g a)).mv R) := by
  obtain ⟨hp, -⟩ := hst
  rw [Seg.mv_bind, Seg.mv_bind, hp, h1]
  simp only [Seg.ret, List.append_nil]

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
