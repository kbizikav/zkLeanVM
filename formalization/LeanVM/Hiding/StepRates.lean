module

public import LeanVM.Hiding.StepWire
public import LeanVM.Hiding.Rates

@[expose] public section

/-!
# The proof reads fresh rates

Each challenge of the proof follows a call: a message, a duplex or a tree. Three sizes must be
positive for that: the values sealed (else the argument's multiplier follows its first point), the
AIR's degree above one (else the AIR line's challenge follows the sumcheck's last) and the columns
(else the memory point follows the AIR line's challenge). The actual shape has all three.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs LeanVM.ZeroKnowledge
  LeanVM.ZeroKnowledge.Opening

variable {α β : Type} {s : Piop.Shape} {c : WhirConfig}

/-- From the current rate unread (`b`) or not, a segment reads fresh rates and leaves the last
unread if `o`. -/
def Fr (t : Seg α) (b o : Bool) : Prop := ∃ o', fresh b t.pat = some o' ∧ (o = true → o' = true)

theorem fresh_mono : ∀ (p : List Slot) (x : Bool), fresh false p = some x →
    ∃ y, fresh true p = some y ∧ (x = true → y = true)
  | [], x, h => ⟨true, rfl, fun _ => rfl⟩
  | .draw :: _, _, h => by simp [fresh] at h
  | .act c :: p, x, h => by
    by_cases hc : 0 < c
    · exact ⟨x, by simpa [fresh, hc] using h, id⟩
    · obtain rfl : c = 0 := by omega
      simp only [fresh, Bool.false_or, Bool.true_or, Nat.lt_irrefl, decide_false] at h ⊢
      exact fresh_mono p x h

theorem fresh_le {p : List Slot} {b b' x : Bool} (hb : b = true → b' = true)
    (h : fresh b p = some x) : ∃ y, fresh b' p = some y ∧ (x = true → y = true) := by
  cases b <;> cases b'
  · exact ⟨x, h, id⟩
  · exact fresh_mono p x h
  · simp at hb
  · exact ⟨x, h, id⟩

namespace Fr

theorem bind {t : Seg α} {f : α → Seg β} {b o₁ o : Bool} (ht : Fr t b o₁)
    (hf : Fr (f (t.val (List.replicate (draws t.pat) default))) o₁ o) : Fr (t.bind f) b o := by
  obtain ⟨x, hx, hxo⟩ := ht
  obtain ⟨y, hy, hyo⟩ := hf
  obtain ⟨z, hz, hzy⟩ := fresh_le hxo hy
  exact ⟨z, by show fresh b (t.pat ++ _) = _; rw [fresh_append, hx]; exact hz, fun h => hzy (hyo h)⟩

theorem weaken {t : Seg α} {b o : Bool} (h : Fr t b o) : Fr t b false :=
  let ⟨x, hx, _⟩ := h; ⟨x, hx, by simp⟩

end Fr

theorem fr_ret (a : α) (b : Bool) : Fr (Seg.ret a) b b := ⟨b, rfl, id⟩

theorem fr_act (x : Move) (b : Bool) : Fr (Seg.act x) b (b || decide (0 < x.cost)) :=
  ⟨_, rfl, id⟩

theorem fr_dup (b : Bool) : Fr (Seg.act .dup) b true := ⟨true, by simp [Seg.act, fresh, Move.cost], fun _ => rfl⟩

theorem fr_commit (w h : ℕ) (b : Bool) : Fr (Seg.commit w h) b true :=
  ⟨true, by simp [Seg.commit, Seg.act, fresh, Move.cost], fun _ => rfl⟩

theorem fr_draw : Fr Seg.draw true false := ⟨false, rfl, id⟩

theorem chunks8_ne_nil {xs : List F} (h : xs ≠ []) : chunks8 xs ≠ [] := by
  rw [chunks8]
  split
  · split
    · next he => exact absurd (List.isEmpty_iff.mp he) h
    · simp
  · simp

theorem fr_send (n : ℕ) (m : List F) (b : Bool) : Fr (Seg.send n m) b (b || decide (0 < n)) := by
  refine ⟨b || decide (0 < (chunks8 (List.replicate n 0)).length), rfl, fun h => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h; simp [h]
  · have : 0 < (chunks8 (List.replicate n 0)).length :=
      List.length_pos_iff.mpr (chunks8_ne_nil (by simp; omega))
    simp [this]

theorem fr_sendEFs (n : ℕ) (xs : List EF) (b : Bool) :
    Fr (Seg.sendEFs n xs) b (b || decide (0 < n)) := by
  obtain ⟨x, hx, ho⟩ := fr_send (5 * n) (xs.flatMap EF.toList) b
  exact ⟨x, hx, fun h => ho (by simp at h ⊢; omega)⟩

theorem fr_sendEFs' {n : ℕ} (hn : 0 < n) (xs : List EF) (b : Bool) : Fr (Seg.sendEFs n xs) b true :=
  let ⟨x, hx, ho⟩ := fr_sendEFs n xs b; ⟨x, hx, fun _ => ho (by simp [hn])⟩

theorem fr_grind (bits : ℕ) (b : Bool) : Fr (Seg.grind bits) b b := by
  unfold Seg.grind
  split
  · exact fr_ret _ _
  · next h => exact ⟨_, rfl, fun hb => by simp [hb]⟩

theorem fr_reveal (trees : List ℕ) (n : ℕ) (js : List ℕ) (b : Bool) : Fr (Seg.reveal trees n js) b b := by
  refine ⟨b, ?_, id⟩
  show fresh b (List.replicate (trees.length * n) (.act 0)) = some b
  induction trees.length * n with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, fresh] using ih

theorem fr_rates : ∀ k : ℕ, Fr (Seg.rates k) true false
  | 0 => ⟨true, rfl, by simp⟩
  | 1 => fr_draw.bind (fr_ret _ _)
  | k + 2 => (fr_rates (k + 1)).bind ((fr_dup _).bind (fr_draw.bind (fr_ret _ _)))

theorem fr_efs (n : ℕ) : Fr (Seg.efs n) true false := (fr_rates _).bind (fr_ret _ _)

theorem fr_efs_zero : Fr (Seg.efs 0) true true := ⟨true, rfl, id⟩

theorem fr_ef : Fr Seg.ef true false := (fr_efs 1).bind (fr_ret _ _)

theorem fr_indices (bits n : ℕ) : Fr (Seg.indices bits n) true false := (fr_rates _).bind (fr_ret _ _)

/-- A line whose coefficients are sent before its challenge, and values after. -/
theorem fr_line {n d : ℕ} (hd : 0 < d) (m : Line.Coins n d EF) (b : Bool) :
    Fr (Seg.line m) b (decide (0 < n)) :=
  (fr_sendEFs' hd _ _).bind (fr_ef.bind ((fr_sendEFs _ _ _).bind (fr_ret _ _)))

theorem fr_rounds (d bits : ℕ) : ∀ (ts : List (List EF)) (target : EF) (b : Bool),
    Fr (Seg.rounds d bits ts target) b false
  | [], _, b => (fr_ret _ b).weaken
  | _ :: ts, _, _ => (fr_sendEFs' (Nat.succ_pos d) _ _).bind ((fr_grind _ _).bind (fr_ef.bind
      ((fr_rounds d bits ts _ _).bind (fr_ret _ _))))

theorem fr_batch {n d : ℕ} (m : Batch.View n d) (b : Bool) : Fr (Seg.batch m) b false :=
  (fr_dup _).bind (fr_ef.bind ((fr_sendEFs' one_pos _ _).bind ((fr_rounds _ _ _ _ _).bind
    (fr_ret _ _))))

theorem fr_layer {n : ℕ} (m : Batch.View n 3 × Line.Coins 4 2 EF) (b : Bool) :
    Fr (Seg.layer m) b false :=
  (fr_dup _).bind (fr_ef.bind ((fr_batch _ _).bind ((fr_line two_pos _ _).bind (fr_ef.bind
    (fr_ret _ _)))))

theorem fr_seq {o : Bool} : ∀ {ts : List (Seg α)} (b : Bool), (∀ t ∈ ts, ∀ b, Fr t b o) →
    (ts ≠ [] ∨ (o = true → b = true)) → Fr (Seg.seq ts) b o
  | [], b, _, h => ⟨b, rfl, h.resolve_left (by simp)⟩
  | t :: ts, b, ht, _ =>
    (ht t (by simp) b).bind ((fr_seq o (fun t' h' => ht t' (by simp [h'])) (Or.inr id)).bind
      (fr_ret _ _))

theorem fr_seq_same {o : Bool} : ∀ {ts : List (Seg α)}, (∀ t ∈ ts, Fr t o o) → Fr (Seg.seq ts) o o
  | [], _ => fr_ret _ _
  | t :: ts, ht => (ht t (by simp)).bind ((fr_seq_same fun t' h' => ht t' (by simp [h'])).bind
      (fr_ret _ _))

theorem fr_argument (hsealed : 0 < s.sealed) (hdeg : 1 < s.degree) (hcols : 0 < s.columns)
    (v : Piop.View s) (b : Bool) : Fr (Seg.argument v) b false := by
  unfold Seg.argument
  refine (fr_line (by decide) _ _).bind ?_
  refine (fr_efs 5).bind ?_
  refine (fr_seq (o := false) false (fun t ht _ => ?_) (Or.inr fun h => h)).bind ?_
  · simp only [List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    exact fr_layer _ _
  refine (fr_seq (o := true) false (fun t ht _ => ?_) (Or.inl ?_)).bind ?_
  · simp only [List.mem_map] at ht
    obtain ⟨x, -, rfl⟩ := ht
    exact fr_sendEFs' one_pos _ _
  · simpa [List.ofFn_eq_nil_iff] using Nat.pos_iff_ne_zero.mp hsealed
  refine fr_ef.bind ((fr_batch _ _).bind ((fr_line (by omega) _ _).bind ?_))
  have : decide (0 < s.columns) = true := by simpa using hcols
  rw [this]
  exact (fr_efs 3).bind ((fr_dup _).bind (fr_ef.bind (fr_ret _ _)))

theorem fr_opening {n : ℕ} (bits : ℕ) (target : EF) (m : Batch.View n (zkWhirEll - 1)) (b : Bool) :
    Fr (Seg.opening bits target m) b false :=
  (fr_sendEFs' one_pos _ _).bind (fr_ef.bind ((fr_rounds _ _ _ _ _).bind (fr_ret _ _)))

theorem fr_switch (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation) (i : Switch c)
    (b : Bool) : Fr (Seg.switch v d rho start i) b false := by
  unfold Seg.switch
  dsimp only
  refine (fr_commit _ _ _).bind ((fr_commit _ _ _).bind ?_)
  refine Fr.bind (o₁ := decide ((c.rounds.getD i.val default).oodSamples = 0)) ?_ ?_
  · rcases Nat.eq_zero_or_pos (c.rounds.getD i.val default).oodSamples with h | h
    · rw [h]; exact fr_efs_zero
    · rw [decide_eq_false (Nat.pos_iff_ne_zero.mp h)]; exact fr_efs _
  refine Fr.bind (o₁ := true) ?_ ?_
  · obtain ⟨x, hx, ho⟩ := fr_sendEFs (c.rounds.getD i.val default).oodSamples
      (List.ofFn (v.pre.answers i)) (decide ((c.rounds.getD i.val default).oodSamples = 0))
    exact ⟨x, hx, fun _ => ho (by simp; omega)⟩
  exact (fr_grind _ _).bind ((fr_indices _ _).bind ((fr_reveal _ _ _ _).bind ((fr_dup _).bind
    (fr_ef.bind ((fr_opening _ _ _ _).bind (fr_ret _ _))))))

theorem fr_whir (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation) (b : Bool) :
    Fr (Seg.whir v d rho start) b false := by
  unfold Seg.whir
  dsimp only
  refine (fr_dup _).bind (fr_ef.bind ((fr_commit _ _ _).bind ((fr_opening _ _ _ _).bind ?_)))
  refine (fr_seq (o := false) false (fun t ht _ => ?_) (Or.inr fun h => h)).bind ?_
  · simp only [List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    exact fr_switch _ _ _ _ _ _
  refine (fr_commit _ _ _).bind ((fr_commit _ _ _).bind ((fr_sendEFs' one_pos _ _).bind
    (fr_ef.bind ((fr_sendEFs' (by positivity) _ _).bind ?_))))
  refine (fr_seq_same fun t ht => ?_).bind ?_
  · simp only [List.mem_ofFn] at ht
    obtain ⟨m, rfl⟩ := ht
    simpa using fr_sendEFs _ _ true
  exact (fr_grind _ _).bind ((fr_indices _ _).bind ((fr_reveal _ _ _ _).bind ((fr_dup _).bind
    (fr_ef.bind ((fr_dup _).bind ((fr_indices _ _).bind ((fr_reveal _ _ _ _).bind
      ((fr_rounds _ _ _ _ _).bind (fr_ret _ _)))))))))

theorem fr_step (hsealed : 0 < s.sealed) (hdeg : 1 < s.degree) (hcols : 0 < s.columns)
    (dims : List F) (v : ZeroKnowledge.View s c) (d : Draws c) (rho : OOD c) (start : Relation)
    (b : Bool) : Fr (Seg.step dims v d rho start) b false := by
  unfold Seg.step
  exact (fr_send _ _ _).bind ((fr_commit _ _ _).bind ((fr_efs _).bind ((fr_dup _).bind
    (fr_ef.bind ((fr_dup _).bind ((fr_efs _).bind ((fr_argument hsealed hdeg hcols _ _).bind
      ((fr_whir _ _ _ _ _).bind (fr_ret _ _)))))))))

/-! ## Where the challenges of the tape are read -/

namespace Seg

theorem mean_bind_nil (t : Seg α) (f : α → Seg β) (ht : draws t.pat = 0) (h : β → ℚ) :
    (t.bind f).mean h = (f (t.val [])).mean h := by
  simp only [mean, bind, draws_append, ht, Nat.zero_add, List.take_zero, List.drop_zero,
    List.replicate_zero]

/-- What the continuation reads alike, whatever the first read. -/
theorem mean_bind_right (t : Seg α) (f : α → Seg β)
    (hp : ∀ a, (f a).pat = (f (t.val (List.replicate (draws t.pat) default))).pat) {h : β → ℚ}
    {x : ℚ} (hf : ∀ a, (f a).mean h = x) : (t.bind f).mean h = x := by
  rw [mean_bind t f hp, show (fun a => (f a).mean h) = fun _ => x from funext hf, mean_const]

theorem mean_guard (ok : Bool) (t : Seg α) (h : α → ℚ) : (guard ok t).mean h = t.mean h := rfl

theorem mean_seq_getD (d : α) : ∀ (ts : List (Seg α)) (i : ℕ) (hi : i < ts.length) (g : α → ℚ),
    (seq ts).mean (fun l => g (l.getD i d)) = ts[i].mean g
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | t :: ts, 0, _, g => mean_bind_left _ _ fun _ _ => rfl
  | t :: ts, i + 1, hi, g => by
    rw [seq, mean_bind _ _ fun _ => rfl]
    refine (congrArg t.mean (funext fun a => ?_)).trans (mean_const _ _)
    rw [mean_bind _ _ fun _ => rfl]
    simp only [mean_ret, List.getD_cons_succ]
    exact mean_seq_getD d ts i (by simpa using hi) g

theorem mean_line {n d : ℕ} (m : Line.Coins n d EF) (g : EF → ℚ) : (line m).mean g = avg g := by
  unfold line
  rw [mean_bind_nil _ _ rfl, mean_bind_left _ _ (g := g) fun _ _ => rfl, mean_ef]

theorem mean_layer {n : ℕ} (m : Batch.View n 3 × Line.Coins 4 2 EF) (g : EF → ℚ) :
    (layer m).mean (fun x => g x.2.2.2.1) = avg g := by
  unfold layer
  rw [mean_bind_nil _ _ rfl]
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  rw [mean_bind_left _ _ (g := g) fun _ _ => rfl, mean_line]

theorem mean_argument_top (v : Piop.View s) (g : EF → ℚ) :
    (argument v).mean (fun a => g a.top) = avg g := by
  unfold argument
  rw [mean_bind_left _ _ (g := g) fun _ _ => rfl, mean_line]

theorem mean_argument_layer (v : Piop.View s) {i : ℕ} (hi : i < s.layers) (g : EF → ℚ) :
    (argument v).mean (fun a => g (a.layers.getD i (0, 0, [], 0, 0)).2.2.2.1) = avg g := by
  unfold argument
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  rw [mean_bind_left _ _ (g := fun ls => g (ls.getD i (0, 0, [], 0, 0)).2.2.2.1) fun _ _ => rfl,
    mean_seq_getD _ _ i (by simpa using hi) (fun x : LayerDraws => g x.2.2.2.1)]
  simp only [List.getElem_map]
  exact mean_layer _ g

theorem mean_argument_last (v : Piop.View s) (g : EF → ℚ) :
    (argument v).mean (fun a => g a.last) = avg g := by
  unfold argument
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => mean_bind_right _ _ (fun _ => rfl) fun _ =>
    mean_bind_right _ _ (fun _ => rfl) fun _ => mean_bind_right _ _ (fun _ => rfl) fun _ =>
    mean_bind_right _ _ (fun _ => rfl) fun _ => mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  rw [mean_bind_left _ _ (g := g) fun _ _ => rfl, mean_line]

theorem mean_switch_rhos (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation)
    (i : Switch c) (g : List EF → ℚ) :
    (switch v d rho start i).mean (fun x => g x.1) = avgList (oodCount c i) g := by
  unfold switch
  dsimp only
  rw [mean_bind_nil _ _ rfl, mean_bind_nil _ _ rfl, mean_bind_left _ _ (g := g) fun _ _ => rfl,
    mean_efs]
  rfl

theorem mean_whir_switch (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation)
    (i : Switch c) (g : SwitchDraws → ℚ) :
    (whir v d rho start).mean (fun w => g (w.switches.getD i.val ([], [], 0, 0, []))) =
      (switch v d rho start i).mean g := by
  unfold whir
  dsimp only
  rw [mean_bind_nil _ _ rfl]
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  rw [mean_bind_nil _ _ rfl]
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  rw [mean_bind_left _ _ (g := fun sw => g (sw.getD i.val ([], [], 0, 0, []))) fun _ _ => rfl,
    mean_seq_getD _ _ i.val (by simp) g]
  simp only [List.getElem_map, List.getElem_finRange]
  rfl

theorem mean_step_zeta (dims : List F) (v : ZeroKnowledge.View s c) (d : Draws c) (rho : OOD c)
    (start : Relation) (g : List EF → ℚ) :
    (step dims v d rho start).mean (fun sd => g sd.zeta) = avgList zkPadVars g := by
  unfold step
  rw [mean_bind_nil _ _ rfl, mean_bind_nil _ _ rfl, mean_bind_left _ _ (g := g) fun _ _ => rfl,
    mean_efs]

theorem mean_step_arg (dims : List F) (v : ZeroKnowledge.View s c) (d : Draws c) (rho : OOD c)
    (start : Relation) (g : ArgDraws → ℚ) :
    (step dims v d rho start).mean (fun sd => g sd.arg) = (argument v.1).mean g := by
  unfold step
  rw [mean_bind_nil _ _ rfl, mean_bind_nil _ _ rfl]
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  rw [mean_bind_nil _ _ rfl]
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  rw [mean_bind_nil _ _ rfl]
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  exact mean_bind_left _ _ fun _ _ => rfl

theorem mean_step_whir (dims : List F) (v : ZeroKnowledge.View s c) (d : Draws c) (rho : OOD c)
    (start : Relation) (g : WhirDraws → ℚ) :
    (step dims v d rho start).mean (fun sd => g sd.whir) =
      (whir (v.2.getD silent) d rho start).mean g := by
  unfold step
  rw [mean_bind_nil _ _ rfl, mean_bind_nil _ _ rfl]
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  rw [mean_bind_nil _ _ rfl]
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  rw [mean_bind_nil _ _ rfl]
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  refine mean_bind_right _ _ (fun _ => rfl) fun _ => ?_
  rw [mean_guard]
  exact mean_bind_left _ _ fun _ _ => rfl

end Seg

end LeanVM.Hiding
