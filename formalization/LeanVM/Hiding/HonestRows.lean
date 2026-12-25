module

public import LeanVM.Hiding.Honest

@[expose] public section

/-!
# The rows the honest prover commits

Each tree holds its code at every leaf, where a view holds it only at the leaves it opens
(`viewRows`). The rows of a tree read only the folds before it is committed.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir LeanVM.ZeroKnowledge LeanVM.ZeroKnowledge.Opening

variable {c : WhirConfig}

/-- A code's symbol at the point `x` (`Code.opened`). -/
def codeAt {K : Type} [CommRing K] {t : ℕ} (offset : ℕ) (p : K → K) (r : Vec t K) (x : K) : K :=
  p x + x ^ offset * ∑ j, r j * x ^ j.val

/-- Mask `i` of the values `vals` and the code randomness `rand` at the leaf `j`. -/
def maskAt (vals : MaskValues c) (rand : MaskRows c) (i j : ℕ) : EF :=
  if h : i < (sources c).length then
    codeAt ((sources c).get ⟨i, h⟩).length (evalUnivariate (List.ofFn (vals ⟨i, h⟩))) (rand ⟨i, h⟩)
      (domPt c.maskLogDomain j)
  else 0

/-- **The rows the honest prover commits**, by tree (`Seg.whir`'s places) and leaf: the code of
each oracle, mask group, the fresh code and the blinds, at every leaf. -/
def honestRows (d : Draws c) (t : List F) (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c)
    (m : MaskRows c) (blind : Base.Secret c) (k : ℕ) : ℕ → List F :=
  let n := c.nRounds
  let v := fromTable d t 0
  let vals : MaskValues c := fun i => maskMessage d b e o r ((sources c).get i)
  if k = 2 * n + 3 then fun j => (List.ofFn fun i : Mask c => maskAt blind.2.2.1 blind.2.2.2 i j).flatMap EF.toList
  else if k = 2 * n + 2 then fun j =>
    (codeAt (size (Base.lastOracle c))
      (fun x => evalMultilinearByEvals (List.ofFn blind.1) (expandFromUnivariate x (Base.finalVars c)))
      blind.2.1 (domPt (Base.lastOracle c).logHeight j)).toList
  else if k % 2 = 1 then fun j =>
    (List.range (groupSize c (k / 2))).flatMap fun l => (maskAt vals m (groupStart c (k / 2) + l) j).toList
  else if k = 0 then fun j => List.ofFn fun col =>
    codeAt (size (c.oracle 0)) (v.first col) (b col) ((twoAdicGenerator (c.oracle 0).logHeight).pow j)
  else if h : k / 2 - 1 < n then fun j =>
    (List.ofFn fun col => codeAt (size (c.oracle (k / 2 - 1 + 1))) (v.next ⟨⟨k / 2 - 1, h⟩, col⟩)
      (e ⟨⟨k / 2 - 1, h⟩, col⟩) (domPt (c.oracle (k / 2 - 1 + 1)).logHeight j)).flatMap EF.toList
  else fun _ => []

/-- **A tree's rows read only the folds before it is committed**: tree `k` the folds of the
rounds before `k / 2`. -/
theorem honestRows_agree {d d' : Draws c} (t : List F) (b : Initial c) (e : Later c) (o : OOD c)
    (r : BatchCoins c) (m : MaskRows c) (blind : Base.Secret c) {k : ℕ} (hk : k ≤ 2 * c.nRounds + 3)
    (h : ∀ j : Round c, j.val < k / 2 → d.gammas j = d'.gammas j) :
    honestRows d t b e o r m blind k = honestRows d' t b e o r m blind k := by
  have hm : ∀ l, l < groupSize c (k / 2) → k / 2 ≤ c.nRounds →
      maskAt (fun i => maskMessage d b e o r ((sources c).get i)) m (groupStart c (k / 2) + l) =
        maskAt (fun i => maskMessage d' b e o r ((sources c).get i)) m (groupStart c (k / 2) + l) := by
    intro l hl hg
    obtain ⟨hm, he⟩ := maskMessage_group b e o r (d := d) (d' := d') hg hl h
    funext j; simp only [maskAt, hm, dite_true, he]
  unfold honestRows
  by_cases h1 : k = 2 * c.nRounds + 3
  · simp only [h1, ↓reduceIte]
  by_cases h2 : k = 2 * c.nRounds + 2
  · simp only [h2, ↓reduceIte]
  by_cases h3 : k % 2 = 1
  · simp only [h1, h2, h3, ↓reduceIte]
    funext j
    refine List.flatMap_congr fun l hl => ?_
    rw [hm l (List.mem_range.mp hl) (by omega)]
  by_cases h4 : k = 0
  · have ht := table_agree t (d := d) (d' := d') (n := 0) fun j hj => absurd hj (by omega)
    simp only [h1, h2, h3, ↓reduceIte]
    simp only [h4, ↓reduceIte, fromTable, column_agree t 0 ht]
  simp only [h1, h2, h3, h4, ↓reduceIte]
  split
  · next hn =>
    have ht := table_agree t (n := k / 2 - 1 + 1) fun j hj => h j (by omega)
    simp only [fromTable, Fin.succ_mk, column_agree (d := d) (d' := d') t ⟨k / 2 - 1 + 1, by omega⟩ ht]
  · rfl

/-- The row a view opens at a leaf some slot reads is the code there. -/
theorem leafAt_code {m : ℕ} (js : Vec m ℕ) (f : ℕ → List F) {j : ℕ} (h : ∃ k, js k = j) :
    leafAt js (fun k => f (js k)) j = f j := by
  obtain ⟨k, hk⟩ := h
  unfold leafAt
  cases hf : (List.finRange m).find? (fun k => js k = j) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using hk) (hf k (List.mem_finRange k))
  | some k₀ =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    simp [this]

/-! ## The leaves a proof opens -/

theorem reveals_append : ∀ ms ms' : List Move, reveals (ms ++ ms') = reveals ms ++ reveals ms'
  | [], _ => rfl
  | .reveal .. :: ms, ms' => by simp only [List.cons_append, reveals, reveals_append ms ms']
  | .send _ :: ms, ms' => by simp only [List.cons_append, reveals, reveals_append ms ms']
  | .dup :: ms, ms' => by simp only [List.cons_append, reveals, reveals_append ms ms']
  | .grind _ :: ms, ms' => by simp only [List.cons_append, reveals, reveals_append ms ms']
  | .commit .. :: ms, ms' => by simp only [List.cons_append, reveals, reveals_append ms ms']


variable {α β : Type}

/-- Every leaf the segment opens satisfies `Q` on what it reads. -/
def RevealsBy (s : Seg α) (Q : α → ℕ × ℕ → Prop) : Prop := ∀ R, ∀ x ∈ reveals (s.mv R), Q (s.val R) x

/-- The segment opens no leaf. -/
def NoReveals (s : Seg α) : Prop := ∀ R, reveals (s.mv R) = []

theorem NoReveals.revealsBy {s : Seg α} (h : NoReveals s) (Q : α → ℕ × ℕ → Prop) : RevealsBy s Q :=
  fun R x hx => by simp [h R] at hx

theorem RevealsBy.bind {s : Seg α} {f : α → Seg β} {Q₁ : α → ℕ × ℕ → Prop} {Q : β → ℕ × ℕ → Prop}
    (hs : RevealsBy s Q₁) (hf : ∀ a, RevealsBy (f a) Q) (hkeep : ∀ a R x, Q₁ a x → Q ((f a).val R) x) :
    RevealsBy (s.bind f) Q := by
  intro R x hx
  rw [Seg.mv_bind, reveals_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hkeep _ _ _ (hs _ _ hx)
  · exact hf _ _ _ hx

/-- `RevealsBy.bind` after a segment that opens no leaf. -/
theorem RevealsBy.skip {s : Seg α} {f : α → Seg β} {Q : β → ℕ × ℕ → Prop} (hs : NoReveals s)
    (hf : ∀ a, RevealsBy (f a) Q) : RevealsBy (s.bind f) Q :=
  (hs.revealsBy fun _ _ => False).bind hf fun _ _ _ h => h.elim

theorem NoReveals.bind {s : Seg α} {f : α → Seg β} (hs : NoReveals s) (hf : ∀ a, NoReveals (f a)) :
    NoReveals (s.bind f) := fun R => by rw [Seg.mv_bind, reveals_append, hs, hf]; rfl

theorem noReveals_ret (a : α) : NoReveals (Seg.ret a) := fun _ => rfl

theorem noReveals_act {x : Move} (hx : ∀ t j, x ≠ .reveal t j) : NoReveals (Seg.act x) := fun _ => by
  cases x <;> first | rfl | exact absurd rfl (hx _ _)

theorem noReveals_draw : NoReveals Seg.draw := fun _ => rfl

theorem noReveals_rates : ∀ n, NoReveals (Seg.rates n)
  | 0 => noReveals_ret _
  | 1 => noReveals_draw.bind fun _ => noReveals_ret _
  | n + 2 => (noReveals_rates (n + 1)).bind fun _ => (noReveals_act (by simp)).bind fun _ =>
      noReveals_draw.bind fun _ => noReveals_ret _

theorem noReveals_efs (n : ℕ) : NoReveals (Seg.efs n) := (noReveals_rates _).bind fun _ => noReveals_ret _

theorem noReveals_ef : NoReveals Seg.ef := (noReveals_efs _).bind fun _ => noReveals_ret _

theorem noReveals_send (n : ℕ) (m : List F) : NoReveals (Seg.send n m) := fun _ => rfl

theorem noReveals_sendEFs (n : ℕ) (xs : List EF) : NoReveals (Seg.sendEFs n xs) := noReveals_send _ _

theorem noReveals_grind (bits : ℕ) : NoReveals (Seg.grind bits) := by
  unfold Seg.grind; split
  · exact noReveals_ret _
  · exact noReveals_act (by simp)

theorem noReveals_indices (bits n : ℕ) : NoReveals (Seg.indices bits n) :=
  (noReveals_rates _).bind fun _ => noReveals_ret _

theorem noReveals_commit (width height : ℕ) : NoReveals (Seg.commit width height) :=
  noReveals_act (by simp)

theorem noReveals_rounds (d bits : ℕ) : ∀ (ts : List (List EF)) (target : EF),
    NoReveals (Seg.rounds d bits ts target)
  | [], _ => noReveals_ret _
  | _ :: ts, _ => by
    rw [Seg.rounds]
    exact (noReveals_sendEFs _ _).bind fun _ => (noReveals_grind _).bind fun _ =>
      noReveals_ef.bind fun _ => (noReveals_rounds d bits ts _).bind fun _ => noReveals_ret _

theorem noReveals_opening {n : ℕ} (bits : ℕ) (target : EF) (m : Batch.View n (zkWhirEll - 1)) :
    NoReveals (Seg.opening bits target m) :=
  (noReveals_sendEFs _ _).bind fun _ => noReveals_ef.bind fun _ =>
    (noReveals_rounds _ _ _ _).bind fun _ => noReveals_ret _

theorem noReveals_seq : ∀ (ss : List (Seg α)), (∀ s ∈ ss, NoReveals s) → NoReveals (Seg.seq ss)
  | [], _ => noReveals_ret _
  | s :: ss, h => (h s (by simp)).bind fun _ =>
      (noReveals_seq ss fun s hs => h s (by simp [hs])).bind fun _ => noReveals_ret _

theorem reveals_map_reveal : ∀ l : List (ℕ × ℕ), reveals (l.map fun y => .reveal y.1 y.2) = l
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, reveals, reveals_map_reveal l]

/-- The leaves `reveal` opens: the first `n` of `js` in each tree of `trees`. -/
theorem revealsBy_reveal (trees : List ℕ) (n : ℕ) (js : List ℕ) :
    RevealsBy (Seg.reveal trees n js) fun _ x => x.1 ∈ trees ∧ ∃ k < n, x.2 = js.getD k 0 := by
  intro R x hx
  have e : (Seg.reveal trees n js).mv R =
      ((trees.flatMap fun t => (List.range n).map fun k => (t, js.getD k 0)).map fun y => .reveal y.1 y.2) := by
    simp [Seg.reveal, List.map_flatMap]; rfl
  rw [e, reveals_map_reveal] at hx
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
  obtain ⟨t, ht, k, hk, rfl⟩ := hx
  exact ⟨ht, k, hk, rfl⟩

theorem revealsBy_seq {Q : ℕ → α → ℕ × ℕ → Prop} (d₀ : α) : ∀ (ss : List (Seg α)),
    (∀ i (h : i < ss.length), RevealsBy ss[i] (Q i)) →
    RevealsBy (Seg.seq ss) fun as x => ∃ i < ss.length, Q i (as.getD i d₀) x
  | [], _ => (noReveals_ret _).revealsBy _
  | s :: ss, h => by
    refine (h 0 (by simp)).bind (fun a => ?_) fun a R x hx => ⟨0, by simp, by simpa [Seg.seq, Seg.val_bind]⟩
    refine (revealsBy_seq (Q := fun i => Q (i + 1)) d₀ ss fun i hi => h (i + 1) (by simp; omega)).bind
      (fun _ => (noReveals_ret _).revealsBy _) fun as R x ⟨i, hi, hx⟩ => ⟨i + 1, by simp; omega, ?_⟩
    simpa [Seg.ret] using hx

/-- **A switch opens the old oracle at the indices it reads.** -/
theorem revealsBy_switch (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation) (i : Switch c) :
    RevealsBy (Seg.switch v d rho start i)
      fun sw x => x.1 = 2 * i.val ∧ ∃ k < (c.oracle i.val).randomness, x.2 = sw.2.1.getD k 0 := by
  unfold Seg.switch
  refine RevealsBy.skip (noReveals_commit _ _) fun _ => RevealsBy.skip (noReveals_commit _ _) fun _ =>
    RevealsBy.skip (noReveals_efs _) fun rhos => RevealsBy.skip (noReveals_sendEFs _ _) fun _ =>
    RevealsBy.skip (noReveals_grind _) fun _ => RevealsBy.skip (noReveals_indices _ _) fun idx => ?_
  refine (revealsBy_reveal _ _ _).bind (fun _ => NoReveals.revealsBy ((noReveals_act (by simp)).bind fun _ =>
    noReveals_ef.bind fun _ => (noReveals_opening _ _ _).bind fun _ => noReveals_ret _) _) ?_
  rintro _ R x ⟨h1, k, hk, h2⟩
  exact ⟨by simpa using h1, k, hk, h2⟩

/-- The leaf `x.2` of tree `x.1` (`Seg.whir`'s places) is one the challenges `w` read for it. -/
def AtPos (w : WhirDraws) (x : ℕ × ℕ) : Prop :=
  let p := (drawsOf (c := c) w).positions
  (∃ i : Round c, x.1 = 2 * i.val ∧ ∃ k, p.oracle i k = x.2) ∨
  (x.1 = 2 * c.nRounds + 2 ∧ ∃ k, p.oracle (Fin.last _) k = x.2) ∨
  (x.1 % 2 = 1 ∧ x.1 ≤ 2 * c.nRounds + 3 ∧ ∃ k, p.masks k = x.2)

/-- **The opening opens each tree at the positions it reads for it.** -/
theorem revealsBy_whir (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation) :
    RevealsBy (Seg.whir v d rho start) (AtPos (c := c)) := by
  unfold Seg.whir
  refine RevealsBy.skip (noReveals_act (by simp)) fun _ => RevealsBy.skip noReveals_ef fun _ =>
    RevealsBy.skip (noReveals_commit _ _) fun _ => RevealsBy.skip (noReveals_opening _ _ _) fun _ => ?_
  refine (revealsBy_seq (Q := fun i sw x => x.1 = 2 * i ∧ ∃ k < (c.oracle i).randomness, x.2 = sw.2.1.getD k 0)
    ([], [], 0, 0, []) _ fun i hi => ?_).bind (fun sws => ?_) ?_
  · simp only [List.getElem_map, List.getElem_finRange]
    exact revealsBy_switch v d rho start ⟨i, by simpa using hi⟩
  · refine RevealsBy.skip (noReveals_commit _ _) fun _ => RevealsBy.skip (noReveals_commit _ _) fun _ =>
      RevealsBy.skip (noReveals_sendEFs _ _) fun _ => RevealsBy.skip noReveals_ef fun _ =>
      RevealsBy.skip (noReveals_sendEFs _ _) fun _ =>
      RevealsBy.skip (noReveals_seq _ fun s hs => ?_) fun _ =>
      RevealsBy.skip (noReveals_grind _) fun _ => RevealsBy.skip (noReveals_indices _ _) fun positions => ?_
    · simp only [List.mem_ofFn] at hs
      obtain ⟨m, rfl⟩ := hs
      exact noReveals_sendEFs _ _
    refine (revealsBy_reveal _ _ _).bind (fun _ => ?_) ?_
    · refine RevealsBy.skip (noReveals_act (by simp)) fun _ => RevealsBy.skip noReveals_ef fun _ =>
        RevealsBy.skip (noReveals_act (by simp)) fun _ => RevealsBy.skip (noReveals_indices _ _) fun mp => ?_
      refine (revealsBy_reveal _ _ _).bind (fun _ => NoReveals.revealsBy ((noReveals_rounds _ _ _ _).bind
        fun _ => noReveals_ret _) _) ?_
      rintro _ R x ⟨h1, k, hk, h2⟩
      refine Or.inr (Or.inr ⟨?_, ?_, ⟨k, hk⟩, h2.symm⟩)
      · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at h1
        omega
      · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at h1
        omega
    · rintro _ R x ⟨h1, k, hk, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h1 | h1
      · refine Or.inl ⟨Fin.last _, h1, ⟨k, hk⟩, ?_⟩
        simp only [drawsOf, Fin.val_last, lt_irrefl, ite_false, vecOf, h2]
        rfl
      · refine Or.inr (Or.inl ⟨h1, ⟨k, hk⟩, ?_⟩)
        simp only [drawsOf, Fin.val_last, lt_irrefl, ite_false, vecOf, h2]
        rfl
  · rintro sws R x ⟨i, hi, h1, k, hk, h2⟩
    simp only [List.length_map, List.length_finRange] at hi
    refine Or.inl ⟨⟨i, by omega⟩, h1, ⟨k, hk⟩, ?_⟩
    simp only [drawsOf, hi, ite_true, vecOf, h2]
    rfl

theorem noReveals_line {n d : ℕ} (m : Line.Coins n d EF) : NoReveals (Seg.line m) :=
  (noReveals_sendEFs _ _).bind fun _ => noReveals_ef.bind fun _ => (noReveals_sendEFs _ _).bind fun _ =>
    noReveals_ret _

theorem noReveals_batch {n d : ℕ} (m : Batch.View n d) : NoReveals (Seg.batch m) :=
  (noReveals_act (by simp)).bind fun _ => noReveals_ef.bind fun _ => (noReveals_sendEFs _ _).bind fun _ =>
    (noReveals_rounds _ _ _ _).bind fun _ => noReveals_ret _

theorem noReveals_argument {s : Piop.Shape} (v : Piop.View s) : NoReveals (Seg.argument v) := by
  unfold Seg.argument
  refine (noReveals_line _).bind fun _ => (noReveals_efs _).bind fun _ =>
    (noReveals_seq _ fun s hs => ?_).bind fun _ => (noReveals_seq _ fun s hs => ?_).bind fun _ =>
    noReveals_ef.bind fun _ => (noReveals_batch _).bind fun _ => (noReveals_line _).bind fun _ =>
    (noReveals_efs _).bind fun _ => (noReveals_act (by simp)).bind fun _ => noReveals_ef.bind fun _ =>
    noReveals_ret _
  · simp only [List.mem_map] at hs
    obtain ⟨i, -, rfl⟩ := hs
    exact (noReveals_act (by simp)).bind fun _ => noReveals_ef.bind fun _ => (noReveals_batch _).bind fun _ =>
      (noReveals_line _).bind fun _ => noReveals_ef.bind fun _ => noReveals_ret _
  · simp only [List.mem_map] at hs
    obtain ⟨x, -, rfl⟩ := hs
    exact noReveals_sendEFs _ _

/-- **The proof opens each tree only at the positions it reads for it.** -/
theorem revealsBy_step {s : Piop.Shape} (dims : List F) (v : ZeroKnowledge.View s c) (d : Draws c)
    (rho : OOD c) (start : Relation) :
    RevealsBy (Seg.step dims v d rho start) fun sd x => AtPos (c := c) sd.whir x := by
  unfold Seg.step
  refine RevealsBy.skip (noReveals_send _ _) fun _ => RevealsBy.skip (noReveals_commit _ _) fun _ =>
    RevealsBy.skip (noReveals_efs _) fun _ => RevealsBy.skip (noReveals_act (by simp)) fun _ =>
    RevealsBy.skip noReveals_ef fun _ => RevealsBy.skip (noReveals_act (by simp)) fun _ =>
    RevealsBy.skip (noReveals_efs _) fun _ => RevealsBy.skip (noReveals_argument _) fun _ => ?_
  intro R x hx
  simp only [Seg.guard] at hx
  split at hx
  · exact ((revealsBy_whir _ _ _ _).bind (fun _ => (noReveals_ret _).revealsBy _) fun _ _ _ h => h) R x hx
  · simp [reveals] at hx

/-! ## The rows a view opens are the honest rows -/

theorem maskRows_at (P : Positions c) (sec : Base.Secret c) (i : Mask c) (k : Fin c.maskQueries) :
    Base.maskRows P sec i k = maskAt sec.2.2.1 sec.2.2.2 i (P.masks k) := by
  simp only [maskAt, i.isLt, dite_true]; rfl

theorem lastRows_at (P : Positions c) (sec : Base.Secret c) (k : Fin (Base.lastOracle c).randomness) :
    Base.lastRows P sec k = codeAt (size (Base.lastOracle c))
      (fun x => evalMultilinearByEvals (List.ofFn sec.1) (expandFromUnivariate x (Base.finalVars c)))
      sec.2.1 (domPt (Base.lastOracle c).logHeight (P.oracle (Fin.last _) k)) := rfl

section
variable (d : Draws c) (rho : OOD c) (start : Relation) (point : Vec (Base.finalVars c) EF) (V : Input c)
  (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) (m : MaskRows c) (blind : Base.Secret c)

theorem real_pre : (disclose d rho start point (Opening.real d rho start V b e o r m blind)).pre =
    beforeBase d rho V b e o r := rfl

theorem real_masks : (disclose d rho start point (Opening.real d rho start V b e o r m blind)).masks =
    Base.maskRows d.positions (secret d V b e o r m) := rfl

theorem real_fresh : (disclose d rho start point (Opening.real d rho start V b e o r m blind)).fresh =
    Base.lastRows d.positions blind := rfl

theorem real_blinds : (disclose d rho start point (Opening.real d rho start V b e o r m blind)).blinds =
    Base.maskRows d.positions blind := rfl

end

/-- **At every leaf the proof opens, the honest prover's row is the one the view opens.** -/
theorem honestRows_view {s : Piop.Shape} (pre : Piop.View s) (rho : OOD c) (start : Relation)
    (point : Vec (Base.finalVars c) EF) (T : List F) (b : Initial c) (e : Later c) (o : OOD c)
    (r : BatchCoins c) (m : MaskRows c) (blind : Base.Secret c) (sd : StepDraws) {t j : ℕ}
    (hpos : AtPos (c := c) sd.whir (t, j)) :
    honestRows (drawsOf sd.whir) T b e o r m blind t j =
      viewRows (s := s) (pre, some (disclose (drawsOf sd.whir) rho start point
        (Opening.real (drawsOf sd.whir) rho start (honest (drawsOf sd.whir) rho start T) b e o r m blind)))
        sd t j := by
  set d := drawsOf (c := c) sd.whir with hd
  unfold viewRows honestRows
  simp only [Option.getD_some]
  rw [← hd]
  have hmask : t % 2 = 1 → ∃ k, d.positions.masks k = j := by
    rintro ht
    obtain ⟨i, hi, -⟩ | ⟨hi, -⟩ | ⟨-, -, hk⟩ := hpos
    · simp only at hi; omega
    · simp only at hi; omega
    · exact hk
  by_cases h1 : t = 2 * c.nRounds + 3
  · simp only [h1, ↓reduceIte]
    rw [← leafAt_code d.positions.masks
      (fun j => (List.ofFn fun i : Mask c => maskAt blind.2.2.1 blind.2.2.2 i j).flatMap EF.toList)
      (hmask (by omega))]
    simp only [real_blinds, maskRows_at]
  have hor : ∀ i : Round c, t = 2 * i.val → ∃ k, d.positions.oracle i k = j := by
    rintro i rfl
    obtain ⟨i', hi, hk⟩ | ⟨hi, -⟩ | ⟨ho, -⟩ := hpos
    · simp only at hi
      obtain rfl : i = i' := Fin.ext (by omega)
      exact hk
    · simp only at hi; have := i.isLt; omega
    · simp only at ho; omega
  simp only [h1, ↓reduceIte]
  by_cases h2 : t = 2 * c.nRounds + 2
  · simp only [h2, ↓reduceIte]
    have hl : ∃ k, d.positions.oracle (Fin.last _) k = j := by
      obtain ⟨i, hi, -⟩ | ⟨-, hk⟩ | ⟨ho, -⟩ := hpos
      · simp only at hi; have := i.isLt; omega
      · exact hk
      · simp only at ho; omega
    rw [← leafAt_code (d.positions.oracle (Fin.last _)) (fun j => (codeAt (size (Base.lastOracle c))
      (fun x => evalMultilinearByEvals (List.ofFn blind.1) (expandFromUnivariate x (Base.finalVars c)))
      blind.2.1 (domPt (Base.lastOracle c).logHeight j)).toList) hl]
    rfl
  simp only [h2, ↓reduceIte]
  by_cases h3 : t % 2 = 1
  · simp only [h3, ↓reduceIte]
    rw [← leafAt_code d.positions.masks (fun j => (List.range (groupSize c (t / 2))).flatMap fun l =>
      (maskAt (fun i => maskMessage d b e o r ((sources c).get i)) m (groupStart c (t / 2) + l) j).toList)
      (hmask h3)]
    congr 1
  simp only [h3, ↓reduceIte]
  by_cases h4 : t = 0
  · simp only [h4, ↓reduceIte]
    rw [← leafAt_code (d.positions.oracle 0) (fun j => List.ofFn fun col =>
      codeAt (size (c.oracle 0)) ((fromTable d T 0).first col) (b col)
        ((twoAdicGenerator (c.oracle 0).logHeight).pow j)) (hor 0 (by simp [h4]))]
    rfl
  simp only [h4, ↓reduceIte]
  split
  · next h =>
    dsimp only
    rw [← leafAt_code (d.positions.oracle (Fin.succ ⟨t / 2 - 1, h⟩)) (fun j =>
      (List.ofFn fun col => codeAt (size (c.oracle (t / 2 - 1 + 1))) ((fromTable d T 0).next ⟨⟨t / 2 - 1, h⟩, col⟩)
        (e ⟨⟨t / 2 - 1, h⟩, col⟩) (domPt (c.oracle (t / 2 - 1 + 1)).logHeight j)).flatMap EF.toList)
      (hor _ (by simp; omega))]
    rfl
  · next h =>
    exfalso
    obtain ⟨i, hi, -⟩ | ⟨hi, -⟩ | ⟨ho, -⟩ := hpos
    · simp only at hi; have := i.isLt; omega
    · simp only at hi; omega
    · simp only at ho; omega

end LeanVM.Hiding
