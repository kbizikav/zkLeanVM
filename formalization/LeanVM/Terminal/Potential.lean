module

public import LeanVM.Terminal.Role

@[expose] public section

/-!
# The potential of a log of hashes

Each group of challenges of a run in the log, begun doomed, weighs its escape probability, the
digests already in the log fixed and the others averaged (`kweight`, at the last edge of the
group that the log holds). The potential `kpot` of a log is the sum of these, at most one, and
one if the log has an accident.

* A fresh hash raises it in the mean by at most the escape bound and an accident's probability
  (`kex_step`): the edge's string holds a message of the prover (a new group, at most `ε`), or
  goes on in a group (its weight moves to the new edge, the same in the mean), or is in no run.
* A log in which a session's run accepts on a bad history has potential one (`one_le_ktotal`):
  some group of the run begins doomed and ends by an escape.

So a run that accepts on a bad history has probability at most the log's size times these
(`kfs_bound`).
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

/-! ## Escape probabilities are probabilities -/

/-- At the draw of a new digest, the escape probability is the mean over the digest. -/
theorem kesc_draw_mean (ε : ℚ) (B : List KEv → Prop) (h : List KEv) (k : UInt8 → KP Bool)
    {b : Buf} (hb : b.rem = 0) :
    kesc ε B h (.draw k) b = Ex (uniformBytes 32)
      (fun d => kesc ε B (h ++ [KEv.digest d]) (k (d.getD 31 0)) ⟨d, 31⟩) := by
  rw [kesc_draw_zero ε B h k hb, ex_digest]

theorem kesc_bounds (ε : ℚ) (B : List KEv → Prop) (h : List KEv) (p : KP Bool) (b : Buf) :
    0 ≤ kesc ε B h p b ∧ kesc ε B h p b ≤ 1 := by
  induction p generalizing h b with
  | ret a =>
    cases a with
    | false => simp [kesc]
    | true => simp only [kesc]; split <;> norm_num
  | fail => simp [kesc]
  | absorb s k ih => rw [kesc_absorb]; exact ih _ _
  | draw k ih =>
    by_cases hb : b.rem = 0
    · rw [kesc_draw_mean ε B h k hb]
      exact ⟨ex_nonneg _ fun d => (ih _ _ _).1, ex_le_const _ fun d => (ih _ _ _).2⟩
    · rw [kesc_draw_ne ε B h k hb]; exact ih _ _ _
  | read n k ih =>
    cases n with
    | zero => rw [kesc_read0]; exact ih _ _ _
    | succ n => rw [kesc_read]; split <;> norm_num
  | commit k ih => rw [kesc_commit]; split <;> norm_num
  | opening root lh i pre k ih =>
    simp only [kesc]
    split
    · split
      · exact ih _ _ _
      · norm_num
    · norm_num
  | consumed k ih => rw [kesc_consumed]; exact ih _ _

/-! ## The potential -/

variable {S : Type}

/-- The group of the state goes on in the log: the string of the program's next digest, with no
message of the prover in it, is an edge. -/
def KSucc (fam : KFamily S) (E : HLog) (e : List UInt8 × List UInt8) (s : S) (st : KSt) :
    Prop :=
  ∃ x d h' k, (e.2 ++ x, d) ∈ E ∧
    Feed (wordIn E) (fam.G s) st.h st.p st.b x none h' (.draw k) none

/-- **The weight of a role**: at the last edge of a group begun doomed, the escape probability
of the rest of the group. -/
noncomputable def kweight (fam : KFamily S) (E : HLog) (e : List UInt8 × List UInt8) (s : S)
    (st : KSt) : ℚ :=
  open Classical in
  if st.dm ∧ ¬ KSucc fam E e s st then kesc fam.ε (fam.B s) st.h st.p st.b else 0

/-- The weight of an edge: that of its role. -/
noncomputable def kterm (fam : KFamily S) (E : HLog) (e : List UInt8 × List UInt8) : ℚ :=
  open Classical in
  if h : ∃ p : S × KSt, KRole fam E e p.1 p.2 then kweight fam E e h.choose.1 h.choose.2 else 0

/-- The weights of a log. -/
noncomputable def ktotal (fam : KFamily S) (E : HLog) : ℚ := (E.map (kterm fam E)).sum

/-- **The potential of a log.** -/
noncomputable def kpot (fam : KFamily S) (E : HLog) : ℚ :=
  open Classical in if NoAcc E then min 1 (ktotal fam E) else 1

variable {fam : KFamily S} {E : HLog} {e e₀ : List UInt8 × List UInt8} {s : S} {st : KSt}
  {dm : Prop} {h' : List KEv} {k : UInt8 → KP Bool}

theorem kweight_nonneg (fam : KFamily S) (E : HLog) (e : List UInt8 × List UInt8) (s : S)
    (st : KSt) : 0 ≤ kweight fam E e s st := by
  unfold kweight
  split
  · exact (kesc_bounds _ _ _ _ _).1
  · exact le_refl _

theorem kterm_nonneg (fam : KFamily S) (E : HLog) (e : List UInt8 × List UInt8) :
    0 ≤ kterm fam E e := by
  unfold kterm
  split
  · exact kweight_nonneg _ _ _ _ _
  · exact le_refl _

theorem ktotal_nonneg (fam : KFamily S) (E : HLog) : 0 ≤ ktotal fam E :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact kterm_nonneg fam E e

theorem kpot_nonneg (fam : KFamily S) (E : HLog) : 0 ≤ kpot fam E := by
  unfold kpot
  split
  · exact le_min zero_le_one (ktotal_nonneg fam E)
  · exact zero_le_one

theorem kpot_le_one (fam : KFamily S) (E : HLog) : kpot fam E ≤ 1 := by
  unfold kpot
  split
  · exact min_le_left _ _
  · exact le_refl _

theorem kpot_nil (fam : KFamily S) : kpot fam [] = 0 := by
  simp [kpot, NoAcc, ktotal]

theorem kterm_eq (hE : NoAcc E) (h : KRole fam E e s st) :
    kterm fam E e = kweight fam E e s st := by
  have hex : ∃ p : S × KSt, KRole fam E e p.1 p.2 := ⟨(s, st), h⟩
  obtain ⟨h1, h2⟩ := krole_unique hE hex.choose_spec h
  unfold kterm
  rw [dite_eq_left hex, h1, h2]

theorem ksingle_le_total (he : e ∈ E) : kterm fam E e ≤ ktotal fam E :=
  List.single_le_sum (fun x hx => by
    obtain ⟨e', _, rfl⟩ := List.mem_map.mp hx
    exact kterm_nonneg fam E e') _ (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem KSucc.cons (hE : NoAcc (e₀ :: E)) (h : KSucc fam E e s st) :
    KSucc fam (e₀ :: E) e s st := by
  obtain ⟨x, d, h', k, hm, hf⟩ := h
  exact ⟨x, d, h', k, List.mem_cons_of_mem _ hm, hf.congr fun root hroot =>
    (wordIn_cons_held hE hm (List.suffix_append _ _).isInfix root hroot).symm⟩

theorem kweight_cons_le (hE : NoAcc (e₀ :: E)) (e : List UInt8 × List UInt8) (s : S)
    (st : KSt) : kweight fam (e₀ :: E) e s st ≤ kweight fam E e s st := by
  unfold kweight
  split
  · next hc => rw [ite_eq_left ⟨hc.1, fun hs => hc.2 (hs.cons hE)⟩]
  · split
    · exact (kesc_bounds _ _ _ _ _).1
    · exact le_refl _

/-- A later edge does not raise the weight of an edge. -/
theorem kterm_cons_le (hE : NoAcc (e₀ :: E)) (hne : e ≠ e₀) :
    kterm fam (e₀ :: E) e ≤ kterm fam E e := by
  by_cases hex : ∃ p : S × KSt, KRole fam E e p.1 p.2
  · obtain ⟨⟨s, st⟩, hr⟩ := hex
    rw [kterm_eq hE (hr.cons hE), kterm_eq hE.tail hr]
    exact kweight_cons_le hE _ _ _
  · have hex' : ¬ ∃ p : S × KSt, KRole fam (e₀ :: E) e p.1 p.2 := by
      rintro ⟨⟨s, st⟩, hr⟩
      rcases krole_cons hE hr with hr | ⟨heq, -⟩
      · exact hex ⟨(s, st), hr⟩
      · exact hne heq
    unfold kterm
    rw [dite_eq_right hex, dite_eq_right hex']

theorem kne_of_dom {x d : List UInt8} (he : e ∈ E) (hx : ∀ e ∈ E, e.1 ≠ x) : e ≠ (x, d) := by
  rintro rfl
  exact hx _ he rfl

theorem kold_sum_le {x d : List UInt8} (hE : NoAcc ((x, d) :: E)) (hx : ∀ e ∈ E, e.1 ≠ x) :
    (E.map (kterm fam ((x, d) :: E))).sum ≤ ktotal fam E :=
  List.sum_le_sum fun _ he => kterm_cons_le hE (kne_of_dom he hx)

theorem ksum_map_le_sub {α : Type} (l : List α) (f f' : α → ℚ) (hle : ∀ a ∈ l, f' a ≤ f a)
    (a₀ : α) (h₀ : a₀ ∈ l) (hz : f' a₀ = 0) : (l.map f').sum ≤ (l.map f).sum - f a₀ := by
  classical
  induction l with
  | nil => simp at h₀
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a = a₀
    · subst ha
      have := List.sum_le_sum fun b hb => hle b (List.mem_cons_of_mem _ hb)
      linarith
    · have h₀' : a₀ ∈ l := (List.mem_cons.mp h₀).resolve_left fun h => ha h.symm
      have := ih (fun b hb => hle b (List.mem_cons_of_mem _ hb)) h₀'
      have := hle a List.mem_cons_self
      linarith

/-! ## A fresh hash -/

/-- **A string with a role to take**: the weight the other edges lose (`drop`) and the escape
bound cover the new edge's mean weight. -/
theorem kvacant_bound (hE : NoAcc E) {x : List UInt8} (hx : ∀ e ∈ E, e.1 ≠ x)
    (hv : KVacant fam E x s dm h' k) :
    ∃ drop : ℚ, 0 ≤ drop ∧ drop ≤ ktotal fam E ∧
      (∀ d, NoAcc ((x, d) :: E) →
        (E.map (kterm fam ((x, d) :: E))).sum ≤ ktotal fam E - drop) ∧
      (open Classical in if dm then kesc fam.ε (fam.B s) h' (.draw k) Buf.empty else 0)
        ≤ drop + fam.ε := by
  classical
  have hlen := hv.length hE
  have hzero : ∀ A : ℚ, A ≤ fam.ε → ∃ drop : ℚ, 0 ≤ drop ∧ drop ≤ ktotal fam E ∧
      (∀ d, NoAcc ((x, d) :: E) →
        (E.map (kterm fam ((x, d) :: E))).sum ≤ ktotal fam E - drop) ∧
      A ≤ drop + fam.ε :=
    fun A hA => ⟨0, le_refl _, ktotal_nonneg fam E,
      fun d hd => by rw [sub_zero]; exact kold_sum_le hd hx, by linarith⟩
  -- a message's group, if doomed, escapes with probability at most `ε`
  have hmsg : ∀ {h₀ : List KEv} {p₀ : KP Bool} {b₀ : Buf} {x' : List UInt8} {q : Prop},
      Feed (wordIn E) (fam.G s) h₀ p₀ b₀ x' none h' (.draw k) (some q) →
      (if q then kesc fam.ε (fam.B s) h' (.draw k) Buf.empty else 0) ≤ fam.ε := by
    intro h₀ p₀ b₀ x' q hf
    split
    · next hq => exact Feed.kesc_le hf (fun q' hq' => by cases hq') q rfl hq
    · exact fam.ε_nonneg
  rcases hv with ⟨x', g', rfl, hf, rfl⟩ | ⟨e', st, x', g', hr, rfl, hf, rfl⟩
  · cases g' with
    | some q => exact hzero _ (hmsg hf)
    | none =>
      refine hzero _ ?_
      split
      · rw [← hf.kesc_eq fam.ε (fam.B s) rfl rfl]
        exact fam.root s
      · exact fam.ε_nonneg
  · cases g' with
    | some q => exact hzero _ (hmsg hf)
    | none =>
      have hesc := hf.kesc_eq fam.ε (fam.B s) rfl rfl
      have hns : ¬ KSucc fam E e' s st := by
        rintro ⟨x'', d'', h'', k'', hm'', hf''⟩
        have := hf.input_eq rfl rfl hf''
        subst this
        exact hx _ hm'' rfl
      refine ⟨kterm fam E e', kterm_nonneg _ _ _, ksingle_le_total hr.mem, fun d hd => ?_, ?_⟩
      · refine ksum_map_le_sub E _ _ (fun a ha => kterm_cons_le hd (kne_of_dom ha hx)) e'
          hr.mem ?_
        rw [kterm_eq hd (hr.cons hd)]
        have hS : KSucc fam ((e'.2 ++ x', d) :: E) e' s st :=
          ⟨x', d, h', k, List.mem_cons_self,
            hf.congr fun root _ => (wordIn_cons_of_length hd hlen root).symm⟩
        unfold kweight
        rw [ite_eq_right fun hc => hc.2 hS]
      · rw [kterm_eq hE hr]
        unfold kweight
        show (if st.dm then kesc fam.ε (fam.B s) h' (.draw k) Buf.empty else 0) ≤ _
        by_cases hdm : st.dm
        · rw [ite_eq_left hdm, ite_eq_left ⟨hdm, hns⟩, hesc]
          linarith [fam.ε_nonneg]
        · rw [ite_eq_right hdm, ite_eq_right fun hc => hdm hc.1]
          linarith [fam.ε_nonneg]

/-- The newest edge has no weight when its string had no role to take. -/
theorem kterm_new_none {x d : List UInt8} (hE : NoAcc ((x, d) :: E)) (hx : ∀ e ∈ E, e.1 ≠ x)
    (hv : ¬ ∃ s dm h' k, KVacant fam E x s dm h' k) : kterm fam ((x, d) :: E) (x, d) = 0 := by
  have hex : ¬ ∃ p : S × KSt, KRole fam ((x, d) :: E) (x, d) p.1 p.2 := by
    rintro ⟨⟨s, st⟩, hr⟩
    rcases krole_cons hE hr with hr | ⟨-, dm, h', k, hvac, -⟩
    · exact hx _ hr.mem rfl
    · exact hv ⟨s, dm, h', k, hvac⟩
  unfold kterm
  rw [dite_eq_right hex]

/-- **What a fresh hash does to the weights**: the other edges lose `drop`, and the new edge
weighs `Gw` of its digest, of mean `A`, at most `drop` and the escape bound. -/
theorem kfwd_shape (fam : KFamily S) (hE : NoAcc E) {x : List UInt8} (hx : ∀ e ∈ E, e.1 ≠ x) :
    ∃ (drop A : ℚ) (Gw : List UInt8 → ℚ), 0 ≤ drop ∧ drop ≤ ktotal fam E ∧ (∀ d, 0 ≤ Gw d) ∧
      A ≤ drop + fam.ε ∧ Ex (uniformBytes 32) Gw = A ∧
      ∀ d, NoAcc ((x, d) :: E) → ktotal fam ((x, d) :: E) ≤ ktotal fam E - drop + Gw d := by
  classical
  by_cases hv : ∃ s dm h' k, KVacant fam E x s dm h' k
  · obtain ⟨s, dm, h', k, hv⟩ := hv
    obtain ⟨drop, hd0, hdle, hsum, hesc⟩ := kvacant_bound hE hx hv
    refine ⟨drop, (if dm then kesc fam.ε (fam.B s) h' (.draw k) Buf.empty else 0),
      fun d => if dm then
        kesc fam.ε (fam.B s) (h' ++ [KEv.digest d]) (k (d.getD 31 0)) ⟨d, 31⟩ else 0,
      hd0, hdle, fun d => ?_, hesc, ?_, fun d hd => ?_⟩
    · split
      · exact (kesc_bounds _ _ _ _ _).1
      · exact le_refl _
    · by_cases hdm : dm
      · simp only [hdm, ↓reduceIte]
        rw [kesc_draw_mean fam.ε (fam.B s) h' k (b := Buf.empty) rfl]
      · simp only [hdm, ↓reduceIte]
        exact ex_const _ 0
    · have h1 := hsum d hd
      have h2 : kterm fam ((x, d) :: E) (x, d) ≤ if dm then
          kesc fam.ε (fam.B s) (h' ++ [KEv.digest d]) (k (d.getD 31 0)) ⟨d, 31⟩ else 0 := by
        rw [kterm_eq hd (hv.role hd)]
        unfold kweight
        split
        · next hc =>
          rw [ite_eq_left (show dm from hc.1)]
          exact le_refl _
        · split
          · exact (kesc_bounds _ _ _ _ _).1
          · exact le_refl _
      simp only [ktotal, List.map_cons, List.sum_cons] at h1 ⊢
      linarith
  · refine ⟨0, 0, fun _ => 0, le_refl _, ktotal_nonneg _ _, fun _ => le_refl _,
      by linarith [fam.ε_nonneg], ex_const _ 0, fun d hd => ?_⟩
    have h0 : kterm fam ((x, d) :: E) (x, d) = 0 := kterm_new_none hd hx hv
    have h1 := kold_sum_le (fam := fam) hd hx
    simp only [ktotal, List.map_cons, List.sum_cons, h0] at h1 ⊢
    linarith

/-- **A fresh hash raises the potential, in the mean, by at most** the escape bound and an
accident's probability. -/
theorem kex_step (fam : KFamily S) (E : HLog) (x : List UInt8) (hx : ∀ e ∈ E, e.1 ≠ x) :
    Ex (uniformBytes 32) (fun d => kpot fam ((x, d) :: E))
      ≤ kpot fam E + (fam.ε + 4 * logSize ((x, []) :: E) / 256 ^ 30) := by
  classical
  have hacc := ex_not_fresh E x hx
  have hacc0 : (0 : ℚ) ≤ 4 * logSize ((x, []) :: E) / 256 ^ 30 := by positivity
  have hbig : Ex (uniformBytes 32) (fun d => kpot fam ((x, d) :: E)) ≤ 1 :=
    ex_le_const _ fun d => kpot_le_one fam _
  have hε := fam.ε_nonneg
  by_cases hE : NoAcc E
  swap
  · have : kpot fam E = 1 := by unfold kpot; rw [ite_eq_right hE]
    rw [this]; linarith
  by_cases h1 : 1 ≤ ktotal fam E
  · have : kpot fam E = 1 := by unfold kpot; rw [ite_eq_left hE, min_eq_left h1]
    rw [this]; linarith
  have hΨ : kpot fam E = ktotal fam E := by
    unfold kpot; rw [ite_eq_left hE, min_eq_right (le_of_not_ge h1)]
  obtain ⟨drop, A, Gw, hd0, hdle, hG0, hAle, hGmean, hpt⟩ := kfwd_shape fam hE hx
  have hpoint : ∀ d, kpot fam ((x, d) :: E) ≤
      (if Fresh E x d then (0 : ℚ) else 1) + (Gw d + (ktotal fam E - drop)) := by
    intro d
    by_cases hf : Fresh E x d
    · rw [ite_eq_left hf]
      have hy : NoAcc ((x, d) :: E) := ⟨hE, hf⟩
      have := hpt d hy
      unfold kpot
      rw [ite_eq_left hy]
      linarith [min_le_right (1 : ℚ) (ktotal fam ((x, d) :: E))]
    · rw [ite_eq_right hf]
      linarith [kpot_le_one fam ((x, d) :: E), hG0 d]
  have h1 := ex_mono (uniformBytes 32) hpoint
  rw [ex_add, ex_add_const, hGmean] at h1
  rw [hΨ]
  linarith

/-! ## An accepting run -/

/-- **A session's run accepts in the log, on a bad history**: after an edge of the run, the
program ends accepting, with no digest more. -/
def KAccepts (fam : KFamily S) (E : HLog) : Prop :=
  ∃ s e st x h' g', KRole fam E e s st ∧
    Feed (wordIn E) (fam.G s) st.h st.p st.b x none h' (.ret true) g' ∧ fam.B s h'

/-- Some role of the log has weight one. -/
def KWon (fam : KFamily S) (E : HLog) : Prop :=
  ∃ e s st, KRole fam E e s st ∧ kweight fam E e s st = 1

theorem KWon.total (hE : NoAcc E) (h : KWon fam E) : 1 ≤ ktotal fam E := by
  obtain ⟨e, s, st, hr, hw⟩ := h
  rw [← hw, ← kterm_eq hE hr]
  exact ksingle_le_total hr.mem

/-- A role at the end of a group begun doomed, the group ended by an escape, has weight one. -/
theorem kwon_of (hr : KRole fam E e s st) (hb : st.dm) (hns : ¬ KSucc fam E e s st)
    (hesc : kesc fam.ε (fam.B s) st.h st.p st.b = 1) : KWon fam E := by
  refine ⟨e, s, st, hr, ?_⟩
  unfold kweight
  rw [ite_eq_left ⟨hb, hns⟩, hesc]

/-- A group begun doomed that a message ends, the message's group not doomed, has escaped. -/
theorem kwon_of_msg (hr : KRole fam E e s st) (hb : st.dm) {x : List UInt8} {p' : KP Bool}
    {q : Prop} (hf : Feed (wordIn E) (fam.G s) st.h st.p st.b x none h' p' (some q))
    (hq : ¬ q) : KWon fam E := by
  refine kwon_of hr hb ?_ ?_
  · rintro ⟨x'', d'', h'', k'', -, hf''⟩
    have := hf''.input_eq rfl rfl hf
    subst this
    have := (hf''.det hf).2.2
    cases this
  · rcases hf.kesc_01 fam.ε (fam.B s) rfl rfl with h0 | h1
    · exact absurd (Feed.doomed fam.ε_lt hf (by rw [h0]; exact fam.ε_nonneg)
        (fun q' hq' => by cases hq') q rfl) hq
    · exact h1

/-- **Along a run**, some group has escaped, or the group the run is in began doomed. -/
theorem krole_inv (hr : KRole fam E e s st) : KWon fam E ∨ st.dm := by
  induction hr with
  | @seed s x d h' k g' hm hf =>
    right
    cases g' with
    | none => exact trivial
    | some q => exact Feed.doomed fam.ε_lt hf (fam.root s) (fun q' hq' => by cases hq') q rfl
  | @step e' s st x d h' k g' hr' hm hf ih =>
    rcases ih with won | hb
    · exact Or.inl won
    cases g' with
    | none => exact Or.inr hb
    | some q =>
      by_cases hq : q
      · exact Or.inr hq
      · exact Or.inl (kwon_of_msg hr' hb hf hq)

/-- **A log in which a session's run accepts on a bad history has potential one.** -/
theorem one_le_ktotal (hE : NoAcc E) (h : KAccepts fam E) : 1 ≤ ktotal fam E := by
  classical
  obtain ⟨s, e, st, x, h', g', hr, hf, hB⟩ := h
  refine KWon.total hE ?_
  rcases krole_inv hr with won | hb
  · exact won
  have hret : kesc fam.ε (fam.B s) h' (.ret true) Buf.empty = 1 := by
    simp only [kesc]
    rw [ite_eq_left hB]
  cases g' with
  | none =>
    refine kwon_of hr hb ?_ ?_
    · rintro ⟨x'', d'', h'', k'', -, hf''⟩
      have := hf''.input_eq rfl rfl hf
      subst this
      have := (hf''.det hf).2.1
      cases this
    · rw [hf.kesc_eq fam.ε (fam.B s) rfl rfl]
      exact hret
  | some q =>
    by_cases hq : q
    · have := Feed.kesc_le hf (fun q' hq' => by cases hq') q rfl hq
      rw [hret] at this
      exact absurd this (not_le.mpr fam.ε_lt)
    · exact kwon_of_msg hr hb hf hq

/-! ## The bound -/

/-- The mean rise of the potential at a hash, on a log of size at most `N`. -/
noncomputable def kfsDelta (ε : ℚ) (N : ℕ) : ℚ := ε + 4 * N / 256 ^ 30

theorem kfsDelta_nonneg {ε : ℚ} (hε : 0 ≤ ε) (N : ℕ) : 0 ≤ kfsDelta ε N := by
  unfold kfsDelta
  positivity

theorem ne_of_lookup_none {x : List UInt8} :
    ∀ {E : HLog}, List.lookup x E = none → ∀ e ∈ E, e.1 ≠ x
  | [], _, _, h => absurd h List.not_mem_nil
  | (a, b) :: E, h, e, he => by
    rw [List.lookup_cons] at h
    split at h
    · cases h
    · next hne =>
      rcases List.mem_cons.mp he with rfl | he
      · have : ¬ x = a := by simpa using hne
        exact fun heq => this heq.symm
      · exact ne_of_lookup_none h e he

/-- The potential at a fresh hash that keeps the log's size at most `N`. -/
theorem kpot_step (fam : KFamily S) {N : ℕ} (E : HLog) (x : List UInt8)
    (hsize : x.length + 1 + logSize E ≤ N) (hlook : List.lookup x E = none) :
    Ex (uniformBytes 32) (fun d => kpot fam ((x, d) :: E)) ≤ kpot fam E + kfsDelta fam.ε N := by
  refine le_trans (kex_step fam E x (ne_of_lookup_none hlook)) ?_
  have h1 : (logSize ((x, []) :: E) : ℚ) ≤ N := by
    rw [logSize_cons]
    exact_mod_cast hsize
  have h2 : 4 * (logSize ((x, []) :: E) : ℚ) / 256 ^ 30 ≤ 4 * N / 256 ^ 30 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold kfsDelta
  linarith

/-- A log in which, unless it has an accident, a session's run accepts on a bad history has
potential one. -/
theorem one_le_kpot (h : NoAcc E → KAccepts fam E) : 1 ≤ kpot fam E := by
  classical
  by_cases hE : NoAcc E
  · unfold kpot
    rw [ite_eq_left hE]
    exact le_min (le_refl _) (one_le_ktotal hE (h hE))
  · unfold kpot
    rw [ite_eq_right hE]

/-- **The random-oracle bound**: a game against the lazily sampled oracle ends in a log of size
at most `N` in which, unless it has an accident, a session's run accepts on a bad history, with
probability at most `N` times the escape bound and an accident's probability. -/
theorem kfs_bound (fam : KFamily S) (N : ℕ) {α : Type} (game : HComp α) (bad : α → Prop)
    (hbad : ∀ a E, HRuns game [] a E → bad a → logSize E ≤ N ∧ (NoAcc E → KAccepts fam E)) :
    Pr (hrun game) bad ≤ N * kfsDelta fam.ε N :=
  pr_le_of_hpotential (kpot fam) (kpot_nonneg fam) (kpot_nil fam) N _
    (kfsDelta_nonneg fam.ε_nonneg N) (fun E x hs hl => kpot_step fam E x hs hl) game bad
    fun a E hrun hb => ⟨(hbad a E hrun hb).1, one_le_kpot (hbad a E hrun hb).2⟩

/-! ## The roots of a proof, after the adversary

The adversary ends with the log `E₁` and a proof that names roots. The verifier's hashes add
edges. An edge that opens a new leaf under one of those roots has a digest of the root's limbs:
a fresh digest has them with probability `256^-30`. So, but for a small probability, the roots
hold after the verifier the words they held after the adversary. -/

/-- An edge that opens a new leaf under limbs has a digest of these limbs. -/
theorem opens_cons_new (hE : NoAcc (e₀ :: E)) {root : List F} {lh idx : ℕ} {leaf : List F}
    (h : Opens (e₀ :: E) root lh idx leaf) (hn : ¬ Opens E root lh idx leaf) :
    root = encode240 e₀.2 := by
  cases h with
  | @leaf scalars D hm =>
    rcases List.mem_cons.mp hm with heq | hm
    · rw [← heq]
    · exact absurd (.leaf hm) hn
  | @left cur sib l r D lh idx leaf ho hi hl hr hm =>
    rcases List.mem_cons.mp hm with heq | hm
    · rw [← heq]
    · exact absurd (.left (opens_cons hE ho
        ⟨_, hm, Or.inr ⟨l, hl, List.infix_append' [1] l r⟩⟩) hi hl hr hm) hn
  | @right cur sib l r D lh idx leaf ho hi hl hr hm =>
    rcases List.mem_cons.mp hm with heq | hm
    · rw [← heq]
    · exact absurd (.right (opens_cons hE ho
        ⟨_, hm, Or.inr ⟨r, hr, ⟨1 :: l, [], by simp⟩⟩⟩) hi hl hr hm) hn

/-- A root of `L` opens in `E` a leaf that it does not open in `E₁`. -/
def KMoved (L : List (List F)) (E₁ E : HLog) : Prop :=
  ∃ r ∈ L, ∃ lh idx leaf, Opens E r lh idx leaf ∧ ¬ Opens E₁ r lh idx leaf

/-- The potential of the roots: one once a root has moved, in a log without accident. -/
noncomputable def kmoved (L : List (List F)) (E₁ E : HLog) : ℚ :=
  open Classical in if NoAcc E ∧ KMoved L E₁ E then 1 else 0

variable {L : List (List F)} {E₁ : HLog}

theorem kmoved_nonneg (L : List (List F)) (E₁ E : HLog) : 0 ≤ kmoved L E₁ E := by
  unfold kmoved
  split <;> norm_num

theorem kmoved_self (L : List (List F)) (E : HLog) : kmoved L E E = 0 := by
  unfold kmoved
  refine ite_eq_right fun h => ?_
  obtain ⟨-, r, -, lh, idx, leaf, hp, hn⟩ := h
  exact hn hp

theorem KMoved.cons (hE : NoAcc (e₀ :: E)) (h : KMoved L E₁ (e₀ :: E)) :
    KMoved L E₁ E ∨ encode240 e₀.2 ∈ L := by
  obtain ⟨r, hr, lh, idx, leaf, hp, hn⟩ := h
  by_cases hp' : Opens E r lh idx leaf
  · exact Or.inl ⟨r, hr, lh, idx, leaf, hp', hn⟩
  · exact Or.inr (opens_cons_new hE hp hp' ▸ hr)

theorem kmoved_cons_le (L : List (List F)) (E₁ E : HLog) (x d : List UInt8) :
    kmoved L E₁ ((x, d) :: E)
      ≤ (if encode240 d ∈ L then (1 : ℚ) else 0) + kmoved L E₁ E := by
  classical
  unfold kmoved
  by_cases h : NoAcc ((x, d) :: E) ∧ KMoved L E₁ ((x, d) :: E)
  · rw [ite_eq_left h]
    rcases KMoved.cons h.1 h.2 with hm | hm
    · rw [ite_eq_left (⟨h.1.tail, hm⟩ : NoAcc E ∧ KMoved L E₁ E)]
      split <;> norm_num
    · rw [ite_eq_left hm]
      split <;> norm_num
  · rw [ite_eq_right h]
    split <;> split <;> norm_num

/-- A fresh digest has the limbs of one of `L` with probability at most `|L| / 256^30`. -/
theorem ex_makes_root (L : List (List F)) :
    Ex (uniformBytes 32) (fun d => if encode240 d ∈ L then (1 : ℚ) else 0)
      ≤ L.length / 256 ^ 30 := by
  rw [ex_digest, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_right (sum_mem_le L) (show (0 : ℚ) ≤ 256 ^ 30 by positivity)
  have e : (256 : ℚ) ^ 32 = 256 ^ 2 * 256 ^ 30 := by norm_num
  rw [e, ← mul_assoc]
  exact h

/-- A fresh hash moves a root with probability at most `|L| / 256^30`. -/
theorem kex_moved (L : List (List F)) (E₁ E : HLog) (x : List UInt8) :
    Ex (uniformBytes 32) (fun d => kmoved L E₁ ((x, d) :: E))
      ≤ kmoved L E₁ E + L.length / 256 ^ 30 := by
  refine le_trans (ex_mono _ fun d => kmoved_cons_le L E₁ E x d) ?_
  rw [ex_add_const]
  linarith [ex_makes_root L]

/-- **The random-oracle bound, the verifier after the adversary.** The game runs `A`, which
names at most `T` roots, then `V`. It ends in a log of size at most `N` in which, unless it has
an accident or a root holds another word than after `A`, a session's run accepts on a bad
history, with probability at most `N` times the escape bound, an accident's probability and the
probability that a fresh digest has a root's limbs. -/
theorem kfs_bound_two (fam : KFamily S) (N T : ℕ) {α β : Type} (A : HComp β)
    (V : β → HComp α) (L : β → List (List F)) (hL : ∀ b, (L b).length ≤ T) (bad : α → Prop)
    (hbad : ∀ b E₁ a E, HRuns A [] b E₁ → HRuns (V b) E₁ a E → bad a →
      logSize E ≤ N ∧ (NoAcc E → ¬ KMoved (L b) E₁ E → KAccepts fam E)) :
    Pr (hrun (A >>= V)) bad ≤ N * (kfsDelta fam.ε N + T / 256 ^ 30) := by
  have hT : (0 : ℚ) ≤ T / 256 ^ 30 := by positivity
  refine pr_two_phase_h (kpot fam) (kpot_nonneg fam) (kpot_nil fam) N _ _
    (kfsDelta_nonneg fam.ε_nonneg N) hT (fun E x hs hl => kpot_step fam E x hs hl)
    (fun b E₁ E => kmoved (L b) E₁ E) (fun b E₁ E => kmoved_nonneg (L b) E₁ E)
    (fun b E₁ => kmoved_self (L b) E₁) ?_ A V bad ?_
  · intro b E₁ E x _ _
    refine le_trans (kex_moved (L b) E₁ E x) ?_
    have hLq : ((L b).length : ℚ) ≤ T := Nat.cast_le.mpr (hL b)
    have : ((L b).length : ℚ) / 256 ^ 30 ≤ T / 256 ^ 30 :=
      div_le_div_of_nonneg_right hLq (by positivity)
    linarith
  · intro b E₁ a E hrun₁ hrun hb
    obtain ⟨hlen, hacc⟩ := hbad b E₁ a E hrun₁ hrun hb
    refine ⟨hlen, ?_⟩
    classical
    by_cases hm : NoAcc E ∧ KMoved (L b) E₁ E
    · have h1 : kmoved (L b) E₁ E = 1 := by unfold kmoved; rw [ite_eq_left hm]
      linarith [kpot_nonneg fam E]
    · have h1 := one_le_kpot (fam := fam) (E := E) fun hE => hacc hE fun hmv => hm ⟨hE, hmv⟩
      linarith [kmoved_nonneg (L b) E₁ E]

end LeanVM.Terminal
