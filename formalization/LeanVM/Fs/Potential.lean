module

public import LeanVM.Fs.Role

@[expose] public section

/-!
# The potential of a log

Each group of challenges of a run in the log, begun doomed, weighs its escape probability, the
rates already in the log fixed and the others averaged (`weight`, at the last edge of the group
that the log holds). The potential `Ψ` of a log is the sum of these, at most one, and one if the
log has an accident.

* A fresh `π x` raises it in the mean by at most the escape bound, an accident's probability and
  the bias of a fresh state (`ex_fwd`): the edge ends a move of the prover (a new group, at most
  `ε`), or goes on in a group (its weight moves to the new edge, the same in the mean), or is in
  no run.
* A fresh `π⁻¹ y` raises it by at most an accident's probability (`ex_inv`): the edge is in no
  run.
* A log in which a session's run accepts on a bad history has potential one (`one_le_total`):
  some group of the run begins doomed and ends by an escape.

So a run that accepts on a bad history has probability at most `N` times these (`fs_bound`).

When the game is an adversary and then a verifier, the roots the adversary's proof names hold
after the verifier the words they held after the adversary, but for the probability that a fresh
state makes one of them (`Moved`, `fs_bound_two`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier

/-! ## Escape probabilities are probabilities -/

theorem card_rate_pos : (0 : ℚ) < (Fintype.card Rate : ℚ) := Nat.cast_pos.mpr Fintype.card_pos

theorem escNew_bounds_of {f : Rate → ℚ} (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    0 ≤ (∑ r, f r) / (Fintype.card Rate : ℚ) ∧ (∑ r, f r) / (Fintype.card Rate : ℚ) ≤ 1 := by
  have hc := card_rate_pos
  refine ⟨div_nonneg (Finset.sum_nonneg fun r _ => (hf r).1) hc.le, ?_⟩
  rw [div_le_one hc]
  calc ∑ r, f r ≤ ∑ _r : Rate, (1 : ℚ) := Finset.sum_le_sum fun r _ => (hf r).2
    _ = Fintype.card Rate := by simp

theorem esc_bounds (ε : ℚ) (B : List Ev → Prop) (h : List Ev) (p : VP Bool) (v : View) :
    0 ≤ esc ε B h p v ∧ esc ε B h p v ≤ 1 := by
  induction p generalizing h v with
  | ret a =>
    cases a with
    | false => simp [esc]
    | true => simp only [esc]; split <;> norm_num
  | fail => simp [esc]
  | absorb c k ih => simp only [esc]; exact escNew_bounds_of fun r => ih _ _
  | sample k ih =>
    simp only [esc]
    split
    · exact ih _ _ _
    · norm_num
  | peek k ih => simp only [esc]; exact ih _ _ _
  | read n k ih =>
    cases n with
    | zero => simp only [esc]; exact ih _ _ _
    | succ n => simp only [esc]; split <;> norm_num
  | commit k ih => simp only [esc]; split <;> norm_num
  | opening root lh i pre k ih =>
    simp only [esc]
    split
    · split
      · exact ih _ _ _
      · norm_num
    · norm_num
  | consumed k ih => simp only [esc]; exact ih _ _

theorem escNew_bounds (ε : ℚ) (B : List Ev → Prop) (h : List Ev) (p : VP Bool) :
    0 ≤ escNew ε B h p ∧ escNew ε B h p ≤ 1 :=
  escNew_bounds_of fun _ => esc_bounds ε B h p _

theorem esc_absorb (ε : ℚ) (B : List Ev → Prop) (h : List Ev) (c : List F) (k : VP Bool)
    (v : View) : esc ε B h (.absorb c k) v = escNew ε B h k := by
  simp only [esc, escNew]

/-! ## The potential -/

variable {S : Type}

/-- The group of the state goes on in the log: the program's next `absorb` is an edge. -/
def Succ (E : Edges) (e : Edge) (st : MState) : Prop :=
  ∃ c k, (settle st.h st.p st.v).2.1 = .absorb c k ∧ ∃ e' ∈ E, e'.1.toList = capY e ++ pad8 c

/-- **The weight of a role**: at the last edge of a group begun doomed, the escape probability of
the rest of the group. -/
noncomputable def weight (fam : Family S) (E : Edges) (e : Edge) (s : S) (st : MState) : ℚ :=
  open Classical in
  if st.got = [] ∧ st.dm ∧ ¬ Succ E e st then
    esc fam.ε (fam.B s) st.h st.p st.v
  else 0

/-- The weight of an edge: that of its role. -/
noncomputable def term (fam : Family S) (E : Edges) (e : Edge) : ℚ :=
  open Classical in
  if h : ∃ p : S × MState, Role fam E e p.1 p.2 then weight fam E e h.choose.1 h.choose.2 else 0

/-- The weights of a log. -/
noncomputable def total (fam : Family S) (E : Edges) : ℚ := (E.map (term fam E)).sum

/-- **The potential of a log.** -/
noncomputable def Ψ (fam : Family S) (E : Edges) : ℚ :=
  open Classical in if NoFail E then min 1 (total fam E) else 1

variable {fam : Family S} {E : Edges} {e e₀ : Edge} {s : S} {st st' : MState}

theorem weight_nonneg (fam : Family S) (E : Edges) (e : Edge) (s : S) (st : MState) :
    0 ≤ weight fam E e s st := by
  unfold weight
  split
  · exact (esc_bounds _ _ _ _ _).1
  · exact le_refl _

theorem term_nonneg (fam : Family S) (E : Edges) (e : Edge) : 0 ≤ term fam E e := by
  unfold term
  split
  · exact weight_nonneg _ _ _ _ _
  · exact le_refl _

theorem total_nonneg (fam : Family S) (E : Edges) : 0 ≤ total fam E :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact term_nonneg fam E e

theorem Ψ_nonneg (fam : Family S) (E : Edges) : 0 ≤ Ψ fam E := by
  unfold Ψ
  split
  · exact le_min zero_le_one (total_nonneg fam E)
  · exact zero_le_one

theorem Ψ_le_one (fam : Family S) (E : Edges) : Ψ fam E ≤ 1 := by
  unfold Ψ
  split
  · exact min_le_left _ _
  · exact le_refl _

theorem Ψ_nil (fam : Family S) : Ψ fam [] = 0 := by
  simp [Ψ, NoFail, total]

theorem term_eq (hE : NoFail E) (h : Role fam E e s st) : term fam E e = weight fam E e s st := by
  have hex : ∃ p : S × MState, Role fam E e p.1 p.2 := ⟨(s, st), h⟩
  obtain ⟨h1, h2⟩ := role_unique' hE hex.choose_spec h
  unfold term
  rw [dite_eq_left hex, h1, h2]

theorem single_le_total (he : e ∈ E) : term fam E e ≤ total fam E :=
  List.single_le_sum (fun x hx => by
    obtain ⟨e', _, rfl⟩ := List.mem_map.mp hx
    exact term_nonneg fam E e') _ (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem Succ.cons (h : Succ E e st) : Succ (e₀ :: E) e st := by
  obtain ⟨c, k, hc, e', he', hx⟩ := h
  exact ⟨c, k, hc, e', List.mem_cons_of_mem _ he', hx⟩

theorem weight_cons_le (fam : Family S) (E : Edges) (e₀ e : Edge) (s : S) (st : MState) :
    weight fam (e₀ :: E) e s st ≤ weight fam E e s st := by
  unfold weight
  split
  · next hc => rw [ite_eq_left ⟨hc.1, hc.2.1, fun hs => hc.2.2 hs.cons⟩]
  · split
    · exact (esc_bounds _ _ _ _ _).1
    · exact le_refl _

/-- A later edge does not raise the weight of an edge. -/
theorem term_cons_le (hE : NoFail (e₀ :: E)) (hne : e ≠ e₀) :
    term fam (e₀ :: E) e ≤ term fam E e := by
  by_cases hex : ∃ p : S × MState, Role fam E e p.1 p.2
  · obtain ⟨⟨s, st⟩, hr⟩ := hex
    rw [term_eq hE (hr.cons hE), term_eq hE.2.2 hr]
    exact weight_cons_le _ _ _ _ _ _
  · have hex' : ¬ ∃ p : S × MState, Role fam (e₀ :: E) e p.1 p.2 := by
      rintro ⟨⟨s, st⟩, hr⟩
      rcases role_cons hE hr with hr | ⟨heq, -⟩
      · exact hex ⟨(s, st), hr⟩
      · exact hne heq
    unfold term
    rw [dite_eq_right hex, dite_eq_right hex']

theorem ne_of_dom {x y : PoseidonState} (he : e ∈ E) (hx : x ∉ E.map Prod.fst) : e ≠ (x, y) := by
  rintro rfl
  exact hx (List.mem_map.mpr ⟨_, he, rfl⟩)

theorem old_sum_le {x y : PoseidonState} (hE : NoFail ((x, y) :: E)) (hx : x ∉ E.map Prod.fst) :
    (E.map (term fam ((x, y) :: E))).sum ≤ total fam E :=
  List.sum_le_sum fun _ he => term_cons_le hE (ne_of_dom he hx)

theorem sum_map_le_sub {α : Type} (l : List α) (f f' : α → ℚ) (hle : ∀ a ∈ l, f' a ≤ f a)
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

theorem Role.start_settle (hr : Role fam E e s st) {h : List Ev} {p : VP Bool} {v : View}
    (heq : settle st.h st.p st.v = (h, p, v)) (hp : p ≠ .fail) :
    Start (fam.prog s) ⟨h, p, v⟩ := by
  obtain ⟨r, hr⟩ := hr.reach
  have := reach_settle _ _ _ hr
  rw [heq] at this
  exact ⟨r, this.resolve_left hp⟩

/-- A state in a `read` has not run to another operation. -/
theorem Role.got_nil (hr : Role fam E e s st) {h : List Ev} {p : VP Bool} {v : View}
    (heq : settle st.h st.p st.v = (h, p, v)) (hp : ∀ n k, p ≠ .read (n + 1) k) : st.got = [] := by
  rcases hr.got with h | ⟨n, k, hrd⟩
  · exact h
  · rw [hrd] at heq
    simp only [settle, Prod.mk.injEq] at heq
    exact absurd heq.2.1.symm (hp n k)

theorem chunk_length {x : PoseidonState} {a chunk : List F} (h : x.toList = a ++ chunk)
    (ha : a.length = 8) : chunk.length = 8 := by
  have := congrArg List.length h
  simp only [Vector.length_toList, List.length_append] at this
  omega

/-! ## A fresh `π x` -/

/-- **A point with a role to take**: the weight the other edges lose (`drop`) and the escape bound
cover the new edge's mean weight. -/
theorem vacant_bound (hE : NoFail E) {x : PoseidonState} (hx : x ∉ E.map Prod.fst)
    (hv : Vacant fam E x s st') :
    ∃ drop : ℚ, 0 ≤ drop ∧ drop ≤ total fam E ∧
      (∀ y, NoFail ((x, y) :: E) → (E.map (term fam ((x, y) :: E))).sum ≤ total fam E - drop) ∧
      (open Classical in if st'.got = [] ∧ st'.dm then
        escNew fam.ε (fam.B s) st'.h st'.p else 0) ≤ drop + fam.ε := by
  classical
  have hzero : ∀ A : ℚ, A ≤ fam.ε → ∃ drop : ℚ, 0 ≤ drop ∧ drop ≤ total fam E ∧
      (∀ y, NoFail ((x, y) :: E) → (E.map (term fam ((x, y) :: E))).sum ≤ total fam E - drop) ∧
      A ≤ drop + fam.ε :=
    fun A hA => ⟨0, le_refl _, total_nonneg fam E,
      fun y hy => by rw [sub_zero]; exact old_sum_le hy hx, by linarith⟩
  rcases hv with ⟨hpre, rfl⟩ | ⟨e', st, chunk, hr, hxe, hadv⟩
  · refine hzero _ ?_
    split
    · exact fam.root s
    · exact fam.ε_nonneg
  · have hc : chunk.length = 8 := chunk_length hxe (capOf_length _)
    unfold advance at hadv
    split at hadv
    · next h c k v heq =>
      split at hadv
      · next hpad =>
        cases hadv
        have hgot : st.got = [] := hr.got_nil heq (by simp)
        have hns : ¬ Succ E e' st := by
          rintro ⟨c', k', hc', e'', he'', hx''⟩
          rw [heq] at hc'
          cases hc'
          apply hx
          have : e''.1 = x := Vector.toList_inj.mp (by rw [hx'', hxe, hpad])
          exact List.mem_map.mpr ⟨e'', he'', this⟩
        have hesc : esc fam.ε (fam.B s) st.h st.p st.v = escNew fam.ε (fam.B s) h k := by
          rw [esc_settle, heq]; exact esc_absorb _ _ _ _ _ _
        refine ⟨term fam E e', term_nonneg _ _ _, single_le_total hr.mem, fun y hy => ?_, ?_⟩
        · refine sum_map_le_sub E _ _ (fun a ha => term_cons_le hy (ne_of_dom ha hx)) e' hr.mem ?_
          rw [term_eq hy (hr.cons hy)]
          have hS : Succ ((x, y) :: E) e' st :=
            ⟨c, k, by rw [heq], (x, y), List.mem_cons_self, by rw [hxe, hpad]⟩
          unfold weight
          rw [ite_eq_right fun hc => hc.2.2 hS]
        · rw [term_eq hE hr]
          unfold weight
          split
          · next hD =>
            rw [ite_eq_left ⟨hgot, hD.2, hns⟩, hesc]
            linarith [fam.ε_nonneg]
          · split
            · linarith [fam.ε_nonneg, (esc_bounds fam.ε (fam.B s) st.h st.p st.v).1]
            · linarith [fam.ε_nonneg]
      · cases hadv
    · next h n k v heq =>
      split at hadv
      · cases hadv
        refine hzero _ ?_
        have hne : st.got ++ chunk ≠ [] := by
          intro h0
          have := congrArg List.length h0
          simp [hc] at this
        split
        · next hD => exact absurd hD.1 hne
        · exact fam.ε_nonneg
      · next hlt =>
        split at hadv
        · cases hadv
          refine hzero _ ?_
          split
          · next hD => exact hD.2
          · exact fam.ε_nonneg
        · cases hadv
    · cases hadv
      refine hzero _ ?_
      split
      · next hD => exact hD.2
      · exact fam.ε_nonneg
    · cases hadv

/-- The newest edge has no weight when its point had no role to take. -/
theorem term_new_none {x y : PoseidonState} (hE : NoFail ((x, y) :: E))
    (hx : x ∉ E.map Prod.fst) (hv : ¬ ∃ s st', Vacant fam E x s st') :
    term fam ((x, y) :: E) (x, y) = 0 := by
  have hex : ¬ ∃ p : S × MState, Role fam ((x, y) :: E) (x, y) p.1 p.2 := by
    rintro ⟨⟨s, st⟩, hr⟩
    rcases role_cons hE hr with hr | ⟨-, -, -, st', hvac, -⟩
    · exact hx (List.mem_map.mpr ⟨_, hr.mem, rfl⟩)
    · exact hv ⟨s, st', hvac⟩
  unfold term
  rw [dite_eq_right hex]

/-- **What a fresh `π x` does to the weights**: the other edges lose `drop`, and the new edge
weighs `G` of its rate, of mean `A`, at most `drop` and the escape bound. -/
theorem fwd_shape (fam : Family S) (hE : NoFail E) {x : PoseidonState}
    (hx : x ∉ E.map Prod.fst) :
    ∃ (drop A : ℚ) (G : List F → ℚ), 0 ≤ drop ∧ drop ≤ total fam E ∧ (∀ r, 0 ≤ G r) ∧ 0 ≤ A ∧
      A ≤ 1 ∧ A ≤ drop + fam.ε ∧ (∑ r : Half, G (List.ofFn r)) = (Fintype.card Rate : ℚ) * A ∧
      ∀ y, FwdOK E (x, y) → total fam ((x, y) :: E) ≤ total fam E - drop + G (rateOf y) := by
  classical
  by_cases hv : ∃ s st', Vacant fam E x s st'
  · obtain ⟨s, st', hv⟩ := hv
    obtain ⟨drop, hd0, hdle, hsum, hesc⟩ := vacant_bound hE hx hv
    refine ⟨drop,
      (if st'.got = [] ∧ st'.dm then escNew fam.ε (fam.B s) st'.h st'.p else 0),
      fun r => if st'.got = [] ∧ st'.dm then
        esc fam.ε (fam.B s) st'.h st'.p (View.permuted r) else 0,
      hd0, hdle, fun r => ?_, ?_, ?_, hesc, ?_, fun y hf => ?_⟩
    · split
      · exact (esc_bounds _ _ _ _ _).1
      · exact le_refl _
    · split
      · exact (escNew_bounds _ _ _ _).1
      · exact le_refl _
    · split
      · exact (escNew_bounds _ _ _ _).2
      · exact zero_le_one
    · have hc := card_rate_pos.ne'
      split
      · unfold escNew
        field_simp
      · simp
    · have hy : NoFail ((x, y) :: E) := ⟨Or.inl hf, hx, hE⟩
      have h1 := hsum y hy
      have h2 : term fam ((x, y) :: E) (x, y) ≤
          if st'.got = [] ∧ st'.dm then
            esc fam.ε (fam.B s) st'.h st'.p (View.permuted (rateOf y)) else 0 := by
        rw [term_eq hy (hv.role hy)]
        unfold weight
        split
        · next hc =>
          rw [land_got, land_dm] at hc
          rw [ite_eq_left ⟨hc.1, hc.2.1⟩, land_h, land_p, land_v _ _ hc.1]
          exact le_refl _
        · split
          · exact (esc_bounds _ _ _ _ _).1
          · exact le_refl _
      simp only [total, List.map_cons, List.sum_cons] at h1 ⊢
      linarith
  · refine ⟨0, 0, fun _ => 0, le_refl _, total_nonneg _ _, fun _ => le_refl _, le_refl _,
      zero_le_one, by linarith [fam.ε_nonneg], by simp, fun y hf => ?_⟩
    have hy : NoFail ((x, y) :: E) := ⟨Or.inl hf, hx, hE⟩
    have h0 : term fam ((x, y) :: E) (x, y) = 0 := term_new_none hy hx hv
    have h1 := old_sum_le (fam := fam) hy hx
    simp only [total, List.map_cons, List.sum_cons, h0] at h1 ⊢
    linarith

theorem stateCount_cast : (stateCount : ℚ) = (P : ℚ) ^ 16 := by
  rw [stateCount, Nat.cast_pow]

theorem failF_nonneg {n : ℕ} (hn : n < stateCount) : 0 ≤ failF n := by
  have : (n : ℚ) < stateCount := Nat.cast_lt.mpr hn
  exact div_nonneg (by positivity) (by linarith)

theorem failI_nonneg {n : ℕ} (hn : n < stateCount) : 0 ≤ failI n := by
  have : (n : ℚ) < stateCount := Nat.cast_lt.mpr hn
  exact div_nonneg (by positivity) (by linarith)

/-- **A fresh `π x` raises the potential, in the mean, by at most** the escape bound, an
accident's probability and the bias of a fresh state. -/
theorem ex_fwd (fam : Family S) (hN : E.length < stateCount) {x : PoseidonState}
    (hx : x ∉ E.map Prod.fst) :
    Ex (freshState (E.map Prod.snd)) (fun y => Ψ fam ((x, y) :: E)) ≤
      Ψ fam E + (fam.ε + failF E.length + E.length / ((stateCount : ℚ) - E.length)) := by
  classical
  have hM : (0 : ℚ) < (stateCount : ℚ) - E.length := by
    have : (E.length : ℚ) < stateCount := Nat.cast_lt.mpr hN
    linarith
  have hfail0 := failF_nonneg hN
  have hη : 0 ≤ (E.length : ℚ) / ((stateCount : ℚ) - E.length) :=
    div_nonneg (Nat.cast_nonneg _) hM.le
  have hbig : Ex (freshState (E.map Prod.snd)) (fun y => Ψ fam ((x, y) :: E)) ≤ 1 :=
    ex_le_const _ fun y => Ψ_le_one fam _
  have hε := fam.ε_nonneg
  by_cases hE : NoFail E
  swap
  · have : Ψ fam E = 1 := by unfold Ψ; rw [ite_eq_right hE]
    rw [this]; linarith
  by_cases h1 : 1 ≤ total fam E
  · have : Ψ fam E = 1 := by unfold Ψ; rw [ite_eq_left hE, min_eq_left h1]
    rw [this]; linarith
  have hΨ : Ψ fam E = total fam E := by
    unfold Ψ; rw [ite_eq_left hE, min_eq_right (le_of_not_ge h1)]
  obtain ⟨drop, A, G, hd0, hdle, hG0, hA0, hA1, hAle, hGsum, hpt⟩ := fwd_shape fam hE hx
  have hpoint : ∀ y, Ψ fam ((x, y) :: E) ≤
      (if FwdOK E (x, y) then (0 : ℚ) else 1) + (G (rateOf y) + (total fam E - drop)) := by
    intro y
    by_cases hf : FwdOK E (x, y)
    · rw [ite_eq_left hf]
      have hy : NoFail ((x, y) :: E) := ⟨Or.inl hf, hx, hE⟩
      have := hpt y hf
      unfold Ψ
      rw [ite_eq_left hy]
      linarith [min_le_right (1 : ℚ) (total fam ((x, y) :: E))]
    · rw [ite_eq_right hf]
      linarith [Ψ_le_one fam ((x, y) :: E), hG0 (rateOf y)]
  have h1 := ex_mono (freshState (E.map Prod.snd)) hpoint
  rw [ex_add, ex_add_const] at h1
  have h2 := ex_fwd_fail E hN x
  have h3 := ex_fresh_rate_le (E.map Prod.snd) (by rw [List.length_map]; exact hN) G hG0
  rw [List.length_map, hGsum] at h3
  have hcard : (P : ℚ) ^ 8 * (Fintype.card Rate : ℚ) = stateCount := by
    rw [show Fintype.card Rate = P ^ 8 from card_half, stateCount_cast, Nat.cast_pow]
    ring
  have h4 : (P : ℚ) ^ 8 * ((Fintype.card Rate : ℚ) * A) / ((stateCount : ℚ) - E.length)
      ≤ A + E.length / ((stateCount : ℚ) - E.length) := by
    rw [← mul_assoc, hcard, ← sub_nonneg]
    have : A + (E.length : ℚ) / ((stateCount : ℚ) - E.length)
        - (stateCount : ℚ) * A / ((stateCount : ℚ) - E.length)
        = ((E.length : ℚ) * (1 - A)) / ((stateCount : ℚ) - E.length) := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hM.le
  rw [hΨ]
  linarith

/-! ## A fresh `π⁻¹ y` -/

/-- **A fresh `π⁻¹ y` raises the potential, in the mean, by at most** an accident's
probability. -/
theorem ex_inv (fam : Family S) (hN : E.length < stateCount) (y : PoseidonState) :
    Ex (freshState (E.map Prod.fst)) (fun x => Ψ fam ((x, y) :: E)) ≤
      Ψ fam E + failI E.length := by
  classical
  have hpoint : ∀ x, Ψ fam ((x, y) :: E) ≤
      (if InvOK E (x, y) ∧ x ∉ E.map Prod.fst then (0 : ℚ) else 1) + Ψ fam E := by
    intro x
    by_cases hc : InvOK E (x, y) ∧ x ∉ E.map Prod.fst
    · rw [ite_eq_left hc, zero_add]
      by_cases hE : NoFail E
      · have hy : NoFail ((x, y) :: E) := ⟨Or.inr hc.1, hc.2, hE⟩
        have h0 : term fam ((x, y) :: E) (x, y) = 0 := by
          have hex : ¬ ∃ p : S × MState, Role fam ((x, y) :: E) (x, y) p.1 p.2 := by
            rintro ⟨⟨s, st⟩, hr⟩
            rcases role_cons hy hr with hr | ⟨-, hni, -⟩
            · exact hc.2 (List.mem_map.mpr ⟨_, hr.mem, rfl⟩)
            · exact hni hc.1
          unfold term
          rw [dite_eq_right hex]
        have h1 := old_sum_le (fam := fam) hy hc.2
        have h2 : total fam ((x, y) :: E) ≤ total fam E := by
          simp only [total, List.map_cons, List.sum_cons, h0] at h1 ⊢
          linarith
        unfold Ψ
        rw [ite_eq_left hy, ite_eq_left hE]
        exact min_le_min (le_refl _) h2
      · have hy : ¬ NoFail ((x, y) :: E) := fun h => hE h.2.2
        unfold Ψ
        rw [ite_eq_right hy, ite_eq_right hE]
    · rw [ite_eq_right hc]
      linarith [Ψ_le_one fam ((x, y) :: E), Ψ_nonneg fam E]
  have h1 := ex_mono (freshState (E.map Prod.fst)) hpoint
  rw [ex_add_const] at h1
  have h2 := ex_inv_fail E hN y
  linarith

/-! ## An accepting run -/

/-- **A session's run accepts in the log, on a bad history.** -/
def Accepts (fam : Family S) (E : Edges) : Prop :=
  ∃ s e st, Role fam E e s st ∧ (settle st.h st.p st.v).2.1 = .ret true ∧
    fam.B s (settle st.h st.p st.v).1

/-- Some role of the log has weight one. -/
def Won (fam : Family S) (E : Edges) : Prop :=
  ∃ e s st, Role fam E e s st ∧ weight fam E e s st = 1

theorem Won.total (hE : NoFail E) (h : Won fam E) : 1 ≤ total fam E := by
  obtain ⟨e, s, st, hr, hw⟩ := h
  rw [← hw, ← term_eq hE hr]
  exact single_le_total hr.mem

/-- A role at the end of a group begun doomed, the group ended by an escape, has weight one. -/
theorem won_of (hr : Role fam E e s st) (hgot : st.got = []) (hb : st.dm)
    (hns : ¬ Succ E e st) (hesc : esc fam.ε (fam.B s) st.h st.p st.v = 1) : Won fam E := by
  refine ⟨e, s, st, hr, ?_⟩
  unfold weight
  rw [ite_eq_left ⟨hgot, hb, hns⟩, hesc]

/-- **Along a run**, some group has escaped, or the group the run is in began doomed and the
move being read is doomed. -/
theorem role_inv (hr : Role fam E e s st) :
    Won fam E ∨ (st.dm ∧ (st.got ≠ [] → ∀ v, esc fam.ε (fam.B s) st.h st.p v = 0)) := by
  classical
  induction hr with
  | seed hch =>
    right
    rw [land_dm, land_got]
    exact ⟨trivial, fun h => absurd rfl h⟩
  | @step e' e s st st' chunk hr' hmem hx hadv ih =>
    rcases ih with won | ⟨hb, hg⟩
    · exact Or.inl won
    have hc : chunk.length = 8 := chunk_length hx (capOf_length _)
    rw [land_dm, land_got, land_h, land_p]
    -- at a move of the prover, the group before it has escaped or the move is doomed
    have key : ∀ {h : List Ev} {p : VP Bool} {v : View}, settle st.h st.p st.v = (h, p, v) →
        (∀ c k, p ≠ .absorb c k) →
        (esc fam.ε (fam.B s) h p v = 0 ∨ esc fam.ε (fam.B s) h p v = 1) →
        Won fam E ∨ esc fam.ε (fam.B s) h p v = 0 := by
      intro h p v heq hna h01
      rcases h01 with h0 | h1
      · exact Or.inr h0
      by_cases hgot : st.got = []
      · left
        refine won_of hr' hgot hb ?_ ?_
        · rintro ⟨c, k, hck, -⟩
          rw [heq] at hck
          exact hna c k hck
        · rw [esc_settle, heq]
          exact h1
      · right
        have h0 := hg hgot st.v
        rw [esc_settle, heq] at h0
        exact h0
    unfold advance at hadv
    split at hadv
    · split at hadv
      · cases hadv
        exact Or.inr ⟨hb, fun h => absurd rfl h⟩
      · cases hadv
    · next h n k v heq =>
      have h01 : esc fam.ε (fam.B s) h (.read (n + 1) k) v = 0 ∨
          esc fam.ε (fam.B s) h (.read (n + 1) k) v = 1 := by
        rw [esc_read]
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases key heq (by simp) h01 with won | h0
      · exact Or.inl won
      split at hadv
      · cases hadv
        refine Or.inr ⟨hb, fun _ v' => ?_⟩
        rw [esc_read] at h0 ⊢
        exact h0
      · next hlt =>
        split at hadv
        · cases hadv
          refine Or.inr ⟨?_, fun h => absurd rfl h⟩
          rw [esc_read] at h0
          split at h0
          · next hall =>
            refine hall _ ?_
            rw [List.length_take]
            have := le_padded (n + 1)
            omega
          · exact absurd h0 one_ne_zero
        · cases hadv
    · next h k v heq =>
      have h01 : esc fam.ε (fam.B s) h (.commit k) v = 0 ∨
          esc fam.ε (fam.B s) h (.commit k) v = 1 := by
        rw [esc_commit]
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases key heq (by simp) h01 with won | h0
      · exact Or.inl won
      cases hadv
      refine Or.inr ⟨?_, fun h => absurd rfl h⟩
      rw [esc_commit] at h0
      split at h0
      · next hall => exact hall chunk _ hc
      · exact absurd h0 one_ne_zero
    · cases hadv

/-- **A log in which a session's run accepts on a bad history has potential one.** -/
theorem one_le_total (hE : NoFail E) (h : Accepts fam E) : 1 ≤ total fam E := by
  obtain ⟨s, e, st, hr, hret, hB⟩ := h
  refine Won.total hE ?_
  rcases role_inv hr with won | ⟨hb, -⟩
  · exact won
  have heq : settle st.h st.p st.v = ((settle st.h st.p st.v).1, .ret true,
      (settle st.h st.p st.v).2.2) := by
    rw [← hret]
  refine won_of hr (hr.got_nil heq (by simp)) hb ?_ ?_
  · rintro ⟨c, k, hck, -⟩
    rw [hret] at hck
    cases hck
  · rw [esc_settle, hret]
    simp only [esc]
    rw [ite_eq_left hB]

/-! ## The bound -/

/-- The mean rise of the potential at a query, on a log of at most `N` edges. -/
noncomputable def fsDelta (ε : ℚ) (N : ℕ) : ℚ :=
  ε + failF N + failI N + N / ((stateCount : ℚ) - N)

theorem div_mono {a b c d : ℚ} (hac : a ≤ c) (hc : 0 ≤ c) (hd : 0 < d) (hdb : d ≤ b) :
    a / b ≤ c / d :=
  le_trans (div_le_div_of_nonneg_right hac (le_trans hd.le hdb))
    (div_le_div_of_nonneg_left hc hd hdb)

theorem not_mem_of_lookup_none {x : PoseidonState} :
    ∀ {E : Edges}, List.lookup x E = none → x ∉ E.map Prod.fst
  | [], _ => by simp
  | (a, b) :: E, h => by
    rw [List.lookup_cons] at h
    split at h
    · cases h
    · next hne =>
      have := not_mem_of_lookup_none h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨by simpa using hne, this⟩

theorem failF_mono {n N : ℕ} (hN : N < stateCount) (h : n ≤ N) : failF n ≤ failF N := by
  have hNq : (N : ℚ) < stateCount := Nat.cast_lt.mpr hN
  have hMN : (0 : ℚ) < (stateCount : ℚ) - N := by linarith
  have hq : (n : ℚ) ≤ N := Nat.cast_le.mpr h
  unfold failF
  refine div_mono ?_ (by positivity) hMN (by linarith)
  have : (0 : ℚ) ≤ (P : ℚ) ^ 8 := by positivity
  nlinarith

theorem failI_mono {n N : ℕ} (hN : N < stateCount) (h : n ≤ N) : failI n ≤ failI N := by
  have hNq : (N : ℚ) < stateCount := Nat.cast_lt.mpr hN
  have hMN : (0 : ℚ) < (stateCount : ℚ) - N := by linarith
  have hq : (n : ℚ) ≤ N := Nat.cast_le.mpr h
  unfold failI
  refine div_mono ?_ (by positivity) hMN (by linarith)
  have : (0 : ℚ) ≤ (P : ℚ) ^ 8 := by positivity
  nlinarith

theorem bias_nonneg {N : ℕ} (hN : N < stateCount) : 0 ≤ (N : ℚ) / ((stateCount : ℚ) - N) := by
  have hNq : (N : ℚ) < stateCount := Nat.cast_lt.mpr hN
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

theorem fsDelta_nonneg {ε : ℚ} (hε : 0 ≤ ε) {N : ℕ} (hN : N < stateCount) : 0 ≤ fsDelta ε N := by
  unfold fsDelta
  linarith [failF_nonneg hN, failI_nonneg hN, bias_nonneg hN]

/-- The potential at a fresh `π x`, on a log of fewer than `N` edges. -/
theorem Ψ_fwd (fam : Family S) {N : ℕ} (hN : N < stateCount) (E : Edges) (x : PoseidonState)
    (hlen : E.length < N) (hlook : List.lookup x E = none) :
    Ex (freshState (E.map Prod.snd)) (fun y => Ψ fam ((x, y) :: E))
      ≤ Ψ fam E + fsDelta fam.ε N := by
  have hNq : (N : ℚ) < stateCount := Nat.cast_lt.mpr hN
  have hMN : (0 : ℚ) < (stateCount : ℚ) - N := by linarith
  have hlenq : (E.length : ℚ) ≤ N := Nat.cast_le.mpr hlen.le
  refine le_trans (ex_fwd fam (hlen.trans hN) (not_mem_of_lookup_none hlook)) ?_
  have h2 : (E.length : ℚ) / ((stateCount : ℚ) - E.length) ≤ N / ((stateCount : ℚ) - N) :=
    div_mono hlenq (Nat.cast_nonneg _) hMN (by linarith)
  unfold fsDelta
  linarith [failF_mono hN hlen.le, failI_nonneg hN]

/-- The potential at a fresh `π⁻¹ y`, on a log of fewer than `N` edges. -/
theorem Ψ_inv (fam : Family S) {N : ℕ} (hN : N < stateCount) (E : Edges) (y : PoseidonState)
    (hlen : E.length < N) (_ : List.lookup y (E.map Prod.swap) = none) :
    Ex (freshState (E.map Prod.fst)) (fun x => Ψ fam ((x, y) :: E))
      ≤ Ψ fam E + fsDelta fam.ε N := by
  refine le_trans (ex_inv fam (hlen.trans hN) y) ?_
  unfold fsDelta
  linarith [failI_mono hN hlen.le, failF_nonneg hN, bias_nonneg hN, fam.ε_nonneg]

/-- A log in which, unless it has an accident, a session's run accepts on a bad history has
potential one. -/
theorem one_le_Ψ (h : NoFail E → Accepts fam E) : 1 ≤ Ψ fam E := by
  classical
  by_cases hE : NoFail E
  · unfold Ψ
    rw [ite_eq_left hE]
    exact le_min (le_refl _) (one_le_total hE (h hE))
  · unfold Ψ
    rw [ite_eq_right hE]

/-- **The random-permutation bound**: a game against the lazily sampled permutation ends in a log
of at most `N` edges in which, unless it has an accident, a session's run accepts on a bad
history, with probability at most `N` times the escape bound, the accidents' probabilities and
the bias of a fresh state. -/
theorem fs_bound (fam : Family S) (N : ℕ) (hN : N < stateCount) {α : Type} (game : Comp α)
    (bad : α → Prop)
    (hbad : ∀ a E, Runs game [] a E → bad a → E.length ≤ N ∧ (NoFail E → Accepts fam E)) :
    Pr (Rpm.run game) bad ≤ N * fsDelta fam.ε N :=
  pr_le_of_potential (Ψ fam) (Ψ_nonneg fam) (Ψ_nil fam) N _ (fsDelta_nonneg fam.ε_nonneg hN)
    (Ψ_fwd fam hN) (Ψ_inv fam hN) game bad fun a E hrun hb =>
      ⟨(hbad a E hrun hb).1, one_le_Ψ (hbad a E hrun hb).2⟩

/-! ## The roots of a proof, after the adversary

The adversary ends with the edges `E₁` and a proof that names roots. The verifier's calls add
edges. An edge that opens a new leaf under one of those roots makes the root: a fresh `π x` does
so on few states, a fresh `π⁻¹ y` only by an accident. So, but for a small probability, the
roots hold after the verifier the words they held after the adversary. -/

/-- A root of `L` opens in `E` a leaf that it does not open in `E₁`. -/
def Moved (L : List (List F)) (E₁ E : Edges) : Prop :=
  ∃ r ∈ L, ∃ lh idx leaf, PathIn E r lh idx leaf ∧ ¬ PathIn E₁ r lh idx leaf

/-- The potential of the roots: one once a root has moved, in a log without accident. -/
noncomputable def moved (L : List (List F)) (E₁ E : Edges) : ℚ :=
  open Classical in if NoFail E ∧ Moved L E₁ E then 1 else 0

variable {L : List (List F)} {E₁ : Edges}

theorem moved_nonneg (L : List (List F)) (E₁ E : Edges) : 0 ≤ moved L E₁ E := by
  unfold moved
  split <;> norm_num

theorem moved_self (L : List (List F)) (E : Edges) : moved L E E = 0 := by
  unfold moved
  refine ite_eq_right fun h => ?_
  obtain ⟨-, r, -, lh, idx, leaf, hp, hn⟩ := h
  exact hn hp

theorem Moved.cons (hE : NoFail (e₀ :: E)) (h : Moved L E₁ (e₀ :: E)) :
    Moved L E₁ E ∨ ((∃ r ∈ L, r = rateY e₀ ∨ r = dig e₀) ∧ ¬ InvOK E e₀) := by
  obtain ⟨r, hr, lh, idx, leaf, hp, hn⟩ := h
  by_cases hp' : PathIn E r lh idx leaf
  · exact Or.inl ⟨r, hr, lh, idx, leaf, hp', hn⟩
  · obtain ⟨h1, h2⟩ := pathIn_cons_new hE hp hp'
    exact Or.inr ⟨⟨r, hr, h1⟩, h2⟩

theorem moved_cons_le {A : Prop}
    (hA : (∃ r ∈ L, r = rateY e₀ ∨ r = dig e₀) ∧ ¬ InvOK E e₀ → A) :
    moved L E₁ (e₀ :: E) ≤ (open Classical in if A then (1 : ℚ) else 0) + moved L E₁ E := by
  classical
  unfold moved
  by_cases h : NoFail (e₀ :: E) ∧ Moved L E₁ (e₀ :: E)
  · rw [ite_eq_left h]
    rcases Moved.cons h.1 h.2 with hm | hm
    · rw [ite_eq_left (⟨h.1.2.2, hm⟩ : NoFail E ∧ Moved L E₁ E)]
      split <;> norm_num
    · rw [ite_eq_left (hA hm)]
      split <;> norm_num
  · rw [ite_eq_right h]
    split <;> split <;> norm_num

/-- The fresh states that make a root of `L`. -/
def MakesRoot (L : List (List F)) (σ τ : Slot) (y : PoseidonState) : Prop :=
  ∃ r ∈ L, σ.read y = r ∨ τ.read y = r

theorem cnt_makesRoot_le (L : List (List F)) (σ τ : Slot) :
    cnt (MakesRoot L σ τ) ≤ L.length * (2 * (P : ℚ) ^ 8) := by
  refine cnt_exists_mem_le L (fun r y => σ.read y = r ∨ τ.read y = r) _ fun r _ => ?_
  refine le_trans (cnt_or_le _ _) ?_
  rw [two_mul]
  exact add_le_add (σ.eq_le r) (τ.eq_le r)

theorem moved_fwd_le (L : List (List F)) (E₁ E : Edges) (x y : PoseidonState)
    (hx : (capOf x).length = 8) :
    moved L E₁ ((x, y) :: E) ≤ (open Classical in
      if MakesRoot L Slot.rate (Slot.dig (capOf x) hx) y then (1 : ℚ) else 0) + moved L E₁ E :=
  moved_cons_le fun h => by
    obtain ⟨⟨r, hr, hrr⟩, -⟩ := h
    refine ⟨r, hr, ?_⟩
    rcases hrr with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm

/-- A fresh `π x` moves a root on at most `2 |L| P^8` states. -/
theorem ex_moved_fwd (L : List (List F)) (E₁ E : Edges) (hN : E.length < stateCount)
    (x : PoseidonState) :
    Ex (freshState (E.map Prod.snd)) (fun y => moved L E₁ ((x, y) :: E))
      ≤ moved L E₁ E + L.length * (2 * (P : ℚ) ^ 8) / ((stateCount : ℚ) - E.length) := by
  have hx : (capOf x).length = 8 := capOf_length x
  have hlen : (E.map Prod.snd).length = E.length := List.length_map _
  have h := ex_fresh_ind_le (E.map Prod.snd) (by rw [hlen]; exact hN)
    (MakesRoot L Slot.rate (Slot.dig (capOf x) hx))
  rw [hlen] at h
  have hpos : (0 : ℚ) < (stateCount : ℚ) - E.length := by
    have : (E.length : ℚ) < stateCount := Nat.cast_lt.mpr hN
    linarith
  have hdiv := div_le_div_of_nonneg_right
    (cnt_makesRoot_le L Slot.rate (Slot.dig (capOf x) hx)) hpos.le
  refine le_trans (ex_mono _ fun y => moved_fwd_le L E₁ E x y hx) ?_
  rw [ex_add_const]
  linarith

/-- A fresh `π⁻¹ y` moves a root only by an accident. -/
theorem ex_moved_inv (L : List (List F)) (E₁ E : Edges) (hN : E.length < stateCount)
    (y : PoseidonState) :
    Ex (freshState (E.map Prod.fst)) (fun x => moved L E₁ ((x, y) :: E))
      ≤ moved L E₁ E + failI E.length := by
  have hpt : ∀ x, moved L E₁ ((x, y) :: E) ≤ (open Classical in
      if InvOK E (x, y) ∧ x ∉ E.map Prod.fst then (0 : ℚ) else 1) + moved L E₁ E := by
    intro x
    classical
    refine le_trans (moved_cons_le (A := ¬ InvOK E (x, y)) fun h => h.2) ?_
    by_cases hc : InvOK E (x, y) ∧ x ∉ E.map Prod.fst
    · rw [ite_eq_left hc, ite_eq_right (not_not.mpr hc.1)]
    · rw [ite_eq_right hc]
      split <;> linarith
  refine le_trans (ex_mono _ hpt) ?_
  rw [ex_add_const]
  linarith [ex_inv_fail E hN y]

/-- The mean rise of the roots' potential at a query, for at most `T` roots, on a log of at most
`N` edges. -/
noncomputable def moveDelta (T N : ℕ) : ℚ :=
  T * (2 * (P : ℚ) ^ 8) / ((stateCount : ℚ) - N) + failI N

/-- **The random-permutation bound, the verifier after the adversary.** The game runs `A`, which
names at most `T` roots, then `V`. It ends in a log of at most `N` edges in which, unless it has an
accident or a root holds another word than after `A`, a session's run accepts on a bad history,
with probability at most `N` times the escape bound, the accidents' probabilities, the bias of a
fresh state and the probability that a fresh state makes a root. -/
theorem fs_bound_two (fam : Family S) (N T : ℕ) (hN : N < stateCount) {α β : Type} (A : Comp β)
    (V : β → Comp α) (L : β → List (List F)) (hL : ∀ b, (L b).length ≤ T) (bad : α → Prop)
    (hbad : ∀ b E₁ a E, Runs A [] b E₁ → Runs (V b) E₁ a E → bad a →
      E.length ≤ N ∧ (NoFail E → ¬ Moved (L b) E₁ E → Accepts fam E)) :
    Pr (Rpm.run (A >>= V)) bad ≤ N * (fsDelta fam.ε N + moveDelta T N) := by
  have hNq : (N : ℚ) < stateCount := Nat.cast_lt.mpr hN
  have hMN : (0 : ℚ) < (stateCount : ℚ) - N := by linarith
  have hP : (0 : ℚ) ≤ 2 * (P : ℚ) ^ 8 := by positivity
  have hroot : (0 : ℚ) ≤ T * (2 * (P : ℚ) ^ 8) / ((stateCount : ℚ) - N) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) hMN.le
  have hδ₂ : 0 ≤ moveDelta T N := by
    unfold moveDelta
    linarith [failI_nonneg hN]
  refine pr_two_phase (Ψ fam) (Ψ_nonneg fam) (Ψ_nil fam) N _ _ (fsDelta_nonneg fam.ε_nonneg hN)
    hδ₂ (Ψ_fwd fam hN) (Ψ_inv fam hN) (fun b E₁ E => moved (L b) E₁ E)
    (fun b E₁ E => moved_nonneg (L b) E₁ E) (fun b E₁ => moved_self (L b) E₁) ?_ ?_ A V bad ?_
  · intro b E₁ E x hlen _
    have hlenq : (E.length : ℚ) ≤ N := Nat.cast_le.mpr hlen.le
    refine le_trans (ex_moved_fwd (L b) E₁ E (hlen.trans hN) x) ?_
    have hLq : ((L b).length : ℚ) ≤ T := Nat.cast_le.mpr (hL b)
    have h1 : ((L b).length : ℚ) * (2 * (P : ℚ) ^ 8) / ((stateCount : ℚ) - E.length)
        ≤ T * (2 * (P : ℚ) ^ 8) / ((stateCount : ℚ) - N) :=
      div_mono (mul_le_mul_of_nonneg_right hLq hP) (mul_nonneg (Nat.cast_nonneg _) hP) hMN
        (by linarith)
    unfold moveDelta
    linarith [failI_nonneg hN]
  · intro b E₁ E y hlen _
    refine le_trans (ex_moved_inv (L b) E₁ E (hlen.trans hN) y) ?_
    unfold moveDelta
    linarith [failI_mono hN hlen.le]
  · intro b E₁ a E hrun₁ hrun hb
    obtain ⟨hlen, hacc⟩ := hbad b E₁ a E hrun₁ hrun hb
    refine ⟨hlen, ?_⟩
    classical
    by_cases hm : NoFail E ∧ Moved (L b) E₁ E
    · have h1 : moved (L b) E₁ E = 1 := by unfold moved; rw [ite_eq_left hm]
      linarith [Ψ_nonneg fam E]
    · have h1 := one_le_Ψ (fam := fam) (E := E) fun hE => hacc hE fun hmv => hm ⟨hE, hmv⟩
      linarith [moved_nonneg (L b) E₁ E]

end LeanVM.Fs
