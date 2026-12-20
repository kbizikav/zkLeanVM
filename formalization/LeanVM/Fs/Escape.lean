module

public import LeanVM.Fs.Interactive

@[expose] public section

/-!
# The escape probability, part by part

The escape probability of a group (`esc`) is that of a whole program. To bound it part by part,
`E` is the same quantity for a program that returns a value, given what the rest of the group
escapes with after it (`K`: the value returned, the history and the sponge then). A sequence's is
the first part's, with the second's as its rest (`E_bind`), and the whole program's is `esc`
(`esc_eq`).

Bounds go through the rest: what the rest is bounded by on every longer history bounds the part
(`E_mono`), a rest that escapes with at most `c ≤ ε` where a part's runs end (`Out`) keeps the
part at most `c` (`E_le_of_out`), and a mean over a rate is at most the fraction of the rates that are bad, plus what
the others give (`avg_le_add_card`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Verifier

variable {α β : Type}

/-! ## The mean over a finite type -/

/-- The mean over a finite type: over the rate of a permutation, a field element, a challenge. -/
noncomputable def avg {ι : Type} [Fintype ι] (f : ι → ℚ) : ℚ :=
  (∑ i : ι, f i) / (Fintype.card ι : ℚ)

section
variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem card_pos' : (0 : ℚ) < (Fintype.card ι : ℚ) := Nat.cast_pos.mpr Fintype.card_pos

theorem avg_mono {f g : ι → ℚ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) card_pos'.le

theorem avg_const (c : ℚ) : avg (fun _ : ι => c) = c := by
  have := card_pos' (ι := ι)
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ this.ne']

theorem avg_le {f : ι → ℚ} {c : ℚ} (h : ∀ i, f i ≤ c) : avg f ≤ c :=
  (avg_mono h).trans (avg_const c).le

theorem avg_nonneg {f : ι → ℚ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  (avg_const 0).ge.trans (avg_mono h)

/-- **A mean is at most the fraction of the bad elements, plus what the others give.** -/
theorem avg_le_add_card {f : ι → ℚ} {κ : ℚ} (bad : ι → Prop) [DecidablePred bad]
    (hκ : 0 ≤ κ) (h1 : ∀ i, f i ≤ 1) (h : ∀ i, ¬ bad i → f i ≤ κ) :
    avg f ≤ κ + ((Finset.univ.filter bad).card : ℚ) / (Fintype.card ι : ℚ) := by
  have hle : ∀ i, f i ≤ κ + if bad i then 1 else 0 := fun i => by
    split
    · linarith [h1 i]
    · next hb => linarith [h i hb]
  refine (avg_mono hle).trans (le_of_eq ?_)
  have := card_pos' (ι := ι)
  unfold avg
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_boole, Finset.card_univ, nsmul_eq_mul]
  rw [add_div, mul_div_cancel_left₀ _ this.ne']

end

/-! ## The escape probability of a part -/

/-- **The escape probability of a part of a group**, for the bound `ε`: as `esc`, the program
returning a value `a` on a history `h` and a sponge `v` escaping with what the rest of the group
does, `K a h v`. -/
noncomputable def E (ε : ℚ) : VP α → (α → List Ev → View → ℚ) → List Ev → View → ℚ
  | .ret a, K, h, v => K a h v
  | .fail, _, _, _ => 0
  | .absorb _ k, K, h, _ => avg fun r : Rate => E ε k K h (View.permuted (List.ofFn r))
  | .sample k, K, h, v =>
    if v.fresh then E ε (k v.rate) K (look h v) ⟨v.rate, true, false⟩ else 0
  | .peek k, K, h, v => E ε (k (v.rate.getD 0 0)) K (look h v) ⟨v.rate, true, v.fresh⟩
  | .read 0 k, K, h, v => E ε (k []) K h v
  | .read (n + 1) k, K, h, _ => open Classical in
    if ∀ values : List F, values.length = n + 1 →
      avg (fun r : Rate => E ε (k values) K (h ++ [Ev.read values]) (View.permuted (List.ofFn r))) ≤ ε
    then 0 else 1
  | .commit k, K, h, _ => open Classical in
    if ∀ (root : List F) (word : Word), root.length = 8 →
      avg (fun r : Rate => E ε (k root) K (h ++ [Ev.commit root word]) (View.permuted (List.ofFn r))) ≤ ε
    then 0 else 1
  | .opening root lh i pre k, K, h, v =>
    match answer h root lh i with
    | some leaf => if pre leaf then E ε (k leaf) K h v else 0
    | none => 0
  | .consumed k, K, h, v => E ε k K h v

/-- The escape probability of a part after a permutation whose rate is not drawn yet. -/
noncomputable def Eavg (ε : ℚ) (p : VP α) (K : α → List Ev → View → ℚ) (h : List Ev) : ℚ :=
  avg fun r : Rate => E ε p K h (View.permuted (List.ofFn r))

/-- What a whole program's end escapes with: an acceptance on a bad history. -/
noncomputable def endK (B : List Ev → Prop) : Bool → List Ev → View → ℚ :=
  fun b h _ => if b then (open Classical in if B h then 1 else 0) else 0

/-- **The whole program's escape probability** is its own, as a part with nothing after it. -/
theorem esc_eq (ε : ℚ) (B : List Ev → Prop) (p : VP Bool) :
    ∀ h v, esc ε B h p v = E ε p (endK B) h v := by
  induction p with
  | ret a => intro h v; cases a <;> simp [esc, E, endK]
  | fail => intro h v; simp [esc, E]
  | absorb c k ih => intro h v; simp only [esc, E, avg, ih]
  | sample k ih => intro h v; simp only [esc, E, ih]
  | peek k ih => intro h v; simp only [esc, E, ih]
  | read n k ih =>
    intro h v
    cases n with
    | zero => simp only [esc, E, ih]
    | succ n =>
      simp only [esc, E, avg]
      open Classical in exact if_congr (by simp only [ih]) rfl rfl
  | commit k ih =>
    intro h v
    simp only [esc, E, avg]
    open Classical in exact if_congr (by simp only [ih]) rfl rfl
  | opening root lh i pre k ih =>
    intro h v
    simp only [esc, E, ih]
    cases answer h root lh i <;> rfl
  | consumed k ih => intro h v; simp only [esc, E, ih]

/-- A group begins doomed if its program, as a part, escapes with probability at most `ε`. -/
theorem doomed_iff (ε : ℚ) (B : List Ev → Prop) (h : List Ev) (p : VP Bool) :
    Doomed ε B h p ↔ Eavg ε p (endK B) h ≤ ε := by
  simp only [Doomed, escNew, Eavg, avg, esc_eq]

/-- **A sequence's escape probability** is the first part's, the second's being its rest. -/
theorem E_bind (ε : ℚ) (p : VP α) (f : α → VP β) (K : β → List Ev → View → ℚ) :
    ∀ h v, E ε (p.bind f) K h v = E ε p (fun a h v => E ε (f a) K h v) h v := by
  induction p with
  | ret a => intro h v; simp only [VP.bind, E]
  | fail => intro h v; simp only [VP.bind, E]
  | absorb c k ih => intro h v; simp only [VP.bind, E, ih]
  | sample k ih => intro h v; simp only [VP.bind, E, ih]
  | peek k ih => intro h v; simp only [VP.bind, E, ih]
  | read n k ih =>
    intro h v
    cases n with
    | zero => simp only [VP.bind, E, ih]
    | succ n =>
      simp only [VP.bind, E]
      open Classical in exact if_congr (by simp only [ih]) rfl rfl
  | commit k ih =>
    intro h v
    simp only [VP.bind, E]
    open Classical in exact if_congr (by simp only [ih]) rfl rfl
  | opening root lh i pre k ih => intro h v; simp only [VP.bind, E, ih]
  | consumed k ih => intro h v; simp only [VP.bind, E, ih]

/-! ## The runs of a part -/

/-- **A run of a part**: from a history and a sponge, the program returns a value on a history
and a sponge, for some messages of the prover and some rates. -/
inductive Out : VP α → List Ev → View → α → List Ev → View → Prop
  | ret (a : α) (h : List Ev) (v : View) : Out (.ret a) h v a h v
  | absorb {c k h v a h' v'} (r : Rate) : Out k h (View.permuted (List.ofFn r)) a h' v' →
      Out (.absorb c k) h v a h' v'
  | sample {k : List F → VP α} {h v a h' v'} : v.fresh = true →
      Out (k v.rate) (look h v) ⟨v.rate, true, false⟩ a h' v' → Out (.sample k) h v a h' v'
  | peek {k : F → VP α} {h v a h' v'} :
      Out (k (v.rate.getD 0 0)) (look h v) ⟨v.rate, true, v.fresh⟩ a h' v' →
      Out (.peek k) h v a h' v'
  | readNone {k : List F → VP α} {h v a h' v'} : Out (k []) h v a h' v' →
      Out (.read 0 k) h v a h' v'
  | read {n} {k : List F → VP α} {h v a h' v'} (values : List F) : values.length = n + 1 →
      (r : Rate) → Out (k values) (h ++ [Ev.read values]) (View.permuted (List.ofFn r)) a h' v' →
      Out (.read (n + 1) k) h v a h' v'
  | commit {k : List F → VP α} {h v a h' v'} (root : List F) (word : Word) : root.length = 8 →
      (r : Rate) →
      Out (k root) (h ++ [Ev.commit root word]) (View.permuted (List.ofFn r)) a h' v' →
      Out (.commit k) h v a h' v'
  | opening {root lh i pre} {k : List F → VP α} {h v a h' v'} {leaf : List F} :
      answer h root lh i = some leaf → pre leaf = true → Out (k leaf) h v a h' v' →
      Out (.opening root lh i pre k) h v a h' v'
  | consumed {k h v a h' v'} : Out k h v a h' v' → Out (.consumed k) h v a h' v'

theorem prefix_look (h : List Ev) (v : View) : h <+: look h v := by
  unfold look
  split
  · exact List.prefix_refl h
  · exact List.prefix_append h _

/-- A run's history begins with the one it started from. -/
theorem Out.prefix {p : VP α} {h : List Ev} {v : View} {a : α} {h' : List Ev} {v' : View}
    (ho : Out p h v a h' v') : h <+: h' := by
  induction ho with
  | ret => exact List.prefix_refl _
  | absorb _ _ ih => exact ih
  | sample _ _ ih => exact (prefix_look _ _).trans ih
  | peek _ ih => exact (prefix_look _ _).trans ih
  | readNone _ ih => exact ih
  | read _ _ _ _ ih => exact (List.prefix_append _ _).trans ih
  | commit _ _ _ _ _ ih => exact (List.prefix_append _ _).trans ih
  | opening _ _ _ ih => exact ih
  | consumed _ ih => exact ih

/-- **A run of a sequence** is a run of the first part and one of the second from where it
ends. -/
theorem out_bind (p : VP α) (f : α → VP β) : ∀ (h : List Ev) (v : View) (b : β) (h'' : List Ev)
    (v'' : View), Out (p.bind f) h v b h'' v'' ↔
      ∃ a h' v', Out p h v a h' v' ∧ Out (f a) h' v' b h'' v'' := by
  induction p with
  | ret a =>
    intro h v b h'' v''
    constructor
    · exact fun ho => ⟨a, h, v, Out.ret a h v, ho⟩
    · rintro ⟨_, _, _, ⟨⟩, ho⟩; exact ho
  | fail =>
    intro h v b h'' v''
    constructor
    · intro ho; cases ho
    · rintro ⟨_, _, _, ⟨⟩, _⟩
  | absorb c k ih =>
    intro h v b h'' v''
    constructor
    · rintro (⟨⟩ | ⟨r, ho⟩)
      obtain ⟨a, h', v', h1, h2⟩ := (ih _ _ _ _ _).mp ho
      exact ⟨a, h', v', .absorb r h1, h2⟩
    · rintro ⟨a, h', v', ⟨⟩ | ⟨r, h1⟩, h2⟩
      exact .absorb r ((ih _ _ _ _ _).mpr ⟨a, h', v', h1, h2⟩)
  | sample k ih =>
    intro h v b h'' v''
    constructor
    · rintro (⟨⟩ | ⟨⟩ | ⟨hf, ho⟩)
      obtain ⟨a, h', v', h1, h2⟩ := (ih _ _ _ _ _ _).mp ho
      exact ⟨a, h', v', .sample hf h1, h2⟩
    · rintro ⟨a, h', v', ⟨⟩ | ⟨⟩ | ⟨hf, h1⟩, h2⟩
      exact .sample hf ((ih _ _ _ _ _ _).mpr ⟨a, h', v', h1, h2⟩)
  | peek k ih =>
    intro h v b h'' v''
    constructor
    · intro ho
      cases ho with
      | peek ho =>
        obtain ⟨a, h', v', h1, h2⟩ := (ih _ _ _ _ _ _).mp ho
        exact ⟨a, h', v', .peek h1, h2⟩
    · rintro ⟨a, h', v', h1, h2⟩
      cases h1 with
      | peek h1 => exact .peek ((ih _ _ _ _ _ _).mpr ⟨a, h', v', h1, h2⟩)
  | read n k ih =>
    intro h v b h'' v''
    constructor
    · intro ho
      cases ho with
      | readNone ho =>
        obtain ⟨a, h', v', h1, h2⟩ := (ih _ _ _ _ _ _).mp ho
        exact ⟨a, h', v', .readNone h1, h2⟩
      | read values hl r ho =>
        obtain ⟨a, h', v', h1, h2⟩ := (ih _ _ _ _ _ _).mp ho
        exact ⟨a, h', v', .read values hl r h1, h2⟩
    · rintro ⟨a, h', v', h1, h2⟩
      cases h1 with
      | readNone h1 => exact .readNone ((ih _ _ _ _ _ _).mpr ⟨a, h', v', h1, h2⟩)
      | read values hl r h1 => exact .read values hl r ((ih _ _ _ _ _ _).mpr ⟨a, h', v', h1, h2⟩)
  | commit k ih =>
    intro h v b h'' v''
    constructor
    · intro ho
      cases ho with
      | commit root word hl r ho =>
        obtain ⟨a, h', v', h1, h2⟩ := (ih _ _ _ _ _ _).mp ho
        exact ⟨a, h', v', .commit root word hl r h1, h2⟩
    · rintro ⟨a, h', v', h1, h2⟩
      cases h1 with
      | commit root word hl r h1 =>
        exact .commit root word hl r ((ih _ _ _ _ _ _).mpr ⟨a, h', v', h1, h2⟩)
  | opening root lh i pre k ih =>
    intro h v b h'' v''
    constructor
    · intro ho
      cases ho with
      | opening ha hp ho =>
        obtain ⟨a, h', v', h1, h2⟩ := (ih _ _ _ _ _ _).mp ho
        exact ⟨a, h', v', .opening ha hp h1, h2⟩
    · rintro ⟨a, h', v', h1, h2⟩
      cases h1 with
      | opening ha hp h1 => exact .opening ha hp ((ih _ _ _ _ _ _).mpr ⟨a, h', v', h1, h2⟩)
  | consumed k ih =>
    intro h v b h'' v''
    constructor
    · intro ho
      cases ho with
      | consumed ho =>
        obtain ⟨a, h', v', h1, h2⟩ := (ih _ _ _ _ _).mp ho
        exact ⟨a, h', v', .consumed h1, h2⟩
    · rintro ⟨a, h', v', h1, h2⟩
      cases h1 with
      | consumed h1 => exact .consumed ((ih _ _ _ _ _).mpr ⟨a, h', v', h1, h2⟩)

/-! ## Bounds through the rest -/

variable {ε : ℚ} {K K' : α → List Ev → View → ℚ}

/-- **What bounds the rest where the part's runs end bounds the part.** -/
theorem E_mono_out (p : VP α) : ∀ h v, (∀ a h' v', Out p h v a h' v' → K a h' v' ≤ K' a h' v') →
    E ε p K h v ≤ E ε p K' h v := by
  induction p with
  | ret a => exact fun h v hK => hK a h v (.ret a h v)
  | fail => exact fun _ _ _ => le_refl _
  | absorb c k ih =>
    exact fun h v hK => avg_mono fun r => ih h _ fun a h' v' ho => hK a h' v' (.absorb r ho)
  | sample k ih =>
    intro h v hK
    simp only [E]
    split
    · next hf => exact ih _ _ _ fun a h' v' ho => hK a h' v' (.sample hf ho)
    · exact le_refl _
  | peek k ih => exact fun h v hK => ih _ _ _ fun a h' v' ho => hK a h' v' (.peek ho)
  | read n k ih =>
    intro h v hK
    cases n with
    | zero => exact ih [] h v fun a h' v' ho => hK a h' v' (.readNone ho)
    | succ n =>
      simp only [E]
      by_cases hc : ∀ values : List F, values.length = n + 1 →
          avg (fun r : Rate => E ε (k values) K' (h ++ [Ev.read values]) (View.permuted (List.ofFn r))) ≤ ε
      · rw [ite_eq_left hc, ite_eq_left fun values hl => le_trans (avg_mono fun r => ih values _ _
          fun a h' v' ho => hK a h' v' (.read values hl r ho)) (hc values hl)]
      · rw [ite_eq_right hc]
        split <;> norm_num
  | commit k ih =>
    intro h v hK
    simp only [E]
    by_cases hc : ∀ (root : List F) (word : Word), root.length = 8 →
        avg (fun r : Rate => E ε (k root) K' (h ++ [Ev.commit root word]) (View.permuted (List.ofFn r))) ≤ ε
    · rw [ite_eq_left hc, ite_eq_left fun root word hl => le_trans (avg_mono fun r => ih root _ _
        fun a h' v' ho => hK a h' v' (.commit root word hl r ho)) (hc root word hl)]
    · rw [ite_eq_right hc]
      split <;> norm_num
  | opening root lh i pre k ih =>
    intro h v hK
    simp only [E]
    split
    · next leaf ha =>
      split
      · next hp => exact ih _ h v fun a h' v' ho => hK a h' v' (.opening ha hp ho)
      · exact le_refl _
    · exact le_refl _
  | consumed k ih => exact fun h v hK => ih h v fun a h' v' ho => hK a h' v' (.consumed ho)

/-- What bounds the rest on every longer history bounds the part. -/
theorem E_mono (p : VP α) (h : List Ev) (v : View)
    (hK : ∀ a h' v', h <+: h' → K a h' v' ≤ K' a h' v') : E ε p K h v ≤ E ε p K' h v :=
  E_mono_out p h v fun a h' v' ho => hK a h' v' ho.prefix

/-- **A rest that escapes with at most `c ≤ ε` where the part's runs end keeps the part at most
`c`**: no move of the prover in the part is left undoomed. -/
theorem E_le_of_out {c : ℚ} (hc : 0 ≤ c) (hcε : c ≤ ε) (p : VP α) :
    ∀ h v, (∀ a h' v', Out p h v a h' v' → K a h' v' ≤ c) → E ε p K h v ≤ c := by
  induction p with
  | ret a => exact fun h v hK => hK a h v (.ret a h v)
  | fail => exact fun _ _ _ => hc
  | absorb c' k ih =>
    exact fun h v hK => avg_le fun r => ih h _ fun a h' v' ho => hK a h' v' (.absorb r ho)
  | sample k ih =>
    intro h v hK
    simp only [E]
    split
    · next hf => exact ih _ _ _ fun a h' v' ho => hK a h' v' (.sample hf ho)
    · exact hc
  | peek k ih => exact fun h v hK => ih _ _ _ fun a h' v' ho => hK a h' v' (.peek ho)
  | read n k ih =>
    intro h v hK
    cases n with
    | zero => exact ih [] h v fun a h' v' ho => hK a h' v' (.readNone ho)
    | succ n =>
      simp only [E]
      rw [ite_eq_left fun values hl => le_trans (avg_le fun r => ih values _ _
        fun a h' v' ho => hK a h' v' (.read values hl r ho)) hcε]
      exact hc
  | commit k ih =>
    intro h v hK
    simp only [E]
    rw [ite_eq_left fun root word hl => le_trans (avg_le fun r => ih root _ _
      fun a h' v' ho => hK a h' v' (.commit root word hl r ho)) hcε]
    exact hc
  | opening root lh i pre k ih =>
    intro h v hK
    simp only [E]
    split
    · next leaf ha =>
      split
      · next hp => exact ih _ h v fun a h' v' ho => hK a h' v' (.opening ha hp ho)
      · exact hc
    · exact hc
  | consumed k ih => exact fun h v hK => ih h v fun a h' v' ho => hK a h' v' (.consumed ho)

/-- A rest that escapes with at most `c ≤ ε` on every longer history keeps any part before it at
most `c`. -/
theorem E_le_const {c : ℚ} (hc : 0 ≤ c) (hcε : c ≤ ε) (p : VP α) (h : List Ev) (v : View)
    (hK : ∀ a h' v', h <+: h' → K a h' v' ≤ c) : E ε p K h v ≤ c :=
  E_le_of_out hc hcε p h v fun a h' v' ho => hK a h' v' ho.prefix

theorem E_nonneg (p : VP α) (hK : ∀ a h v, 0 ≤ K a h v) : ∀ h v, 0 ≤ E ε p K h v := by
  induction p with
  | ret a => exact fun h v => hK a h v
  | fail => exact fun _ _ => le_refl _
  | absorb c k ih => exact fun h v => avg_nonneg fun r => ih h _
  | sample k ih => intro h v; simp only [E]; split; exacts [ih _ _ _, le_refl _]
  | peek k ih => exact fun h v => ih _ _ _
  | read n k ih =>
    intro h v
    cases n with
    | zero => exact ih [] h v
    | succ n => simp only [E]; split <;> norm_num
  | commit k ih => intro h v; simp only [E]; split <;> norm_num
  | opening root lh i pre k ih =>
    intro h v
    simp only [E]
    split
    · split
      exacts [ih _ h v, le_refl _]
    · exact le_refl _
  | consumed k ih => exact fun h v => ih h v

theorem E_le_one (p : VP α) (hK : ∀ a h v, K a h v ≤ 1) : ∀ h v, E ε p K h v ≤ 1 := by
  induction p with
  | ret a => exact fun h v => hK a h v
  | fail => exact fun _ _ => zero_le_one
  | absorb c k ih => exact fun h v => avg_le fun r => ih h _
  | sample k ih => intro h v; simp only [E]; split; exacts [ih _ _ _, zero_le_one]
  | peek k ih => exact fun h v => ih _ _ _
  | read n k ih =>
    intro h v
    cases n with
    | zero => exact ih [] h v
    | succ n => simp only [E]; split <;> norm_num
  | commit k ih => intro h v; simp only [E]; split <;> norm_num
  | opening root lh i pre k ih =>
    intro h v
    simp only [E]
    split
    · split
      exacts [ih _ h v, zero_le_one]
    · exact zero_le_one
  | consumed k ih => exact fun h v => ih h v

/-! ## The operations -/

variable {h : List Ev} {v : View}

theorem E_pure (a : α) : E ε (pure a : VP α) K h v = K a h v := by
  simp only [VP.pure_eq, E]

theorem E_failure : E ε (failure : VP α) K h v = 0 := by
  show E ε VP.fail K h v = 0
  simp only [E]

/-- A sequence's escape probability, in the program's notation. -/
theorem E_seq (p : VP α) (f : α → VP β) (K : β → List Ev → View → ℚ) :
    E ε (p >>= f) K h v = E ε p (fun a h v => E ε (f a) K h v) h v :=
  E_bind ε p f K h v

theorem E_requireP (c : Bool) {K : Unit → List Ev → View → ℚ} :
    E ε (requireP c) K h v = if c then K () h v else 0 := by
  unfold requireP
  split
  · exact E_pure ()
  · exact E_failure

/-- A permutation: the rest, from a rate not drawn yet. -/
theorem E_observeP (chunk : List F) {K : Unit → List Ev → View → ℚ} :
    E ε (observeP chunk) K h v = avg fun r : Rate => K () h (View.permuted (List.ofFn r)) := by
  simp only [observeP, E]

theorem E_duplexP {K : Unit → List Ev → View → ℚ} :
    E ε duplexP K h v = avg fun r : Rate => K () h (View.permuted (List.ofFn r)) :=
  E_observeP _

theorem E_sampleRateP {K : List F → List Ev → View → ℚ} :
    E ε sampleRateP K h v = if v.fresh then K v.rate (look h v) ⟨v.rate, true, false⟩ else 0 := by
  simp only [sampleRateP, E]

theorem E_peekP {K : F → List Ev → View → ℚ} :
    E ε peekP K h v = K (v.rate.getD 0 0) (look h v) ⟨v.rate, true, v.fresh⟩ := by
  simp only [peekP, E]

/-- **A message of the prover** escapes nothing if each message is followed by a group that
escapes with probability at most `ε`. -/
theorem E_readPaddedP {n : ℕ} (hn : 0 < n) {K : List F → List Ev → View → ℚ}
    (hK : ∀ values : List F, values.length = n →
      avg (fun r : Rate => K values (h ++ [Ev.read values]) (View.permuted (List.ofFn r))) ≤ ε) :
    E ε (readPaddedP n) K h v = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [readPaddedP, E]
  exact ite_eq_left hK

/-- **A commitment of the prover** escapes nothing if each root and word is followed by a group
that escapes with probability at most `ε`. -/
theorem E_rootP {K : List F → List Ev → View → ℚ}
    (hK : ∀ (root : List F) (word : Word), root.length = 8 →
      avg (fun r : Rate => K root (h ++ [Ev.commit root word]) (View.permuted (List.ofFn r))) ≤ ε) :
    E ε rootP K h v = 0 := by
  simp only [rootP, E]
  exact ite_eq_left hK

theorem E_openingP (root : List F) (lh i : ℕ) (pre : List F → Bool)
    {K : List F → List Ev → View → ℚ} :
    E ε (openingP root lh i pre) K h v =
      match answer h root lh i with
      | some leaf => if pre leaf then K leaf h v else 0
      | none => 0 := by
  simp only [openingP, E]

theorem E_fullyConsumedP {K : Unit → List Ev → View → ℚ} :
    E ε fullyConsumedP K h v = K () h v := by
  simp only [fullyConsumedP, E]

/-! ## A part that only reads -/

/-- A program that only reads the proof: it draws nothing, so what escapes it is what escapes the
groups after its messages. -/
def Quiet : VP α → Prop
  | .ret _ => True
  | .fail => True
  | .read _ k => ∀ values, Quiet (k values)
  | _ => False

theorem Quiet.bind {p : VP α} {f : α → VP β} (hp : Quiet p) (hf : ∀ a, Quiet (f a)) :
    Quiet (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | fail => exact trivial
  | read n k ih => exact fun values => ih values (hp values)
  | _ => exact hp.elim

/-- **A part that only reads, after a message**: the group escapes with at most `ε` if the group
after each of its runs does. -/
theorem Eavg_quiet (hε : 0 ≤ ε) (p : VP α) : Quiet p → ∀ h,
    (∀ a h', (∀ v, ∃ v', Out p h v a h' v') →
      avg (fun r : Rate => K a h' (View.permuted (List.ofFn r))) ≤ ε) →
    Eavg ε p K h ≤ ε := by
  induction p with
  | ret a => exact fun _ h hK => hK a h fun v => ⟨v, .ret a h v⟩
  | fail =>
    intro _ h _
    refine avg_le fun r => ?_
    simp only [E]
    exact hε
  | read n k ih =>
    intro hq h hK
    cases n with
    | zero =>
      exact ih [] (hq []) h fun a h' ho => hK a h' fun v => (ho v).imp fun v' ho' => .readNone ho'
    | succ n =>
      refine avg_le fun r => ?_
      have hcond : ∀ values : List F, values.length = n + 1 → avg (fun r : Rate =>
          E ε (k values) K (h ++ [Ev.read values]) (View.permuted (List.ofFn r))) ≤ ε :=
        fun values hl => ih values (hq values) _ fun a h' ho => hK a h' fun v =>
          (ho (View.permuted (List.ofFn r))).imp fun v' ho' => .read values hl r ho'
      have : E ε (.read (n + 1) k) K h (View.permuted (List.ofFn r)) = 0 := by
        simp only [E]
        exact ite_eq_left hcond
      rw [this]
      exact hε
  | _ => exact fun hq => hq.elim

/-- **A part that only reads**: it escapes with what its rest does where it read nothing, and
with nothing where it read, the group after each of its runs escaping with at most `ε`. -/
theorem E_quiet {κ : ℚ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (p : VP α) : Quiet p → ∀ h v,
    (∀ a h', (∀ v, ∃ v', Out p h v a h' v') → (h' = h → K a h v ≤ κ) ∧
      (h' ≠ h → avg (fun r : Rate => K a h' (View.permuted (List.ofFn r))) ≤ ε)) →
    E ε p K h v ≤ κ := by
  induction p with
  | ret a => exact fun _ h v hK => (hK a h fun v => ⟨v, .ret a h v⟩).1 rfl
  | fail =>
    intro _ h v _
    simp only [E]
    exact hκ
  | read n k ih =>
    intro hq h v hK
    cases n with
    | zero =>
      exact ih [] (hq []) h v fun a h' ho =>
        hK a h' fun v => (ho v).imp fun v' ho' => .readNone ho'
    | succ n =>
      have hcond : ∀ values : List F, values.length = n + 1 → avg (fun r : Rate =>
          E ε (k values) K (h ++ [Ev.read values]) (View.permuted (List.ofFn r))) ≤ ε :=
        fun values hl => Eavg_quiet hε (k values) (hq values) _ fun a h' ho =>
          (hK a h' fun v => (ho (View.permuted (List.ofFn fun _ => 0))).imp
            fun v' ho' => .read values hl _ ho').2 fun heq => by
              obtain ⟨v', ho'⟩ := ho v
              have := ho'.prefix.length_le
              rw [heq] at this
              simp at this
      have : E ε (.read (n + 1) k) K h v = 0 := by
        simp only [E]
        exact ite_eq_left hcond
      rw [this]
      exact hκ
  | _ => exact fun hq => hq.elim

end LeanVM.Fs
