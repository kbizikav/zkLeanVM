module

public import ZkLeanVM.Terminal.Feed
public import ZkLeanVM.Fs.Uniform

@[expose] public section

/-!
# The escape probability, byte by byte

The escape probability (`kesc`) draws digests: 32 bytes at a time, read one by one, the rest
dropped at the prover's next message. Each byte read is uniform and independent of what was read
before, so the escape probability is that of the program whose every byte drawn is uniform
(`mE`), on the history's messages: `kesc_eq_mean`, for bad endings that depend on the messages
alone.

`mE ε p K h` is the escape probability of a part `p` of a group, its rest escaping with `K`. It
is what the round-by-round arguments compute with: a sequence (`mE_bind`), bounds through the
rest (`mE_mono`, `mE_le_const`), a part that only reads (`mE_quiet`).
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier
open ZkLeanVM.Fs (Word avg avg_mono avg_const avg_le avg_nonneg avgList avgList_zero avgList_succ
  avgList_congr avgList_const)

variable {α β : Type}

/-- A byte, of its value. -/
def byteOf (y : Fin 256) : UInt8 := UInt8.ofNat y.val

/-! ## The escape probability of a part -/

/-- **The escape probability of a part of a group**, for the bound `ε`, every byte drawn
uniform: the program returning a value `a` on a history `h` escapes with what the rest of the
group does, `K a h`. -/
noncomputable def mE (ε : ℚ) : KP α → (α → List KEv → ℚ) → List KEv → ℚ
  | .ret a, K, h => K a h
  | .fail, _, _ => 0
  | .absorb _ k, K, h => mE ε k K h
  | .draw k, K, h => avg fun y : Fin 256 => mE ε (k (byteOf y)) K h
  | .read 0 k, K, h => mE ε (k []) K h
  | .read (n + 1) k, K, h => open Classical in
    if ∀ values : List F, values.length = n + 1 →
      mE ε (k values) K (h ++ [KEv.read values]) ≤ ε then 0 else 1
  | .commit k, K, h => open Classical in
    if ∀ (root : List F) (word : Word), root.length = 8 → (decode240 root).isSome →
      mE ε (k root) K (h ++ [KEv.commit root word]) ≤ ε then 0 else 1
  | .opening root lh i pre k, K, h =>
    match kanswer h root lh i with
    | some leaf => if pre leaf then mE ε (k leaf) K h else 0
    | none => 0
  | .consumed k, K, h => mE ε k K h

/-- What a whole program's end escapes with: an acceptance on a bad history. -/
noncomputable def mendK (B : List KEv → Prop) : Bool → List KEv → ℚ :=
  fun b h => if b then (open Classical in if B h then 1 else 0) else 0

/-- **A sequence's escape probability** is the first part's, the second's being its rest. -/
theorem mE_bind (ε : ℚ) (p : KP α) (f : α → KP β) (K : β → List KEv → ℚ) :
    ∀ h, mE ε (p.bind f) K h = mE ε p (fun a h => mE ε (f a) K h) h := by
  induction p with
  | ret a => intro h; simp only [KP.bind, mE]
  | fail => intro h; simp only [KP.bind, mE]
  | absorb c k ih => intro h; simp only [KP.bind, mE, ih]
  | draw k ih => intro h; simp only [KP.bind, mE, ih]
  | read n k ih =>
    intro h
    cases n with
    | zero => simp only [KP.bind, mE, ih]
    | succ n =>
      simp only [KP.bind, mE]
      open Classical in exact if_congr (by simp only [ih]) rfl rfl
  | commit k ih =>
    intro h
    simp only [KP.bind, mE]
    open Classical in exact if_congr (by simp only [ih]) rfl rfl
  | opening root lh i pre k ih => intro h; simp only [KP.bind, mE, ih]
  | consumed k ih => intro h; simp only [KP.bind, mE, ih]

/-! ## The runs of a part -/

/-- **A run of a part**: from a history, the program returns a value on a history, for some
messages of the prover and some bytes. -/
inductive MOut : KP α → List KEv → α → List KEv → Prop
  | ret (a : α) (h : List KEv) : MOut (.ret a) h a h
  | absorb {s k h a h'} : MOut k h a h' → MOut (.absorb s k) h a h'
  | draw {k : UInt8 → KP α} {h a h'} (y : UInt8) : MOut (k y) h a h' → MOut (.draw k) h a h'
  | readNone {k : List F → KP α} {h a h'} : MOut (k []) h a h' → MOut (.read 0 k) h a h'
  | read {n} {k : List F → KP α} {h a h'} (values : List F) : values.length = n + 1 →
      MOut (k values) (h ++ [KEv.read values]) a h' → MOut (.read (n + 1) k) h a h'
  | commit {k : List F → KP α} {h a h'} (root : List F) (word : Word) : root.length = 8 →
      (decode240 root).isSome → MOut (k root) (h ++ [KEv.commit root word]) a h' →
      MOut (.commit k) h a h'
  | opening {root lh i pre} {k : List F → KP α} {h a h'} {leaf : List F} :
      kanswer h root lh i = some leaf → pre leaf = true → MOut (k leaf) h a h' →
      MOut (.opening root lh i pre k) h a h'
  | consumed {k h a h'} : MOut k h a h' → MOut (.consumed k) h a h'

/-- A run's history begins with the one it started from. -/
theorem MOut.prefix {p : KP α} {h : List KEv} {a : α} {h' : List KEv} (ho : MOut p h a h') :
    h <+: h' := by
  induction ho with
  | ret => exact List.prefix_refl _
  | absorb _ ih => exact ih
  | draw _ _ ih => exact ih
  | readNone _ ih => exact ih
  | read _ _ _ ih => exact (List.prefix_append _ _).trans ih
  | commit _ _ _ _ _ ih => exact (List.prefix_append _ _).trans ih
  | opening _ _ _ ih => exact ih
  | consumed _ ih => exact ih

/-- **A run of a sequence** is a run of the first part and one of the second from where it
ends. -/
theorem mout_bind (p : KP α) (f : α → KP β) : ∀ (h : List KEv) (b : β) (h'' : List KEv),
    MOut (p.bind f) h b h'' ↔ ∃ a h', MOut p h a h' ∧ MOut (f a) h' b h'' := by
  induction p with
  | ret a =>
    intro h b h''
    constructor
    · exact fun ho => ⟨a, h, .ret a h, ho⟩
    · rintro ⟨_, _, ⟨⟩, ho⟩; exact ho
  | fail =>
    intro h b h''
    constructor
    · intro ho; cases ho
    · rintro ⟨_, _, ⟨⟩, _⟩
  | absorb c k ih =>
    intro h b h''
    constructor
    · intro ho
      cases ho with
      | absorb ho =>
        obtain ⟨a, h', h1, h2⟩ := (ih _ _ _).mp ho
        exact ⟨a, h', .absorb h1, h2⟩
    · rintro ⟨a, h', h1, h2⟩
      cases h1 with
      | absorb h1 => exact .absorb ((ih _ _ _).mpr ⟨a, h', h1, h2⟩)
  | draw k ih =>
    intro h b h''
    constructor
    · intro ho
      cases ho with
      | draw y ho =>
        obtain ⟨a, h', h1, h2⟩ := (ih _ _ _ _).mp ho
        exact ⟨a, h', .draw y h1, h2⟩
    · rintro ⟨a, h', h1, h2⟩
      cases h1 with
      | draw y h1 => exact .draw y ((ih _ _ _ _).mpr ⟨a, h', h1, h2⟩)
  | read n k ih =>
    intro h b h''
    constructor
    · intro ho
      cases ho with
      | readNone ho =>
        obtain ⟨a, h', h1, h2⟩ := (ih _ _ _ _).mp ho
        exact ⟨a, h', .readNone h1, h2⟩
      | read values hl ho =>
        obtain ⟨a, h', h1, h2⟩ := (ih _ _ _ _).mp ho
        exact ⟨a, h', .read values hl h1, h2⟩
    · rintro ⟨a, h', h1, h2⟩
      cases h1 with
      | readNone h1 => exact .readNone ((ih _ _ _ _).mpr ⟨a, h', h1, h2⟩)
      | read values hl h1 => exact .read values hl ((ih _ _ _ _).mpr ⟨a, h', h1, h2⟩)
  | commit k ih =>
    intro h b h''
    constructor
    · intro ho
      cases ho with
      | commit root word hl hd ho =>
        obtain ⟨a, h', h1, h2⟩ := (ih _ _ _ _).mp ho
        exact ⟨a, h', .commit root word hl hd h1, h2⟩
    · rintro ⟨a, h', h1, h2⟩
      cases h1 with
      | commit root word hl hd h1 =>
        exact .commit root word hl hd ((ih _ _ _ _).mpr ⟨a, h', h1, h2⟩)
  | opening root lh i pre k ih =>
    intro h b h''
    constructor
    · intro ho
      cases ho with
      | opening ha hp ho =>
        obtain ⟨a, h', h1, h2⟩ := (ih _ _ _ _).mp ho
        exact ⟨a, h', .opening ha hp h1, h2⟩
    · rintro ⟨a, h', h1, h2⟩
      cases h1 with
      | opening ha hp h1 => exact .opening ha hp ((ih _ _ _ _).mpr ⟨a, h', h1, h2⟩)
  | consumed k ih =>
    intro h b h''
    constructor
    · intro ho
      cases ho with
      | consumed ho =>
        obtain ⟨a, h', h1, h2⟩ := (ih _ _ _).mp ho
        exact ⟨a, h', .consumed h1, h2⟩
    · rintro ⟨a, h', h1, h2⟩
      cases h1 with
      | consumed h1 => exact .consumed ((ih _ _ _).mpr ⟨a, h', h1, h2⟩)

/-! ## Bounds through the rest -/

variable {ε : ℚ} {K K' : α → List KEv → ℚ}

/-- **What bounds the rest where the part's runs end bounds the part.** -/
theorem mE_mono_out (p : KP α) : ∀ h, (∀ a h', MOut p h a h' → K a h' ≤ K' a h') →
    mE ε p K h ≤ mE ε p K' h := by
  induction p with
  | ret a => exact fun h hK => hK a h (.ret a h)
  | fail => exact fun _ _ => le_refl _
  | absorb c k ih => exact fun h hK => ih h fun a h' ho => hK a h' (.absorb ho)
  | draw k ih =>
    exact fun h hK => avg_mono fun y => ih _ h fun a h' ho => hK a h' (.draw _ ho)
  | read n k ih =>
    intro h hK
    cases n with
    | zero => exact ih [] h fun a h' ho => hK a h' (.readNone ho)
    | succ n =>
      simp only [mE]
      by_cases hc : ∀ values : List F, values.length = n + 1 →
          mE ε (k values) K' (h ++ [KEv.read values]) ≤ ε
      · rw [ite_eq_left hc, ite_eq_left fun values hl => le_trans (ih values _
          fun a h' ho => hK a h' (.read values hl ho)) (hc values hl)]
      · rw [ite_eq_right hc]
        split <;> norm_num
  | commit k ih =>
    intro h hK
    simp only [mE]
    by_cases hc : ∀ (root : List F) (word : Word), root.length = 8 → (decode240 root).isSome →
        mE ε (k root) K' (h ++ [KEv.commit root word]) ≤ ε
    · rw [ite_eq_left hc, ite_eq_left fun root word hl hd => le_trans (ih root _
        fun a h' ho => hK a h' (.commit root word hl hd ho)) (hc root word hl hd)]
    · rw [ite_eq_right hc]
      split <;> norm_num
  | opening root lh i pre k ih =>
    intro h hK
    simp only [mE]
    split
    · next leaf ha =>
      split
      · next hp => exact ih _ h fun a h' ho => hK a h' (.opening ha hp ho)
      · exact le_refl _
    · exact le_refl _
  | consumed k ih => exact fun h hK => ih h fun a h' ho => hK a h' (.consumed ho)

/-- What bounds the rest on every longer history bounds the part. -/
theorem mE_mono (p : KP α) (h : List KEv) (hK : ∀ a h', h <+: h' → K a h' ≤ K' a h') :
    mE ε p K h ≤ mE ε p K' h :=
  mE_mono_out p h fun a h' ho => hK a h' ho.prefix

/-- **A rest that escapes with at most `c ≤ ε` where the part's runs end keeps the part at most
`c`**: no move of the prover in the part is left undoomed. -/
theorem mE_le_of_out {c : ℚ} (hc : 0 ≤ c) (hcε : c ≤ ε) (p : KP α) :
    ∀ h, (∀ a h', MOut p h a h' → K a h' ≤ c) → mE ε p K h ≤ c := by
  induction p with
  | ret a => exact fun h hK => hK a h (.ret a h)
  | fail => exact fun _ _ => hc
  | absorb c' k ih => exact fun h hK => ih h fun a h' ho => hK a h' (.absorb ho)
  | draw k ih => exact fun h hK => avg_le fun y => ih _ h fun a h' ho => hK a h' (.draw _ ho)
  | read n k ih =>
    intro h hK
    cases n with
    | zero => exact ih [] h fun a h' ho => hK a h' (.readNone ho)
    | succ n =>
      simp only [mE]
      rw [ite_eq_left fun values hl => le_trans (ih values _
        fun a h' ho => hK a h' (.read values hl ho)) hcε]
      exact hc
  | commit k ih =>
    intro h hK
    simp only [mE]
    rw [ite_eq_left fun root word hl hd => le_trans (ih root _
      fun a h' ho => hK a h' (.commit root word hl hd ho)) hcε]
    exact hc
  | opening root lh i pre k ih =>
    intro h hK
    simp only [mE]
    split
    · next leaf ha =>
      split
      · next hp => exact ih _ h fun a h' ho => hK a h' (.opening ha hp ho)
      · exact hc
    · exact hc
  | consumed k ih => exact fun h hK => ih h fun a h' ho => hK a h' (.consumed ho)

/-- A rest that escapes with at most `c ≤ ε` on every longer history keeps any part before it at
most `c`. -/
theorem mE_le_const {c : ℚ} (hc : 0 ≤ c) (hcε : c ≤ ε) (p : KP α) (h : List KEv)
    (hK : ∀ a h', h <+: h' → K a h' ≤ c) : mE ε p K h ≤ c :=
  mE_le_of_out hc hcε p h fun a h' ho => hK a h' ho.prefix

theorem mE_nonneg (p : KP α) (hK : ∀ a h, 0 ≤ K a h) : ∀ h, 0 ≤ mE ε p K h := by
  induction p with
  | ret a => exact fun h => hK a h
  | fail => exact fun _ => le_refl _
  | absorb c k ih => exact fun h => ih h
  | draw k ih => exact fun h => avg_nonneg fun y => ih _ h
  | read n k ih =>
    intro h
    cases n with
    | zero => exact ih [] h
    | succ n => simp only [mE]; split <;> norm_num
  | commit k ih => intro h; simp only [mE]; split <;> norm_num
  | opening root lh i pre k ih =>
    intro h
    simp only [mE]
    split
    · split
      exacts [ih _ h, le_refl _]
    · exact le_refl _
  | consumed k ih => exact fun h => ih h

theorem mE_le_one (p : KP α) (hK : ∀ a h, K a h ≤ 1) : ∀ h, mE ε p K h ≤ 1 := by
  induction p with
  | ret a => exact fun h => hK a h
  | fail => exact fun _ => zero_le_one
  | absorb c k ih => exact fun h => ih h
  | draw k ih => exact fun h => avg_le fun y => ih _ h
  | read n k ih =>
    intro h
    cases n with
    | zero => exact ih [] h
    | succ n => simp only [mE]; split <;> norm_num
  | commit k ih => intro h; simp only [mE]; split <;> norm_num
  | opening root lh i pre k ih =>
    intro h
    simp only [mE]
    split
    · split
      exacts [ih _ h, zero_le_one]
    · exact zero_le_one
  | consumed k ih => exact fun h => ih h

theorem mendK_le_one (B : List KEv → Prop) (b : Bool) (h : List KEv) : mendK B b h ≤ 1 := by
  unfold mendK
  split_ifs <;> norm_num

theorem mendK_nonneg (B : List KEv → Prop) (b : Bool) (h : List KEv) : 0 ≤ mendK B b h := by
  unfold mendK
  split_ifs <;> norm_num

/-! ## The operations -/

variable {h : List KEv}

theorem mE_pure (a : α) : mE ε (pure a : KP α) K h = K a h := by
  simp only [KP.pure_eq, mE]

theorem mE_failure : mE ε (failure : KP α) K h = 0 := by
  show mE ε KP.fail K h = 0
  simp only [mE]

/-- A sequence's escape probability, in the program's notation. -/
theorem mE_seq (p : KP α) (f : α → KP β) (K : β → List KEv → ℚ) :
    mE ε (p >>= f) K h = mE ε p (fun a h => mE ε (f a) K h) h :=
  mE_bind ε p f K h

theorem mE_needP (c : Bool) {K : Unit → List KEv → ℚ} :
    mE ε (needP c) K h = if c then K () h else 0 := by
  unfold needP
  split
  · exact mE_pure ()
  · exact mE_failure

theorem mE_absorbP (s : List F) {K : Unit → List KEv → ℚ} : mE ε (absorbP s) K h = K () h := by
  simp only [absorbP, mE]

/-! ## A part that only reads -/

/-- A program that only reads the proof: it draws nothing, so what escapes it is what escapes the
groups after its messages. -/
def KQuiet : KP α → Prop
  | .ret _ => True
  | .fail => True
  | .read _ k => ∀ values, KQuiet (k values)
  | _ => False

theorem KQuiet.bind {p : KP α} {f : α → KP β} (hp : KQuiet p) (hf : ∀ a, KQuiet (f a)) :
    KQuiet (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | fail => exact trivial
  | read n k ih => exact fun values => ih values (hp values)
  | _ => exact hp.elim

/-- **A part that only reads**: it escapes with what its rest does where it read nothing, and
with nothing where it read, the group after each of its runs escaping with at most `ε`. -/
theorem mE_quiet {κ : ℚ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (p : KP α) : KQuiet p → ∀ h,
    (∀ a h', MOut p h a h' → (h' = h → K a h ≤ κ) ∧ (h' ≠ h → K a h' ≤ ε)) →
    mE ε p K h ≤ κ := by
  induction p with
  | ret a => exact fun _ h hK => (hK a h (.ret a h)).1 rfl
  | fail =>
    intro _ h _
    simp only [mE]
    exact hκ
  | read n k ih =>
    intro hq h hK
    cases n with
    | zero => exact ih [] (hq []) h fun a h' ho => hK a h' (.readNone ho)
    | succ n =>
      have hcond : ∀ values : List F, values.length = n + 1 →
          mE ε (k values) K (h ++ [KEv.read values]) ≤ ε :=
        fun values hl => mE_le_of_out hε (le_refl _) (k values) _ fun a h' ho =>
          (hK a h' (.read values hl ho)).2 fun heq => by
            have := ho.prefix.length_le
            rw [heq] at this
            simp at this
      have : mE ε (.read (n + 1) k) K h = 0 := by
        simp only [mE]
        exact ite_eq_left hcond
      rw [this]
      exact hκ
  | _ => exact fun hq => hq.elim

/-! ## The messages of a history -/

/-- An event is a message of the prover, not a digest. -/
def KEv.isMsg : KEv → Bool
  | .digest _ => false
  | _ => true

/-- A history's messages. -/
def msgs (h : List KEv) : List KEv := h.filter KEv.isMsg

theorem msgs_append (h h' : List KEv) : msgs (h ++ h') = msgs h ++ msgs h' :=
  List.filter_append ..

theorem msgs_digest (h : List KEv) (d : List UInt8) : msgs (h ++ [KEv.digest d]) = msgs h := by
  rw [msgs_append]
  exact List.append_nil _

theorem msgs_read (h : List KEv) (values : List F) :
    msgs (h ++ [KEv.read values]) = msgs h ++ [KEv.read values] := by
  rw [msgs_append]
  rfl

theorem msgs_commit (h : List KEv) (root : List F) (word : Word) :
    msgs (h ++ [KEv.commit root word]) = msgs h ++ [KEv.commit root word] := by
  rw [msgs_append]
  rfl

theorem msgs_msgs (h : List KEv) : msgs (msgs h) = msgs h := by
  simp [msgs, List.filter_filter]

theorem kwordOf_msgs (h : List KEv) (root : List F) : kwordOf (msgs h) root = kwordOf h root := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    unfold kwordOf msgs at ih ⊢
    cases e with
    | read values => simpa [List.filter_cons, KEv.isMsg, List.findSome?_cons] using ih
    | commit r w =>
      simp only [List.filter_cons, KEv.isMsg, ↓reduceIte, List.findSome?_cons]
      split
      · rfl
      · exact ih
    | digest d => simpa [List.filter_cons, KEv.isMsg, List.findSome?_cons] using ih

theorem kanswer_congr {h h' : List KEv} (hm : msgs h = msgs h') (root : List F) (lh i : ℕ) :
    kanswer h root lh i = kanswer h' root lh i := by
  unfold kanswer
  rw [← kwordOf_msgs h, ← kwordOf_msgs h', hm]

/-! ## The escape probability draws uniform bytes -/

section

variable (ε) (B : List KEv → Prop)

/-- The escape probability is that of the history's messages. -/
theorem kesc_msgs (hB : ∀ h h', msgs h = msgs h' → (B h ↔ B h')) (p : KP Bool) :
    ∀ (h h' : List KEv) (b : Buf), msgs h = msgs h' → kesc ε B h p b = kesc ε B h' p b := by
  induction p with
  | ret a =>
    intro h h' b hm
    cases a with
    | false => simp only [kesc]
    | true =>
      simp only [kesc]
      open Classical in exact if_congr (hB h h' hm) rfl rfl
  | fail => intro h h' b _; simp only [kesc]
  | absorb s k ih =>
    intro h h' b hm
    rw [kesc_absorb, kesc_absorb]
    exact ih _ _ _ hm
  | draw k ih =>
    intro h h' b hm
    by_cases hb : b.rem = 0
    · rw [kesc_draw_zero ε B h k hb, kesc_draw_zero ε B h' k hb]
      exact congrArg (fun s => s / (256 : ℚ) ^ 32) (Fintype.sum_congr _ _ fun D =>
        ih _ _ _ _ (by rw [msgs_digest, msgs_digest, hm]))
    · rw [kesc_draw_ne ε B h k hb, kesc_draw_ne ε B h' k hb]
      exact ih _ _ _ _ hm
  | read n k ih =>
    intro h h' b hm
    cases n with
    | zero =>
      rw [kesc_read0, kesc_read0]
      exact ih _ _ _ _ hm
    | succ n =>
      rw [kesc_read, kesc_read]
      have e : ∀ values : List F, kesc ε B (h ++ [KEv.read values]) (k values) Buf.empty
          = kesc ε B (h' ++ [KEv.read values]) (k values) Buf.empty :=
        fun values => ih values _ _ _ (by rw [msgs_read, msgs_read, hm])
      open Classical in exact if_congr (by simp only [e]) rfl rfl
  | commit k ih =>
    intro h h' b hm
    rw [kesc_commit, kesc_commit]
    have e : ∀ (root : List F) (word : Word),
        kesc ε B (h ++ [KEv.commit root word]) (k root) Buf.empty
          = kesc ε B (h' ++ [KEv.commit root word]) (k root) Buf.empty :=
      fun root word => ih root _ _ _ (by rw [msgs_commit, msgs_commit, hm])
    open Classical in exact if_congr (by simp only [e]) rfl rfl
  | opening root lh i pre k ih =>
    intro h h' b hm
    simp only [kesc]
    rw [kanswer_congr hm]
    cases kanswer h' root lh i with
    | none => rfl
    | some leaf =>
      simp only
      split
      · exact ih _ _ _ _ hm
      · rfl
  | consumed k ih =>
    intro h h' b hm
    rw [kesc_consumed, kesc_consumed]
    exact ih _ _ _ hm

/-- The escape probability reads only the bytes left of the digest. -/
theorem kesc_take (p : KP Bool) : ∀ (h : List KEv) (out out' : List UInt8) (r : ℕ),
    out.take r = out'.take r → kesc ε B h p ⟨out, r⟩ = kesc ε B h p ⟨out', r⟩ := by
  induction p with
  | ret a =>
    intro h out out' r _
    rw [kesc_ret ε B h a ⟨out, r⟩, kesc_ret ε B h a ⟨out', r⟩]
  | fail => intro h out out' r _; simp only [kesc]
  | absorb s k ih =>
    intro h out out' r ht
    rw [kesc_absorb, kesc_absorb]
    by_cases hs : s.isEmpty = true
    · rw [ite_eq_left hs, ite_eq_left hs]
      exact ih _ _ _ _ ht
    · rw [ite_eq_right hs, ite_eq_right hs]
  | draw k ih =>
    intro h out out' r ht
    by_cases hr : r = 0
    · subst hr
      rw [kesc_draw_empty ε B h k (b := ⟨out, 0⟩) rfl, kesc_draw_empty ε B h k (b := ⟨out', 0⟩) rfl]
    · rw [kesc_draw_ne ε B h k (b := ⟨out, r⟩) hr, kesc_draw_ne ε B h k (b := ⟨out', r⟩) hr]
      have hg : out.getD (r - 1) 0 = out'.getD (r - 1) 0 := by
        have h1 : (out.take r)[r - 1]? = (out'.take r)[r - 1]? := by rw [ht]
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at h1
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1]
      show kesc ε B h (k (out.getD (r - 1) 0)) ⟨out, r - 1⟩
        = kesc ε B h (k (out'.getD (r - 1) 0)) ⟨out', r - 1⟩
      rw [hg]
      refine ih _ _ _ _ _ ?_
      have h2 := congrArg (List.take (r - 1)) ht
      rwa [List.take_take, List.take_take, Nat.min_eq_left (Nat.sub_le r 1)] at h2
  | read n k ih =>
    intro h out out' r ht
    cases n with
    | zero =>
      rw [kesc_read0, kesc_read0]
      exact ih _ _ _ _ _ ht
    | succ n => rw [kesc_read, kesc_read]
  | commit k ih =>
    intro h out out' r _
    rw [kesc_commit, kesc_commit]
  | opening root lh i pre k ih =>
    intro h out out' r ht
    simp only [kesc]
    cases kanswer h root lh i with
    | none => rfl
    | some leaf =>
      simp only
      split
      · exact ih _ _ _ _ _ ht
      · rfl
  | consumed k ih =>
    intro h out out' r ht
    rw [kesc_consumed, kesc_consumed]
    exact ih _ _ _ _ ht

end

/-- Two means, in either order. -/
theorem avgList_avg {γ ι : Type} [Fintype γ] [Fintype ι] (n : ℕ) (G : ι → List γ → ℚ) :
    avgList n (fun l => avg fun x => G x l) = avg fun x => avgList n fun l => G x l := by
  unfold avgList avg
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

/-- The mean over the digests is that over the lists of 32 bytes' values. -/
theorem sum_digest (g : List UInt8 → ℚ) :
    (∑ D : Digest, g D.bytes) / (256 : ℚ) ^ 32 = avgList 32 fun l => g (l.map byteOf) := by
  unfold avgList avg
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact congrArg (fun s => s / (256 : ℚ) ^ 32) (Fintype.sum_congr _ _ fun D => by
    show g D.bytes = g (List.map byteOf (List.ofFn D))
    rw [List.map_ofFn]
    rfl)

/-- **The escape probability, the bytes left of the digest uniform, is that of the program whose
every byte drawn is uniform**, on the history's messages. -/
theorem kesc_avg (ε : ℚ) (B : List KEv → Prop) (hB : ∀ h h', msgs h = msgs h' → (B h ↔ B h'))
    (p : KP Bool) : ∀ (h : List KEv) (n : ℕ),
      avgList n (fun l : List (Fin 256) => kesc ε B h p ⟨l.map byteOf, n⟩)
        = mE ε p (mendK B) (msgs h) := by
  induction p with
  | ret a =>
    intro h n
    cases a with
    | false => simp only [kesc, mE, mendK, avgList_const, Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [kesc, mE, mendK, avgList_const, ↓reduceIte]
      open Classical in exact if_congr (hB h _ (msgs_msgs h).symm) rfl rfl
  | fail => intro h n; simp only [kesc, mE, avgList_const]
  | absorb s k ih =>
    intro h n
    simp only [kesc_absorb, mE]
    by_cases hs : s.isEmpty = true
    · simp only [ite_eq_left hs]
      exact ih h n
    · simp only [ite_eq_right hs, avgList_const]
      have := ih h 0
      rw [avgList_zero] at this
      exact this
  | draw k ih =>
    intro h n
    simp only [mE]
    cases n with
    | zero =>
      rw [avgList_zero, kesc_draw_zero ε B h k (b := ⟨List.map byteOf [], 0⟩) rfl,
        sum_digest fun d => kesc ε B (h ++ [KEv.digest d]) (k (d.getD 31 0)) ⟨d, 31⟩,
        avgList_succ]
      refine Eq.trans ?_ (congrArg avg (funext fun y => ih (byteOf y) h 31))
      rw [← avgList_avg]
      refine avgList_congr 31 fun l hl => congrArg avg (funext fun x => ?_)
      have hlen : (l.map byteOf).length = 31 := by rw [List.length_map, hl]
      have hget : (List.map byteOf (l ++ [x])).getD 31 0 = byteOf x := by
        rw [List.map_append, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlen]
        rfl
      rw [hget, kesc_msgs ε B hB _ _ h _ (msgs_digest h _)]
      exact kesc_take ε B _ _ _ _ _ (by
        rw [List.map_append, List.take_append_of_le_length (by omega)])
    | succ m =>
      rw [avgList_succ]
      refine Eq.trans ?_ (congrArg avg (funext fun y => ih (byteOf y) h m))
      rw [← avgList_avg]
      refine avgList_congr m fun l hl => congrArg avg (funext fun x => ?_)
      have hlen : (l.map byteOf).length = m := by rw [List.length_map, hl]
      rw [kesc_draw_ne ε B h k (b := ⟨List.map byteOf (l ++ [x]), m + 1⟩) (Nat.succ_ne_zero m)]
      have hget : (List.map byteOf (l ++ [x])).getD m 0 = byteOf x := by
        rw [List.map_append, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlen]
        simp
      show kesc ε B h (k ((List.map byteOf (l ++ [x])).getD m 0)) ⟨List.map byteOf (l ++ [x]), m⟩
        = _
      rw [hget]
      exact kesc_take ε B _ _ _ _ _ (by
        rw [List.map_append, List.take_append_of_le_length (by omega)])
  | read n k ih =>
    intro h m
    cases n with
    | zero =>
      simp only [kesc_read0, mE]
      exact ih [] h m
    | succ n =>
      simp only [kesc_read, mE, avgList_const]
      have e : ∀ values : List F, kesc ε B (h ++ [KEv.read values]) (k values) Buf.empty
          = mE ε (k values) (mendK B) (msgs h ++ [KEv.read values]) := fun values => by
        have := ih values (h ++ [KEv.read values]) 0
        rw [avgList_zero, msgs_read] at this
        exact this
      open Classical in exact if_congr (by simp only [e]) rfl rfl
  | commit k ih =>
    intro h m
    simp only [kesc_commit, mE, avgList_const]
    have e : ∀ (root : List F) (word : Word),
        kesc ε B (h ++ [KEv.commit root word]) (k root) Buf.empty
          = mE ε (k root) (mendK B) (msgs h ++ [KEv.commit root word]) := fun root word => by
      have := ih root (h ++ [KEv.commit root word]) 0
      rw [avgList_zero, msgs_commit] at this
      exact this
    open Classical in exact if_congr (by simp only [e]) rfl rfl
  | opening root lh i pre k ih =>
    intro h m
    simp only [kesc, mE]
    rw [kanswer_congr (msgs_msgs h) root lh i]
    cases kanswer h root lh i with
    | none => simp only [avgList_const]
    | some leaf =>
      simp only
      split
      · exact ih _ h m
      · simp only [avgList_const]
  | consumed k ih =>
    intro h m
    simp only [kesc_consumed, mE]
    exact ih h m

/-- **A program is doomed if, its every byte drawn uniform, it escapes with at most `ε`**: for
bad endings that depend on the history's messages alone. -/
theorem kdoomed_iff_mean (ε : ℚ) (B : List KEv → Prop)
    (hB : ∀ h h', msgs h = msgs h' → (B h ↔ B h')) (h : List KEv) (p : KP Bool) :
    KDoomed ε B h p ↔ mE ε p (mendK B) (msgs h) ≤ ε := by
  have := kesc_avg ε B hB p h 0
  rw [avgList_zero] at this
  unfold KDoomed
  rw [← this]
  rfl

end ZkLeanVM.Terminal
