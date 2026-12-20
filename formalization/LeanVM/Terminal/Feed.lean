module

public import LeanVM.Terminal.Accident

@[expose] public section

/-!
# The verifier's program, digest by digest

Between two digests the verifier's program runs alone: it reads the bytes left of the digest,
takes openings from the words committed, and holds what it absorbs and what the prover sends
until a byte is drawn that the digest does not have. The string then hashed is the digest and all
that was held. `Feed` reads the program against the held bytes `x` of such a string: it ends at
the draw that hashes them, or at the program's end.

Several messages of the prover may be held in one string; the group of challenges that follows
is the last one's. `Feed` carries whether a message was read and whether that group begins
doomed. For the escape probability `kesc`:

* with no message, the program's is that at the end of the feed (`Feed.kesc_eq`);
* with a message, the program's is 0 or 1 (`Feed.kesc_01`), the last group if doomed escapes
  with probability at most `ε` (`Feed.kesc_le`), and a doomed program's last group is doomed
  (`Feed.doomed`).
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

theorem length_flatMap_leBytes (l : List F) : (l.flatMap leBytes).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_leBytes, List.length_cons]
    omega

theorem length_flatMap_beBytes (l : List F) : (l.flatMap beBytes).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, beBytes, List.length_reverse, length_leBytes,
      List.length_cons]
    omega

/-- **The program read against the bytes held**: from the history `h`, the program `p` and the
digest's bytes left `b`, the bytes `x` are those the program absorbs and reads, up to the draw of
a new digest or the program's end. The last argument before the result is the doom of the group
of the last message read so far, if any; a message's group is doomed as `G` says. -/
inductive Feed (W : List F → Word) (G : List KEv → KP Bool → Prop) :
    List KEv → KP Bool → Buf → List UInt8 → Option Prop →
    List KEv → KP Bool → Option Prop → Prop
  | hash {h : List KEv} {k : UInt8 → KP Bool} {b : Buf} {g : Option Prop} : b.rem = 0 →
      Feed W G h (.draw k) b [] g h (.draw k) g
  | done {h : List KEv} {a : Bool} {b : Buf} {g : Option Prop} :
      Feed W G h (.ret a) b [] g h (.ret a) g
  | absorb {h h' : List KEv} {s : List F} {k p' : KP Bool} {b : Buf} {x₀ x : List UInt8}
      {g g' : Option Prop} : x₀ = s.flatMap leBytes ++ x →
      Feed W G h k (if s.isEmpty then b else Buf.empty) x g h' p' g' →
      Feed W G h (.absorb s k) b x₀ g h' p' g'
  | draw {h h' : List KEv} {k : UInt8 → KP Bool} {p' : KP Bool} {b : Buf} {x : List UInt8}
      {g g' : Option Prop} : b.rem ≠ 0 →
      Feed W G h (k (b.out.getD (b.rem - 1) 0)) ⟨b.out, b.rem - 1⟩ x g h' p' g' →
      Feed W G h (.draw k) b x g h' p' g'
  | read0 {h h' : List KEv} {k : List F → KP Bool} {p' : KP Bool} {b : Buf} {x : List UInt8}
      {g g' : Option Prop} : Feed W G h (k []) b x g h' p' g' →
      Feed W G h (.read 0 k) b x g h' p' g'
  | read {h h' : List KEv} {n : ℕ} {k : List F → KP Bool} {p' : KP Bool} {b : Buf}
      {x₀ x : List UInt8} {g g' : Option Prop} (values : List F) : values.length = n + 1 →
      x₀ = values.flatMap leBytes ++ x →
      Feed W G (h ++ [KEv.read values]) (k values) Buf.empty x
        (some (G (h ++ [KEv.read values]) (k values))) h' p' g' →
      Feed W G h (.read (n + 1) k) b x₀ g h' p' g'
  | commit {h h' : List KEv} {k : List F → KP Bool} {p' : KP Bool} {b : Buf}
      {x₀ x : List UInt8} {g g' : Option Prop} (root : List F) : root.length = 8 →
      (decode240 root).isSome → x₀ = root.flatMap leBytes ++ x →
      Feed W G (h ++ [KEv.commit root (W root)]) (k root) Buf.empty x
        (some (G (h ++ [KEv.commit root (W root)]) (k root))) h' p' g' →
      Feed W G h (.commit k) b x₀ g h' p' g'
  | opening {h h' : List KEv} {root : List F} {lh i : ℕ} {pre : List F → Bool}
      {k : List F → KP Bool} {p' : KP Bool} {b : Buf} {x : List UInt8} {g g' : Option Prop}
      {leaf : List F} : kanswer h root lh i = some leaf → pre leaf = true →
      Feed W G h (k leaf) b x g h' p' g' → Feed W G h (.opening root lh i pre k) b x g h' p' g'
  | consumed {h h' : List KEv} {k p' : KP Bool} {b : Buf} {x : List UInt8}
      {g g' : Option Prop} : Feed W G h k b x g h' p' g' →
      Feed W G h (.consumed k) b x g h' p' g'

variable {W W' : List F → Word} {G : List KEv → KP Bool → Prop} {h h' h₁ h₂ : List KEv}
  {p p' p₁ p₂ : KP Bool} {b : Buf} {x x₁ x₂ : List UInt8} {g g' g₁ g₂ : Option Prop}

/-- Once a message is read, one was read. -/
theorem Feed.isSome (hf : Feed W G h p b x g h' p' g') : g.isSome → g'.isSome := by
  induction hf with
  | hash _ => exact id
  | done => exact id
  | absorb _ _ ih => exact ih
  | draw _ _ ih => exact ih
  | read0 _ ih => exact ih
  | read values _ _ _ ih => exact fun _ => ih rfl
  | commit root _ _ _ _ ih => exact fun _ => ih rfl
  | opening _ _ _ ih => exact ih
  | consumed _ ih => exact ih

/-- The bytes held are field elements'. -/
theorem Feed.length (hf : Feed W G h p b x g h' p' g') : x.length % 4 = 0 := by
  induction hf with
  | hash _ => rfl
  | done => rfl
  | absorb hx _ ih => rw [hx, List.length_append, length_flatMap_leBytes]; omega
  | draw _ _ ih => exact ih
  | read0 _ ih => exact ih
  | read values _ hx _ ih => rw [hx, List.length_append, length_flatMap_leBytes]; omega
  | commit root _ _ hx _ ih => rw [hx, List.length_append, length_flatMap_leBytes]; omega
  | opening _ _ _ ih => exact ih
  | consumed _ ih => exact ih

/-- The feed depends on the words of the roots held only. -/
theorem Feed.congr (hf : Feed W G h p b x g h' p' g') :
    (∀ root : List F, root.flatMap leBytes <:+: x → W root = W' root) →
    Feed W' G h p b x g h' p' g' := by
  induction hf with
  | hash hb => exact fun _ => .hash hb
  | done => exact fun _ => .done
  | absorb hx _ ih =>
    exact fun hW => .absorb hx (ih fun r hr =>
      hW r (by rw [hx]; exact hr.trans (List.suffix_append _ _).isInfix))
  | draw hb _ ih => exact fun hW => .draw hb (ih hW)
  | read0 _ ih => exact fun hW => .read0 (ih hW)
  | read values hl hx _ ih =>
    exact fun hW => .read values hl hx (ih fun r hr =>
      hW r (by rw [hx]; exact hr.trans (List.suffix_append _ _).isInfix))
  | commit root hl hd hx _ ih =>
    intro hW
    have e : W root = W' root := hW root (by rw [hx]; exact (List.prefix_append _ _).isInfix)
    refine .commit root hl hd hx ?_
    rw [← e]
    exact ih fun r hr => hW r (by rw [hx]; exact hr.trans (List.suffix_append _ _).isInfix)
  | opening ha hp _ ih => exact fun hW => .opening ha hp (ih hW)
  | consumed _ ih => exact fun hW => .consumed (ih hW)

/-- **The feed is a function** of the program and the bytes. -/
theorem Feed.det (hf₁ : Feed W G h p b x g h₁ p₁ g₁) :
    ∀ {h₂ p₂ g₂}, Feed W G h p b x g h₂ p₂ g₂ → h₁ = h₂ ∧ p₁ = p₂ ∧ g₁ = g₂ := by
  induction hf₁ with
  | hash hb =>
    intro h₂ p₂ g₂ hf₂
    cases hf₂ with
    | hash _ => exact ⟨rfl, rfl, rfl⟩
    | draw hb' _ => exact absurd hb hb'
  | done =>
    intro h₂ p₂ g₂ hf₂
    cases hf₂
    exact ⟨rfl, rfl, rfl⟩
  | absorb hx _ ih =>
    intro h₂ p₂ g₂ hf₂
    cases hf₂ with
    | absorb hx' hf' =>
      obtain rfl := List.append_cancel_left (hx.symm.trans hx')
      exact ih hf'
  | draw hb _ ih =>
    intro h₂ p₂ g₂ hf₂
    cases hf₂ with
    | hash hb' => exact absurd hb' hb
    | draw _ hf' => exact ih hf'
  | read0 _ ih =>
    intro h₂ p₂ g₂ hf₂
    cases hf₂ with
    | read0 hf' => exact ih hf'
  | read values hl hx _ ih =>
    intro h₂ p₂ g₂ hf₂
    cases hf₂ with
    | read values' hl' hx' hf' =>
      obtain ⟨e1, e2⟩ := List.append_inj (hx.symm.trans hx')
        (by rw [length_flatMap_leBytes, length_flatMap_leBytes, hl, hl'])
      obtain rfl := flatMap_leBytes_inj e1
      subst e2
      exact ih hf'
  | commit root hl hd hx _ ih =>
    intro h₂ p₂ g₂ hf₂
    cases hf₂ with
    | commit root' hl' hd' hx' hf' =>
      obtain ⟨e1, e2⟩ := List.append_inj (hx.symm.trans hx')
        (by rw [length_flatMap_leBytes, length_flatMap_leBytes, hl, hl'])
      obtain rfl := flatMap_leBytes_inj e1
      subst e2
      exact ih hf'
  | opening ha hp _ ih =>
    intro h₂ p₂ g₂ hf₂
    cases hf₂ with
    | opening ha' hp' hf' =>
      obtain rfl := Option.some.inj (ha.symm.trans ha')
      exact ih hf'
  | consumed _ ih =>
    intro h₂ p₂ g₂ hf₂
    cases hf₂ with
    | consumed hf' => exact ih hf'

/-- **A feed with no message holds the bytes the program absorbs**: any other feed of the
program holds the same. -/
theorem Feed.input_eq (hf₁ : Feed W G h p b x₁ g h₁ p₁ g₁) :
    g = none → g₁ = none → ∀ {x₂ h₂ p₂ g₂}, Feed W G h p b x₂ g h₂ p₂ g₂ → x₁ = x₂ := by
  induction hf₁ with
  | hash hb =>
    intro _ _ x₂ h₂ p₂ g₂ hf₂
    cases hf₂ with
    | hash _ => rfl
    | draw hb' _ => exact absurd hb hb'
  | done =>
    intro _ _ x₂ h₂ p₂ g₂ hf₂
    cases hf₂
    rfl
  | absorb hx _ ih =>
    intro hg hg₁ x₂ h₂ p₂ g₂ hf₂
    cases hf₂ with
    | absorb hx' hf' => rw [hx, hx', ih hg hg₁ hf']
  | draw hb _ ih =>
    intro hg hg₁ x₂ h₂ p₂ g₂ hf₂
    cases hf₂ with
    | hash hb' => exact absurd hb' hb
    | draw _ hf' => exact ih hg hg₁ hf'
  | read0 _ ih =>
    intro hg hg₁ x₂ h₂ p₂ g₂ hf₂
    cases hf₂ with
    | read0 hf' => exact ih hg hg₁ hf'
  | read values _ _ hf _ =>
    intro _ hg₁ x₂ h₂ p₂ g₂ _
    have := hf.isSome rfl
    rw [hg₁] at this
    exact absurd this (by simp)
  | commit root _ _ _ hf _ =>
    intro _ hg₁ x₂ h₂ p₂ g₂ _
    have := hf.isSome rfl
    rw [hg₁] at this
    exact absurd this (by simp)
  | opening ha hp _ ih =>
    intro hg hg₁ x₂ h₂ p₂ g₂ hf₂
    cases hf₂ with
    | opening ha' hp' hf' =>
      obtain rfl := Option.some.inj (ha.symm.trans ha')
      exact ih hg hg₁ hf'
  | consumed _ ih =>
    intro hg hg₁ x₂ h₂ p₂ g₂ hf₂
    cases hf₂ with
    | consumed hf' => exact ih hg hg₁ hf'

/-! ## The escape probability along a feed -/

section Esc

variable (ε : ℚ) (B : List KEv → Prop)

theorem kesc_absorb (h : List KEv) (s : List F) (k : KP Bool) (b : Buf) :
    kesc ε B h (.absorb s k) b = kesc ε B h k (if s.isEmpty then b else Buf.empty) := by
  simp only [kesc]

theorem kesc_draw_zero (h : List KEv) (k : UInt8 → KP Bool) {b : Buf} (hb : b.rem = 0) :
    kesc ε B h (.draw k) b
      = (∑ D : Digest, kesc ε B (h ++ [KEv.digest D.bytes]) (k (D.bytes.getD 31 0)) ⟨D.bytes, 31⟩)
        / (256 : ℚ) ^ 32 := by
  simp only [kesc, hb, ↓reduceIte]

theorem kesc_draw_ne (h : List KEv) (k : UInt8 → KP Bool) {b : Buf} (hb : b.rem ≠ 0) :
    kesc ε B h (.draw k) b = kesc ε B h (k (b.out.getD (b.rem - 1) 0)) ⟨b.out, b.rem - 1⟩ := by
  simp only [kesc, hb, ↓reduceIte]

theorem kesc_read0 (h : List KEv) (k : List F → KP Bool) (b : Buf) :
    kesc ε B h (.read 0 k) b = kesc ε B h (k []) b := by
  simp only [kesc]

theorem kesc_read (h : List KEv) (n : ℕ) (k : List F → KP Bool) (b : Buf) :
    kesc ε B h (.read (n + 1) k) b = open Classical in
      if ∀ values : List F, values.length = n + 1 →
        kesc ε B (h ++ [KEv.read values]) (k values) Buf.empty ≤ ε then 0 else 1 := by
  simp only [kesc]

theorem kesc_commit (h : List KEv) (k : List F → KP Bool) (b : Buf) :
    kesc ε B h (.commit k) b = open Classical in
      if ∀ (root : List F) (word : Word), root.length = 8 → (decode240 root).isSome →
        kesc ε B (h ++ [KEv.commit root word]) (k root) Buf.empty ≤ ε then 0 else 1 := by
  simp only [kesc]

theorem kesc_opening {h : List KEv} {root : List F} {lh i : ℕ} {pre : List F → Bool}
    (k : List F → KP Bool) (b : Buf) {leaf : List F} (ha : kanswer h root lh i = some leaf)
    (hp : pre leaf = true) :
    kesc ε B h (.opening root lh i pre k) b = kesc ε B h (k leaf) b := by
  simp only [kesc, ha, hp, ↓reduceIte]

theorem kesc_consumed (h : List KEv) (k : KP Bool) (b : Buf) :
    kesc ε B h (.consumed k) b = kesc ε B h k b := by
  simp only [kesc]

/-- At the draw of a new digest, the bytes of the last one do not matter. -/
theorem kesc_draw_empty (h : List KEv) (k : UInt8 → KP Bool) {b : Buf} (hb : b.rem = 0) :
    kesc ε B h (.draw k) b = kesc ε B h (.draw k) Buf.empty := by
  rw [kesc_draw_zero ε B h k hb, kesc_draw_zero ε B h k (b := Buf.empty) rfl]

theorem kesc_ret (h : List KEv) (a : Bool) (b : Buf) :
    kesc ε B h (.ret a) b = kesc ε B h (.ret a) Buf.empty := by
  cases a <;> simp only [kesc]

/-- **With no message, the program's escape probability is that at the end of the feed.** -/
theorem Feed.kesc_eq (hf : Feed W G h p b x g h' p' g') :
    g = none → g' = none → kesc ε B h p b = kesc ε B h' p' Buf.empty := by
  induction hf with
  | hash hb => exact fun _ _ => kesc_draw_empty ε B _ _ hb
  | done => exact fun _ _ => kesc_ret ε B _ _ _
  | absorb _ _ ih => intro hg hg'; rw [kesc_absorb]; exact ih hg hg'
  | draw hb _ ih => intro hg hg'; rw [kesc_draw_ne ε B _ _ hb]; exact ih hg hg'
  | read0 _ ih => intro hg hg'; rw [kesc_read0]; exact ih hg hg'
  | read values _ _ hf _ =>
    intro _ hg'
    have := hf.isSome rfl
    rw [hg'] at this
    exact absurd this (by simp)
  | commit root _ _ _ hf _ =>
    intro _ hg'
    have := hf.isSome rfl
    rw [hg'] at this
    exact absurd this (by simp)
  | opening ha hp _ ih => intro hg hg'; rw [kesc_opening ε B _ _ ha hp]; exact ih hg hg'
  | consumed _ ih => intro hg hg'; rw [kesc_consumed]; exact ih hg hg'

/-- **With a message, the program's escape probability is 0 or 1.** -/
theorem Feed.kesc_01 (hf : Feed W G h p b x g h' p' g') :
    g = none → g'.isSome → kesc ε B h p b = 0 ∨ kesc ε B h p b = 1 := by
  induction hf with
  | hash _ => intro hg hg'; rw [hg] at hg'; exact absurd hg' (by simp)
  | done => intro hg hg'; rw [hg] at hg'; exact absurd hg' (by simp)
  | absorb _ _ ih => intro hg hg'; rw [kesc_absorb]; exact ih hg hg'
  | draw hb _ ih => intro hg hg'; rw [kesc_draw_ne ε B _ _ hb]; exact ih hg hg'
  | read0 _ ih => intro hg hg'; rw [kesc_read0]; exact ih hg hg'
  | read values _ _ _ _ =>
    intro _ _
    rw [kesc_read]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  | commit root _ _ _ _ _ =>
    intro _ _
    rw [kesc_commit]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  | opening ha hp _ ih => intro hg hg'; rw [kesc_opening ε B _ _ ha hp]; exact ih hg hg'
  | consumed _ ih => intro hg hg'; rw [kesc_consumed]; exact ih hg hg'

end Esc

variable {ε : ℚ} {B : List KEv → Prop}

/-- **The last message's group, if doomed, escapes with probability at most `ε`.** -/
theorem Feed.kesc_le (hf : Feed W (KDoomed ε B) h p b x g h' p' g') :
    (∀ q, g = some q → q → kesc ε B h p b ≤ ε) →
    ∀ q, g' = some q → q → kesc ε B h' p' Buf.empty ≤ ε := by
  induction hf with
  | hash hb =>
    intro hyp q hq hqq
    have := hyp q hq hqq
    rwa [kesc_draw_empty ε B _ _ hb] at this
  | done =>
    intro hyp q hq hqq
    have := hyp q hq hqq
    rwa [kesc_ret] at this
  | absorb _ _ ih =>
    exact fun hyp => ih fun q hq hqq => by have := hyp q hq hqq; rwa [kesc_absorb] at this
  | draw hb _ ih =>
    exact fun hyp => ih fun q hq hqq => by
      have := hyp q hq hqq; rwa [kesc_draw_ne ε B _ _ hb] at this
  | read0 _ ih =>
    exact fun hyp => ih fun q hq hqq => by have := hyp q hq hqq; rwa [kesc_read0] at this
  | read values _ _ _ ih => exact fun _ => ih fun q hq hqq => by cases hq; exact hqq
  | commit root _ _ _ _ ih => exact fun _ => ih fun q hq hqq => by cases hq; exact hqq
  | opening ha hp _ ih =>
    exact fun hyp => ih fun q hq hqq => by
      have := hyp q hq hqq; rwa [kesc_opening ε B _ _ ha hp] at this
  | consumed _ ih =>
    exact fun hyp => ih fun q hq hqq => by have := hyp q hq hqq; rwa [kesc_consumed] at this

/-- **A doomed program's last message begins a doomed group.** -/
theorem Feed.doomed (hε : ε < 1) (hf : Feed W (KDoomed ε B) h p b x g h' p' g') :
    kesc ε B h p b ≤ ε → (∀ q, g = some q → q) → ∀ q, g' = some q → q := by
  induction hf with
  | hash _ => exact fun _ hg => hg
  | done => exact fun _ hg => hg
  | absorb _ _ ih => intro hk hg; rw [kesc_absorb] at hk; exact ih hk hg
  | draw hb _ ih => intro hk hg; rw [kesc_draw_ne ε B _ _ hb] at hk; exact ih hk hg
  | read0 _ ih => intro hk hg; rw [kesc_read0] at hk; exact ih hk hg
  | read values hl _ _ ih =>
    intro hk _
    rw [kesc_read] at hk
    split at hk
    · next hall => exact ih (hall values hl) fun q hq => by cases hq; exact hall values hl
    · exact absurd hk (not_le.mpr hε)
  | commit root hl hd _ _ ih =>
    intro hk _
    rw [kesc_commit] at hk
    split at hk
    · next hall =>
      exact ih (hall root _ hl hd) fun q hq => by cases hq; exact hall root _ hl hd
    · exact absurd hk (not_le.mpr hε)
  | opening ha hp _ ih => intro hk hg; rw [kesc_opening ε B _ _ ha hp] at hk; exact ih hk hg
  | consumed _ ih => intro hk hg; rw [kesc_consumed] at hk; exact ih hk hg

end LeanVM.Terminal
