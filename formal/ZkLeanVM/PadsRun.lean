module

public import ZkLeanVM.Pads

@[expose] public section

/-!
# Masked proofs: what the verifier's code does with the ledger

`RetZ x l s a l' s'`: from the ledger `l` and the transcript's state `s`, the masked verifier's
computation `x` may return `a`, leaving `l'` and `s'`. What `alloc`, `assertZero`, `readSealed`,
`line`, `zkSumcheck` and `finish` return and leave.
-/

namespace ZkLeanVM

open ZkStatement ZkStatement.Verifier

variable {m : Type → Type} [Monad m] [MonadSupport m] {α β : Type}

/-- `x`, from `l` and `s`, may return `a` and leave `l'` and `s'`. -/
def RetZ (x : ZkM m α) (l : Ledger) (s : State) (a : α) (l' : Ledger) (s' : State) : Prop :=
  Ret (x.run l) s (a, l') s'

theorem retZ_pure (a b : α) (l l' : Ledger) (s s' : State) :
    RetZ (pure a : ZkM m α) l s b l' s' ↔ b = a ∧ l' = l ∧ s' = s := by
  simp only [RetZ, StateT.run_pure, ret_pure, Prod.mk.injEq, and_assoc]

theorem retZ_bind (x : ZkM m α) (f : α → ZkM m β) (l l' : Ledger) (s s' : State) (b : β) :
    RetZ (x >>= f) l s b l' s'
      ↔ ∃ a l₁ s₁, RetZ x l s a l₁ s₁ ∧ RetZ (f a) l₁ s₁ b l' s' := by
  simp only [RetZ, StateT.run_bind, ret_bind]
  exact ⟨fun ⟨p, s₁, h1, h2⟩ => ⟨p.1, p.2, s₁, h1, h2⟩, fun ⟨a, l₁, s₁, h1, h2⟩ => ⟨(a, l₁), s₁, h1, h2⟩⟩

theorem retZ_lift (x : VerifierM m α) (l l' : Ledger) (s s' : State) (a : α) :
    RetZ (liftM x : ZkM m α) l s a l' s' ↔ Ret x s a s' ∧ l' = l := by
  simp only [RetZ, liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run, ret_bind,
    ret_pure, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, h, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨a, s', h, ⟨rfl, rfl⟩, rfl⟩

theorem retZ_alloc (n : ℕ) (l l' : Ledger) (s s' : State) (a : ℕ) :
    RetZ (alloc n : ZkM m ℕ) l s a l' s'
      ↔ a = l.next ∧ l' = { l with next := l.next + n } ∧ s' = s := by
  simp only [RetZ, alloc, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run,
    ret_pure, Prod.mk.injEq, and_assoc]

theorem retZ_assertZero (form : Affine) (l l' : Ledger) (s s' : State) (u : Unit) :
    RetZ (assertZero form : ZkM m Unit) l s u l' s'
      ↔ l' = { l with relations := l.relations ++ [form] } ∧ s' = s := by
  simp only [RetZ, assertZero, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.run, ret_pure, Prod.mk.injEq, true_and]

theorem retZ_get (l l' : Ledger) (s s' : State) (a : Ledger) :
    RetZ (get : ZkM m Ledger) l s a l' s' ↔ a = l ∧ l' = l ∧ s' = s := by
  simp only [RetZ, get, getThe, MonadStateOf.get, StateT.get, StateT.run, ret_pure,
    Prod.mk.injEq, and_assoc]

set_option linter.overlappingInstances false in
/-- The masked verifier's computations, from a ledger and a state. -/
instance : RetMonad (ZkM m) (Ledger × State) where
  ret := fun x ls a ls' => RetZ x ls.1 ls.2 a ls'.1 ls'.2
  ret_pure := fun a b s s' => by
    rw [retZ_pure]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, Prod.ext h2 h3⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 ▸ rfl, h2 ▸ rfl⟩⟩
  ret_bind := fun x f s b s' => by
    rw [retZ_bind]
    exact ⟨fun ⟨a, l₁, s₁, h1, h2⟩ => ⟨a, (l₁, s₁), h1, h2⟩,
      fun ⟨a, ls, h1, h2⟩ => ⟨a, ls.1, ls.2, h1, h2⟩⟩
  pure_eq := fun _ => rfl

/-- A loop whose body always continues, each pass a step of `Step` on the value and the ledger
that keeps the states' invariant `I`: the steps along the list, and the invariant. -/
theorem retZ_forIn_list {γ : Type} (f : γ → β → ZkM m (ForInStep β)) (I : State → Prop)
    (Step : γ → β × Ledger → β × Ledger → Prop)
    (hf : ∀ x r l s r' l' s', I s → RetZ (f x r) l s r' l' s' →
      I s' ∧ ∃ r'', r' = ForInStep.yield r'' ∧ Step x (r, l) (r'', l')) :
    ∀ (lst : List γ) (init : β) (l : Ledger) (s : State) (b : β) (l' : Ledger) (s' : State),
      I s → RetZ (forIn lst init f) l s b l' s' → I s' ∧ IterOn Step lst (init, l) (b, l')
  | [], init, l, s, b, l', s', hs, h => by
    rw [List.forIn_nil, retZ_pure] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hs, IterOn.nil _⟩
  | x :: lst, init, l, s, b, l', s', hs, h => by
    rw [List.forIn_cons, retZ_bind] at h
    obtain ⟨r', l₁, s₁, hbody, hrest⟩ := h
    obtain ⟨hs₁, r'', rfl, hstep⟩ := hf x init l s r' l₁ s₁ hs hbody
    obtain ⟨hs', hiter⟩ := retZ_forIn_list f I Step hf lst r'' l₁ s₁ b l' s' hs₁ hrest
    exact ⟨hs', IterOn.cons hstep hiter⟩

variable (π : List F → m (List F)) (hπ : PermWF π)

include hπ in
theorem ret_nextEF {s s' : State} {x : EF} (h : Ret (nextEF π) s x s') (hs : WF s) : WF s' := by
  unfold nextEF at h
  rw [ret_bind] at h
  obtain ⟨l, s₁, hl, hmatch⟩ := h
  have hs₁ := (ret_nextEFs π hπ hl).2 hs
  split at hmatch
  · rw [ret_pure] at hmatch
    rw [hmatch.2]; exact hs₁
  · exact absurd hmatch (not_ret_failure _ _ _)

include hπ in
/-- **What `readSealed` returns**: what was sent, less a pad. -/
theorem retZ_readSealed {l l' : Ledger} {s s' : State} {a : Affine}
    (h : RetZ (readSealed π) l s a l' s') :
    (WF s → WF s') ∧ l'.relations = l.relations ∧ ∃ sent : EF, a = ⟨sent, [(l.next, 0 - 1)]⟩ := by
  unfold readSealed at h
  simp only [retZ_bind, retZ_alloc, retZ_lift, retZ_pure] at h
  obtain ⟨_, _, _, ⟨rfl, rfl, rfl⟩, sent, _, _, ⟨hsent, rfl⟩, rfl, rfl, rfl⟩ := h
  exact ⟨ret_nextEF π hπ hsent, rfl, sent, rfl⟩

include hπ in
/-- **What `line` returns**: the forms of `lineForms`, on coefficients, a challenge and values
read; no check is added. -/
theorem retZ_line {len degree : ℕ} {f : List EF → EF} {l l' : Ledger} {s s' : State}
    {out : List Affine × Affine} (h : RetZ (line π len degree f) l s out l' s') (hs : WF s) :
    WF s' ∧ l'.relations = l.relations ∧ ∃ (sent : List EF) (t : EF) (w : List EF),
      sent.length = degree ∧ w.length = len
        ∧ out = lineForms l.next (l.next + len) sent.length f sent t w := by
  unfold line at h
  simp only [retZ_bind, retZ_alloc, retZ_lift, retZ_pure, ret_bind, ret_pure] at h
  obtain ⟨_, _, _, ⟨rfl, rfl, rfl⟩, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨sent, t, w⟩, _, _,
    ⟨⟨sent', s₁, hsent, t', s₂, ht, w', s₃, hw, heq, rfl⟩, rfl⟩, rfl, rfl, rfl⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  obtain ⟨hsentLen, hwf₁⟩ := ret_nextEFs π hπ hsent
  have hs₂ := ret_sampleEF π hπ ht (hwf₁ hs)
  obtain ⟨hwLen, hwf₃⟩ := ret_nextEFs π hπ hw
  exact ⟨hwf₃ hs₂, rfl, sent, t, w, hsentLen, hwLen, by rw [hsentLen]; rfl⟩

include hπ in
/-- **What `zkSumcheck` does**: a plain sumcheck's checks on a value read, after a challenge
`eps` that is not zero; the check that the value is `eps` times the claim plus the mask's sum is
added; the form returned is the last value unmasked. -/
theorem retZ_zkSumcheck {n degree : ℕ} {claim : Affine} {l l' : Ledger} {s s' : State}
    {out : List EF × Affine} (h : RetZ (zkSumcheck π n degree claim) l s out l' s') :
    WF s' ∧ ∃ (eps value last : EF) (rounds : List (List EF × EF)), 0 < n ∧ eps ≠ 0
      ∧ rounds.length = n ∧ (∀ r ∈ rounds, r.1.length = degree + 1)
      ∧ sumcheckClaim value rounds = some last
      ∧ out = (rounds.map (·.2), unmask l.next degree eps (rounds.map (·.2)) last)
      ∧ l'.relations = l.relations ++ [Affine.combine
          [(eps, claim), (1, maskSum l.next n degree), (0 - value, Affine.const 1)]] := by
  unfold zkSumcheck at h
  simp only [retZ_bind, retZ_alloc, retZ_lift, retZ_pure, retZ_assertZero, ret_bind, ret_pure,
    ret_require] at h
  obtain ⟨_, _, _, ⟨rfl, rfl, rfl⟩, ⟨eps, value, point, last⟩, _, _,
    ⟨⟨_, _, ⟨hn, rfl⟩, _, s₁, hdup, eps', s₂, heps, value', s₃, hvalue, ⟨point', last'⟩, s₄, hsc,
      _, _, ⟨hne, rfl⟩, heq, rfl⟩, rfl⟩, _, _, _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hs₂ := ret_sampleEF π hπ heps (ret_observe π hπ hdup)
  have hs₃ := ret_nextEF π hπ hvalue hs₂
  obtain ⟨hs₄, rounds, hrounds, hshape, hclaim, rfl⟩ := ret_verifySumcheck π hπ hsc
  replace hs₄ := hs₄ hs₃
  exact ⟨hs₄, eps, value, last, rounds, of_decide_eq_true hn, by simpa using hne, hrounds, hshape,
    hclaim, rfl, rfl⟩

/-- **What `finish` returns**: the covector and the target of `finishOut`, on a challenge; the
ledger is left as it was. -/
theorem retZ_finish {l l' : Ledger} {s s' : State} {out : List EF × EF}
    (h : RetZ (finish π) l s out l' s') :
    l' = l ∧ ∃ eta : EF, out = ((finishOut l eta).1.toList, (finishOut l eta).2) := by
  unfold finish at h
  simp only [retZ_bind, retZ_lift, retZ_pure, retZ_get] at h
  obtain ⟨eta, _, _, ⟨_, rfl⟩, _, _, _, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, eta, rfl⟩

end ZkLeanVM
