module

public import LeanVM.Hiding.Relational
public import LeanVM.Hiding.Chain

@[expose] public section

/-!
# The verifier's sponge, call by call

The verifier's transcript is a duplex sponge on the permutation. A message of eight elements
overwrites the rate and the state is permuted; a challenge is the rate of the state just permuted.
Proof of work permutes the capacity and nonces `0, 1, …` until the rate's first element has `bits`
low zero bits.

These are the pieces the programming of the sponge is made of: one call against a uniform state
kept apart (`ex_call`), proof of work so compared (`ex_search`), the ideal run going wrong (`Bad`),
and the capacities drawn last meeting the table only by chance (`ex_bad_caps`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs

variable {α β : Type}


/-- A computation of coins as a computation of the model. -/
def liftC : Coins α → Comp α
  | .pure a => .pure a
  | .query n k => .query (.coin n) fun i => liftC (k i)

theorem ex_run_liftC_bind (c : Coins β) (k : β → Comp α) (E : Edges) (g : α × Edges → ℚ) :
    Ex (((liftC c >>= k).interp lazyPermutation).run E) g
      = Ex c fun b => Ex (((k b).interp lazyPermutation).run E) g := by
  induction c with
  | pure b =>
    show Ex (((k b).interp lazyPermutation).run E) g = Ex (Free.pure b : Coins β) _
    exact (ex_pure' b (fun b => Ex (((k b).interp lazyPermutation).run E) g)).symm
  | query n k' ih =>
    show Ex (((Free.query (.coin n) fun i => liftC (k' i) >>= k : Comp α).interp
      lazyPermutation).run E) g = Ex (coin n >>= k') _
    rw [ex_run_query, ex_lazy_coin, ex_bind]
    exact congrArg (Ex (coin n)) (funext fun i => ih i)

/-- The rate of a state. -/
def rateS (y : PoseidonState) : Half := (splitEquiv y).2

/-- A nonce as a message: the nonce, then zeros. -/
def nonceHalf (n : ℕ) : Half := fun i => if i.val = 0 then natToF n else 0

/-- The state with capacity `a` and rate `r`. -/
def mkState (a r : Half) : PoseidonState := splitEquiv.symm (a, r)

/-- A state's capacity. -/
def capS (y : PoseidonState) : Half := (splitEquiv y).1

/-- Whether the rate's first element has `bits` low zero bits. -/
def found (bits : ℕ) (y : PoseidonState) : Bool := (rateS y ⟨0, by decide⟩).val % 2 ^ bits == 0

/-- Proof of work on the permutation from the capacity `a`, from the nonce `n`, with `fuel` nonces
left: the nonce found and the capacity it leads to, or nothing when every nonce fails, where the
prover stops. -/
def searchR (a : Half) (bits : ℕ) : ℕ → ℕ → Comp (Option (ℕ × Half))
  | _, 0 => pure none
  | n, fuel + 1 => .query (.permutation (.forward (mkState a (nonceHalf n)))) fun y =>
      if found bits y then pure (some (n, capS y)) else searchR a bits (n + 1) fuel

/-- Proof of work on uniform states, each kept in `H`. -/
noncomputable def searchC (a : Half) (bits : ℕ) :
    ℕ → ℕ → Edges → Coins (Option (ℕ × Half) × Edges)
  | _, 0, H => pure (none, H)
  | n, fuel + 1, H => anyState >>= fun y =>
      if found bits y then pure (some (n, capS y), (mkState a (nonceHalf n), y) :: H)
      else searchC a bits (n + 1) fuel ((mkState a (nonceHalf n), y) :: H)

/-! ## What the comparison may run into -/

/-- A sponge call on `x`, then `rest`: `1` if `x` is already in the table or in `H`; otherwise the
chance that its fresh answer is a state already used, then `rest`. -/
noncomputable def callErr (x : PoseidonState) (E H : Edges) (rest : ℚ) : ℚ :=
  if x ∈ E.map Prod.fst ∨ x ∈ H.map Prod.fst then 1
  else (E.length + H.length) / stateCount + rest

theorem callErr_nonneg (x : PoseidonState) (E H : Edges) {rest : ℚ} (hr : 0 ≤ rest) :
    0 ≤ callErr x E H rest := by
  unfold callErr
  split
  · exact zero_le_one
  · positivity

/-- `callErr` over proof of work, then `cont`. -/
noncomputable def searchErr (a : Half) (bits : ℕ) (E : Edges)
    (cont : Option (ℕ × Half) → Edges → ℚ) : ℕ → ℕ → Edges → ℚ
  | _, 0, H => cont none H
  | n, fuel + 1, H => callErr (mkState a (nonceHalf n)) E H <| Ex anyState fun y =>
      if found bits y then cont (some (n, capS y)) ((mkState a (nonceHalf n), y) :: H)
      else searchErr a bits E cont (n + 1) fuel ((mkState a (nonceHalf n), y) :: H)

theorem searchErr_nonneg (a : Half) (bits : ℕ) (E : Edges)
    {cont : Option (ℕ × Half) → Edges → ℚ} (hcont : ∀ r H, 0 ≤ cont r H) :
    ∀ fuel n H, 0 ≤ searchErr a bits E cont n fuel H
  | 0, n, H => hcont none H
  | fuel + 1, n, H => by
    rw [searchErr]
    refine callErr_nonneg _ _ _ (ex_nonneg anyState fun y => ?_)
    split
    · exact hcont _ _
    · exact searchErr_nonneg a bits E hcont fuel (n + 1) _

/-! ## One call of the sponge -/

theorem length_le_of_splits {E₁ E₂ H : Edges} (hi : Inj E₁) (hs : Splits E₁ E₂ H) :
    E₁.length ≤ E₂.length + H.length := by
  have hnd : E₁.Nodup := hi.1.of_map _
  rw [← List.toFinset_card_of_nodup hnd]
  calc E₁.toFinset.card ≤ (E₂.toFinset ∪ H.toFinset).card := Finset.card_le_card fun p hp => by
        rw [List.mem_toFinset] at hp
        rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
        exact (hs p).mp hp
    _ ≤ E₂.toFinset.card + H.toFinset.card := Finset.card_union_le _ _
    _ ≤ E₂.length + H.length := Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)

theorem splits_cons_right {E₁ E₂ H : Edges} (hs : Splits E₁ E₂ H) (e : PoseidonState × PoseidonState) :
    Splits (e :: E₁) E₂ (e :: H) := fun p => by
  rw [List.mem_cons, List.mem_cons, hs p]
  tauto

/-- A sponge call on the permutation, against a uniform state kept apart. -/
theorem ex_call (x : PoseidonState) {E₁ E₂ H : Edges} (hi₁ : Inj E₁) (hs : Splits E₁ E₂ H)
    {G₁ : PoseidonState → Edges → ℚ} {G₂ b : PoseidonState → ℚ}
    (hG₁ : ∀ y E, 0 ≤ G₁ y E ∧ G₁ y E ≤ 1) (hG₂ : ∀ y, 0 ≤ G₂ y ∧ G₂ y ≤ 1) (hb : ∀ y, 0 ≤ b y)
    (h : x ∉ E₁.map Prod.fst → ∀ y, y ∉ E₁.map Prod.snd → |G₁ y ((x, y) :: E₁) - G₂ y| ≤ b y) :
    |Ex (lazyPermutation (.permutation (.forward x)) E₁) (fun p => G₁ p.1 p.2) - Ex anyState G₂|
      ≤ callErr x E₂ H (Ex anyState b) := by
  have hlen := length_le_of_splits hi₁ hs
  have hreal := ex_unit (lazyPermutation (.permutation (.forward x)) E₁) fun p => hG₁ p.1 p.2
  have hideal := ex_unit anyState hG₂
  have hbn := ex_nonneg anyState hb
  have hone : |Ex (lazyPermutation (.permutation (.forward x)) E₁) (fun p => G₁ p.1 p.2)
      - Ex anyState G₂| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  unfold callErr
  split
  · exact hone
  next hbad =>
  have hx : x ∉ E₁.map Prod.fst := fun hx => hbad ((splits_fst hs).2 x hx)
  have hl0 : (0 : ℚ) ≤ (E₂.length + H.length) / stateCount := by positivity
  by_cases hl : stateCount ≤ E₁.length
  · have : (1 : ℚ) ≤ (E₂.length + H.length) / stateCount := by
      rw [le_div_iff₀ stateCount_pos']
      have : (stateCount : ℚ) ≤ E₂.length + H.length := by exact_mod_cast hl.trans hlen
      linarith
    linarith
  rw [not_le] at hl
  rw [lazy_forward_none (lookup_eq_none.mpr hx), ex_map]
  have hstep := fresh_step (used₁ := E₁.map Prod.snd) (used₂ := []) (N := 0)
    (X := E₁.map Prod.snd) (g₁ := fun y => G₁ y ((x, y) :: E₁)) (g₂ := G₂) (b := b)
    (by simp) (fun s hs => Or.inr hs) (by simp) (by rw [List.length_map]; omega)
    (fun y => hG₁ _ _) hG₂ hb (fun y hy => h hx y hy)
  rw [show (freshState [] : Coins PoseidonState) = anyState from rfl] at hstep
  simp only [List.length_map, Nat.cast_zero, sub_zero] at hstep
  rw [Function.comp_def]
  refine hstep.trans ?_
  have : (E₁.length : ℚ) / stateCount ≤ (E₂.length + H.length) / stateCount := by
    apply div_le_div_of_nonneg_right _ stateCount_pos'.le
    exact_mod_cast hlen
  linarith

/-! ## Proof of work -/

/-- Proof of work on the permutation against proof of work on uniform states kept apart. -/
theorem ex_search (a : Half) (bits : ℕ) (E₂ : Edges) (L : ℕ)
    {g₁ : Option (ℕ × Half) → Edges → ℚ} {g₂ : Option (ℕ × Half) × Edges → ℚ}
    (hg₁ : ∀ r E, 0 ≤ g₁ r E ∧ g₁ r E ≤ 1) (hg₂ : ∀ p, 0 ≤ g₂ p ∧ g₂ p ≤ 1)
    {cont : Option (ℕ × Half) → Edges → ℚ} (hcont : ∀ r H, 0 ≤ cont r H)
    (hend : ∀ r E₁ H, Inj E₁ → Splits E₁ E₂ H → H.length ≤ L → |g₁ r E₁ - g₂ (r, H)| ≤ cont r H) :
    ∀ (fuel n : ℕ) (E₁ H : Edges), Inj E₁ → Splits E₁ E₂ H → H.length + fuel ≤ L →
      |Ex (((searchR a bits n fuel).interp lazyPermutation).run E₁) (fun p => g₁ p.1 p.2)
        - Ex (searchC a bits n fuel H) g₂| ≤ searchErr a bits E₂ cont n fuel H := by
  intro fuel
  induction fuel with
  | zero =>
    intro n E₁ H hi₁ hs hL
    rw [searchErr, searchR.eq_1, searchC.eq_1, ex_pure']
    erw [ex_run_pure]
    exact hend none E₁ H hi₁ hs (by omega)
  | succ fuel ih =>
    intro n E₁ H hi₁ hs hL
    rw [searchErr, searchR.eq_2, searchC.eq_2, ex_run_query, ex_bind]
    have hb : ∀ y, 0 ≤ (if found bits y = true then
        cont (some (n, capS y)) ((mkState a (nonceHalf n), y) :: H)
        else searchErr a bits E₂ cont (n + 1) fuel ((mkState a (nonceHalf n), y) :: H)) := by
      intro y
      split
      · exact hcont _ _
      · exact searchErr_nonneg a bits E₂ hcont fuel (n + 1) _
    exact ex_call (mkState a (nonceHalf n)) hi₁ hs
      (G₁ := fun y E => Ex ((Free.interp lazyPermutation
        (if found bits y = true then pure (some (n, capS y)) else searchR a bits (n + 1) fuel)).run E)
          fun p => g₁ p.1 p.2)
      (G₂ := fun y => Ex (if found bits y = true then
          pure (some (n, capS y), (mkState a (nonceHalf n), y) :: H)
        else searchC a bits (n + 1) fuel ((mkState a (nonceHalf n), y) :: H)) g₂)
      (fun y E => ex_unit _ fun p => hg₁ p.1 p.2) (fun y => ex_unit _ fun p => hg₂ p) hb
      (fun hx y hy => by
        have hi' := inj_cons hi₁ hx hy
        have hs' := splits_cons_right hs (mkState a (nonceHalf n), y)
        cases hfy : found bits y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (n + 1) _ _ hi' hs' (by rw [List.length_cons]; omega)
        · simp only [↓reduceIte, ex_pure']
          erw [ex_run_pure]
          exact hend _ _ _ hi' hs' (by rw [List.length_cons]; omega))

theorem div_le_div_sub {a : ℚ} (ha : 0 ≤ a) {M N : ℕ} (hMN : M ≤ N) (hN : N < stateCount) :
    a / ((stateCount : ℚ) - M) ≤ a / ((stateCount : ℚ) - N) := by
  have h1 : (N : ℚ) < stateCount := by exact_mod_cast hN
  have h2 : (M : ℚ) ≤ N := by exact_mod_cast hMN
  exact div_le_div_of_nonneg_left ha (by linarith) (by linarith)

theorem query_bind {β : Type} (q : Query) (k : q.Answer → Comp β) (D : β → Comp α) :
    (Free.query q k >>= D : Comp α) = Free.query q fun y => k y >>= D := rfl

/-! ## What the error comes to: the ideal run going wrong -/

/-- The ideal run went wrong: an edge of the table meets `H`, or two edges of `H` share an
input. -/
def Bad (H E : Edges) : Prop :=
  (∃ e ∈ E, e.1 ∈ H.map Prod.fst ∨ e.2 ∈ H.map Prod.snd) ∨ ¬(H.map Prod.fst).Nodup

theorem bad_cons {H E : Edges} (h : Bad H E) (e : PoseidonState × PoseidonState) :
    Bad (e :: H) E := by
  rcases h with ⟨e', he', h'⟩ | h
  · refine Or.inl ⟨e', he', ?_⟩
    simp only [List.map_cons, List.mem_cons]
    tauto
  · refine Or.inr fun hn => h ?_
    rw [List.map_cons] at hn
    exact hn.of_cons

theorem bad_mono {H E E' : Edges} (h : Bad H E) (hsub : ∀ e ∈ E, e ∈ E') : Bad H E' := by
  rcases h with ⟨e, he, h⟩ | h
  · exact Or.inl ⟨e, hsub e he, h⟩
  · exact Or.inr h

/-- A sponge input already in the table or in `H` goes wrong once its edge joins `H`. -/
theorem bad_call {x y : PoseidonState} {H E : Edges}
    (h : x ∈ E.map Prod.fst ∨ x ∈ H.map Prod.fst) : Bad ((x, y) :: H) E := by
  rcases h with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨e, he, Or.inl (by simp)⟩
  · refine Or.inr fun hn => ?_
    rw [List.map_cons, List.nodup_cons] at hn
    exact hn.1 h

/-- A query that reads an edge of `H` leaves an edge that meets `H`. -/
theorem bad_of_hits {H E E' : Edges} {q : Query} {r : q.Answer} (hq : Hits H q)
    (hs : StepTo q E r E') : Bad H E' := by
  have hans := (stepTo_facts hs).1
  cases q with
  | coin n => exact hq.elim
  | permutation pq =>
    cases pq with
    | forward x => exact Or.inl ⟨(x, r), hans, Or.inl hq⟩
    | inverse y => exact Or.inl ⟨(r, y), hans, Or.inr hq⟩

/-- `1` lies below a mean of values that are at least `1` wherever the computation may go. -/
theorem one_le_ex (c : Coins α) {f : α → ℚ} (h : ∀ a, May c a → 1 ≤ f a) : 1 ≤ Ex c f :=
  (ex_const c 1).symm.le.trans (ex_mono_may c h)

/-- The chance of reading an edge of `H` comes to that of ending with an edge that meets it. -/
theorem hitPrB_le (H : Edges) (β : α → Edges → ℚ) (k : Comp α) :
    ∀ E, hitPrB H β k E ≤ Ex ((k.interp lazyPermutation).run E)
      (fun p => max (ind (Bad H p.2)) (β p.1 p.2)) := by
  induction k with
  | pure a =>
    intro E
    rw [hitPrB.eq_1]
    erw [ex_run_pure]
    exact le_max_right _ _
  | query q k ih =>
    intro E
    rw [hitPrB.eq_2, ex_run_query]
    split
    next hq =>
      refine one_le_ex _ fun p hp => one_le_ex _ fun r hr => ?_
      rw [ind_of (bad_mono (bad_of_hits hq hp) (runs_sub (k p.1) hr))]
      exact le_max_left _ _
    · exact ex_mono _ fun p => ih p.1 p.2

/-- Proof of work keeps an ideal run that went wrong wrong. -/
theorem searchC_bad (a : Half) (bits : ℕ) {E : Edges} :
    ∀ fuel n H, Bad H E → ∀ r, May (searchC a bits n fuel H) r → Bad r.2 E
  | 0, n, H, hb, r, hr => by
    rw [searchC.eq_1, may_pure] at hr
    rw [hr]
    exact hb
  | fuel + 1, n, H, hb, r, hr => by
    rw [searchC.eq_2, may_bind] at hr
    obtain ⟨y, -, hr⟩ := hr
    split at hr
    · rw [may_pure] at hr
      rw [hr]
      exact bad_cons hb _
    · exact searchC_bad a bits fuel (n + 1) _ (bad_cons hb _) r hr

theorem searchErr_le (a : Half) (bits : ℕ) (E : Edges) (L : ℕ)
    {cont contB : Option (ℕ × Half) → Edges → ℚ} (hbad : ∀ r H, Bad H E → 1 ≤ contB r H)
    (hc : ∀ r H, H.length ≤ L → cont r H ≤ contB r H) :
    ∀ fuel n H, H.length + fuel ≤ L →
      searchErr a bits E cont n fuel H
        ≤ Ex (searchC a bits n fuel H) (fun r => contB r.1 r.2)
          + fuel * ((E.length + L) / stateCount) := by
  have hδ : (0 : ℚ) ≤ (E.length + L) / stateCount := by positivity
  intro fuel
  induction fuel with
  | zero =>
    intro n H hL
    rw [searchErr.eq_1, searchC.eq_1, ex_pure']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact hc none H (by omega)
  | succ fuel ih =>
    intro n H hL
    rw [searchErr.eq_2, searchC.eq_2, ex_bind]
    unfold callErr
    split
    next hx =>
      have : 1 ≤ Ex anyState fun y => Ex (if found bits y = true then
          pure (some (n, capS y), (mkState a (nonceHalf n), y) :: H)
          else searchC a bits (n + 1) fuel ((mkState a (nonceHalf n), y) :: H))
            fun r => contB r.1 r.2 := by
        refine one_le_ex _ fun y _ => ?_
        split
        · rw [ex_pure']
          exact hbad _ _ (bad_call hx)
        · exact one_le_ex _ fun r hr => hbad _ _
            (searchC_bad a bits fuel (n + 1) _ (bad_call hx) r hr)
      have : (0 : ℚ) ≤ ((fuel + 1 : ℕ) : ℚ) * ((E.length + L) / stateCount) := by positivity
      linarith
    · have hstep : ((E.length + H.length : ℕ) : ℚ) / stateCount ≤ (E.length + L) / stateCount := by
        apply div_le_div_of_nonneg_right _ stateCount_pos'.le
        have : (H.length : ℚ) ≤ L := by exact_mod_cast (show H.length ≤ L by omega)
        push_cast
        linarith
      have hrest : (Ex anyState fun y => if found bits y = true then
            cont (some (n, capS y)) ((mkState a (nonceHalf n), y) :: H)
          else searchErr a bits E cont (n + 1) fuel ((mkState a (nonceHalf n), y) :: H))
          ≤ (Ex anyState fun y => Ex (if found bits y = true then
              pure (some (n, capS y), (mkState a (nonceHalf n), y) :: H)
              else searchC a bits (n + 1) fuel ((mkState a (nonceHalf n), y) :: H))
                fun r => contB r.1 r.2) + fuel * ((E.length + L) / stateCount) := by
        rw [← ex_add_const]
        refine ex_mono _ fun y => ?_
        split
        · rw [ex_pure']
          have := hc (some (n, capS y)) ((mkState a (nonceHalf n), y) :: H)
            (by rw [List.length_cons]; omega)
          have : (0 : ℚ) ≤ fuel * ((E.length + L) / stateCount) := by positivity
          linarith
        · exact ih (n + 1) _ (by rw [List.length_cons]; omega)
      push_cast at hstep ⊢
      linarith

/-! ## Drawing the capacities last

In the ideal run, nothing the prover sees depends on the capacities of the sponge's states. So the
run may draw their rates only, and the capacities once it is over. -/

theorem capS_mkState (a r : Half) : capS (mkState a r) = a := by simp [capS, mkState]

theorem rateS_mkState (a r : Half) : rateS (mkState a r) = r := by simp [rateS, mkState]

theorem found_mkState (bits : ℕ) (a : Half) (v : PoseidonState) :
    found bits (mkState a (rateS v)) = found bits v := by
  simp only [found, rateS_mkState]

theorem mkState_inj {a a' r r' : Half} (h : mkState a r = mkState a' r') : a = a' ∧ r = r' := by
  have := congrArg splitEquiv h
  simp only [mkState, Equiv.apply_symm_apply, Prod.mk.injEq] at this
  exact this

/-- A uniform state is the capacity of one uniform state and the rate of another. -/
theorem ex_any_mk (g : PoseidonState → ℚ) :
    Ex anyState g = Ex anyState fun u => Ex anyState fun v => g (mkState (capS u) (rateS v)) :=
  ex_anyState_split g

/-- A sponge call of the ideal run without its answer's capacity: the input's rate, the answer's
rate, and whether the answer's capacity is the next input's. -/
abbrev Step := Half × Half × Bool

/-- `n` uniform states, whose capacities stand for those of the answers. -/
noncomputable def statesC : ℕ → Coins (List PoseidonState)
  | 0 => pure []
  | n + 1 => anyState >>= fun u => statesC n >>= fun us => pure (u :: us)

/-- The edges of the steps `st` from the capacity `a`, the answers' capacities those of `us`,
newest first; and the capacity they reach. -/
def stepEdges : Half → List Step → List PoseidonState → Half × Edges
  | a, [], _ => (a, [])
  | a, _ :: _, [] => (a, [])
  | a, (c, r, link) :: st, u :: us =>
      ((stepEdges (if link then capS u else a) st us).1,
        (stepEdges (if link then capS u else a) st us).2 ++ [(mkState a c, mkState (capS u) r)])

/-- Proof of work on uniform rates: the nonce found, if any, and its steps. -/
noncomputable def searchS (bits : ℕ) : ℕ → ℕ → Coins (Option ℕ × List Step)
  | _, 0 => pure (none, [])
  | n, fuel + 1 => anyState >>= fun v =>
      if found bits v then pure (some n, [(nonceHalf n, rateS v, true)])
      else searchS bits (n + 1) fuel >>= fun r => pure (r.1, (nonceHalf n, rateS v, false) :: r.2)

theorem ex_congr_may (c : Coins α) {f g : α → ℚ} (h : ∀ a, May c a → f a = g a) :
    Ex c f = Ex c g :=
  le_antisymm (ex_mono_may c fun a ha => (h a ha).le) (ex_mono_may c fun a ha => (h a ha).ge)

theorem ex_run_pure' (a : α) (E : Edges) (g : α × Edges → ℚ) :
    Ex (((pure a : Comp α).interp lazyPermutation).run E) g = g (a, E) :=
  ex_run_pure a E g

theorem ex_statesC_succ (n : ℕ) (F : List PoseidonState → ℚ) :
    Ex (statesC (n + 1)) F = Ex anyState fun u => Ex (statesC n) fun us => F (u :: us) := by
  rw [statesC.eq_2, ex_bind]
  simp only [ex_bind, ex_pure']

theorem may_statesC_length : ∀ (n : ℕ) (us : List PoseidonState), May (statesC n) us →
    us.length = n
  | 0, us, h => by rw [statesC.eq_1, may_pure] at h; rw [h]; rfl
  | n + 1, us, h => by
    rw [statesC.eq_2, may_bind] at h
    obtain ⟨u, -, h⟩ := h
    rw [may_bind] at h
    obtain ⟨us', hus', h⟩ := h
    rw [may_pure] at h
    rw [h, List.length_cons, may_statesC_length n us' hus']

theorem ex_statesC_append : ∀ (m k : ℕ) (F : List PoseidonState → ℚ),
    Ex (statesC (m + k)) F = Ex (statesC m) fun us => Ex (statesC k) fun us' => F (us ++ us')
  | 0, k, F => by
    rw [Nat.zero_add, statesC.eq_1, ex_pure']
    rfl
  | m + 1, k, F => by
    rw [show m + 1 + k = (m + k) + 1 by omega, ex_statesC_succ, ex_statesC_succ]
    congr 1
    funext u
    rw [ex_statesC_append m k]
    rfl

theorem stepEdges_append (a : Half) : ∀ (st st' : List Step) (us us' : List PoseidonState),
    us.length = st.length →
    stepEdges a (st ++ st') (us ++ us') =
      ((stepEdges (stepEdges a st us).1 st' us').1,
        (stepEdges (stepEdges a st us).1 st' us').2 ++ (stepEdges a st us).2)
  | [], st', [], us', _ => by simp [stepEdges]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | (c, r, link) :: st, st', u :: us, us', h => by
    simp only [List.cons_append, stepEdges]
    rw [stepEdges_append _ st st' us us' (by simpa using h), List.append_assoc]

/-- Proof of work on uniform states is proof of work on uniform rates, with the capacities
drawn after. -/
theorem ex_searchC_factor (a : Half) (bits : ℕ) (F : Option (ℕ × Half) → Edges → ℚ) :
    ∀ fuel n H, Ex (searchC a bits n fuel H) (fun r => F r.1 r.2)
      = Ex (searchS bits n fuel) fun r => Ex (statesC r.2.length) fun us =>
          F (r.1.map fun m => (m, (stepEdges a r.2 us).1)) ((stepEdges a r.2 us).2 ++ H)
  | 0, n, H => by
    rw [searchC.eq_1, searchS.eq_1, ex_pure', ex_pure']
    simp [statesC, ex_pure', stepEdges]
  | fuel + 1, n, H => by
    rw [searchC.eq_2, searchS.eq_2, ex_bind, ex_bind, ex_any_mk, ex_comm]
    refine congrArg (Ex anyState) (funext fun v => ?_)
    simp only [found_mkState, capS_mkState]
    by_cases hf : found bits v = true
    · simp only [hf, ↓reduceIte, ex_pure', List.length_cons, List.length_nil, Nat.zero_add,
        ex_statesC_succ, statesC.eq_1, stepEdges, Option.map, List.nil_append,
        List.singleton_append]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, ex_bind, ex_pure', List.length_cons,
        ex_statesC_succ]
      simp only [ex_searchC_factor a bits F fuel (n + 1)]
      rw [ex_comm]
      refine congrArg (Ex _) (funext fun r => congrArg (Ex anyState) (funext fun u =>
        congrArg (Ex _) (funext fun us => ?_)))
      simp only [stepEdges, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
        List.singleton_append]

/-! ## The capacities keep the ideal run from going wrong -/

/-- A uniform state's capacity lies in `L` with chance at most `|L| / P^8`. -/
theorem ex_cap_mem (L : List Half) :
    Ex anyState (fun u => ind (capS u ∈ L)) ≤ L.length / (P : ℚ) ^ 8 := by
  refine (ex_mono anyState fun u => ind_mono (q := stepInput u 0 ∈ L.map (mkState · 0))
    fun h => List.mem_map.mpr ⟨capS u, h, rfl⟩).trans ?_
  have := ex_any_step_mem 0 (L.map (mkState · 0))
  rwa [List.length_map] at this

/-- The input rates of the leading block: the steps up to the first whose answer's capacity
carries on. -/
def leadRates : List Step → List Half
  | [] => []
  | (c, _, link) :: st => c :: if link then [] else leadRates st

/-- Within each block, the input rates differ. -/
def StepsOk : List Step → Prop
  | [] => True
  | (c, _, link) :: st => (link = false → c ∉ leadRates st) ∧ StepsOk st

/-- An input of the leading block from the capacity `a` already in the table or in `Hacc`. -/
def BlockHit (a : Half) (st : List Step) (Hacc E : Edges) : Prop :=
  ∃ c ∈ leadRates st, mkState a c ∈ E.map Prod.fst ∨ mkState a c ∈ Hacc.map Prod.fst

/-- One step of the edges goes wrong only if the run had, or by its answer's capacity. -/
theorem bad_step {a c r : Half} {link : Bool} {st : List Step} {u : PoseidonState} {Hacc E : Edges}
    (hok : link = false → c ∉ leadRates st)
    (h : Bad ((mkState a c, mkState (capS u) r) :: Hacc) E
      ∨ BlockHit (if link then capS u else a) st ((mkState a c, mkState (capS u) r) :: Hacc) E) :
    (Bad Hacc E ∨ BlockHit a ((c, r, link) :: st) Hacc E)
      ∨ capS u ∈ E.map (capS ∘ Prod.snd)
      ∨ (link = true ∧ capS u ∈ a :: (E.map Prod.fst ++ Hacc.map Prod.fst).map capS) := by
  have hlead : c ∈ leadRates ((c, r, link) :: st) := by simp [leadRates]
  rcases h with (⟨e, he, h⟩ | h) | ⟨c', hc', h⟩
  · simp only [List.map_cons, List.mem_cons] at h
    rcases h with (h | h) | (h | h)
    · exact Or.inl (Or.inr ⟨c, hlead, Or.inl (List.mem_map.mpr ⟨e, he, by simpa using h⟩)⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨e, he, Or.inl h⟩))
    · refine Or.inr (Or.inl (List.mem_map.mpr ⟨e, he, ?_⟩))
      simp only [Function.comp_apply, h, capS_mkState]
    · exact Or.inl (Or.inl (Or.inl ⟨e, he, Or.inr h⟩))
  · rw [List.map_cons, List.nodup_cons, not_and_or, not_not] at h
    rcases h with h | h
    · exact Or.inl (Or.inr ⟨c, hlead, Or.inr h⟩)
    · exact Or.inl (Or.inl (Or.inr h))
  · cases link with
    | true =>
      simp only [↓reduceIte] at h
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rcases h with h | h
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_append_left _ h, capS_mkState _ _⟩)
      · rw [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact List.mem_cons.mpr (Or.inl (mkState_inj h).1)
        · exact List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨_, List.mem_append_right _ h, capS_mkState _ _⟩)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hc'' : c' ∈ leadRates ((c, r, false) :: st) := by simp [leadRates, hc']
      rcases h with h | h
      · exact Or.inl (Or.inr ⟨c', hc'', Or.inl h⟩)
      · rw [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd (mkState_inj h).2 fun he => hok rfl (he ▸ hc')
        · exact Or.inl (Or.inr ⟨c', hc'', Or.inr h⟩)

/-- **With the capacities drawn last, the edges go wrong only by chance**, at most
`|st| (2|E| + |Hacc| + |st|) / P^8`, unless they had or the leading block's inputs are already
used. -/
theorem ex_bad_caps (E : Edges) : ∀ (st : List Step) (a : Half) (Hacc : Edges), StepsOk st →
    Ex (statesC st.length) (fun us => ind (Bad ((stepEdges a st us).2 ++ Hacc) E))
      ≤ ind (Bad Hacc E ∨ BlockHit a st Hacc E)
        + st.length * (2 * E.length + Hacc.length + st.length) / (P : ℚ) ^ 8
  | [], a, Hacc, _ => by
    rw [List.length_nil, statesC.eq_1, ex_pure']
    simp only [stepEdges, List.nil_append, Nat.cast_zero, zero_mul, zero_div, add_zero]
    exact ind_mono Or.inl
  | (c, r, link) :: st, a, Hacc, ⟨hok, hst⟩ => by
    rw [List.length_cons, ex_statesC_succ]
    have hP8 : (0 : ℚ) < (P : ℚ) ^ 8 := by
      have : (0 : ℚ) < P := by unfold P; norm_num
      positivity
    set A := Bad Hacc E ∨ BlockHit a ((c, r, link) :: st) Hacc E
    have key : ∀ u, Ex (statesC st.length) (fun us =>
          ind (Bad ((stepEdges a ((c, r, link) :: st) (u :: us)).2 ++ Hacc) E))
        ≤ ind A + ind (capS u ∈ E.map (capS ∘ Prod.snd))
          + ind (capS u ∈ a :: (E.map Prod.fst ++ Hacc.map Prod.fst).map capS)
          + st.length * (2 * E.length + (Hacc.length + 1) + st.length) / (P : ℚ) ^ 8 := by
      intro u
      simp only [stepEdges, List.append_assoc, List.singleton_append]
      have ih := ex_bad_caps E st (if link then capS u else a)
        ((mkState a c, mkState (capS u) r) :: Hacc) hst
      rw [List.length_cons] at ih
      push_cast at ih
      have h1 := ind_mono (bad_step (a := a) (c := c) (r := r) (link := link) (st := st) (u := u)
        (Hacc := Hacc) (E := E) hok)
      have h2 := ind_or_le A (capS u ∈ E.map (capS ∘ Prod.snd)
        ∨ (link = true ∧ capS u ∈ a :: (E.map Prod.fst ++ Hacc.map Prod.fst).map capS))
      have h3 := ind_or_le (capS u ∈ E.map (capS ∘ Prod.snd))
        (link = true ∧ capS u ∈ a :: (E.map Prod.fst ++ Hacc.map Prod.fst).map capS)
      have h4 := ind_mono (p := link = true ∧ capS u ∈ a :: (E.map Prod.fst ++ Hacc.map Prod.fst).map capS)
        fun h => h.2
      linarith
    refine (ex_mono _ key).trans ?_
    rw [ex_add_const, ex_add, ex_add, ex_const]
    have h1 := ex_cap_mem (E.map (capS ∘ Prod.snd))
    have h2 := ex_cap_mem (a :: (E.map Prod.fst ++ Hacc.map Prod.fst).map capS)
    simp only [List.length_map, List.length_cons, List.length_append] at h1 h2
    push_cast at h1 h2 ⊢
    have hsum : (E.length : ℚ) / (P : ℚ) ^ 8 + (E.length + Hacc.length + 1) / (P : ℚ) ^ 8
        + st.length * (2 * E.length + (Hacc.length + 1) + st.length) / (P : ℚ) ^ 8
        ≤ (st.length + 1) * (2 * E.length + Hacc.length + (st.length + 1)) / (P : ℚ) ^ 8 := by
      rw [← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hP8.le
      have : (0 : ℚ) ≤ st.length := Nat.cast_nonneg _
      nlinarith
    linarith

/-! ## What the run on rates may return -/

theorem nonceHalf_inj {m m' : ℕ} (hm : m < P) (hm' : m' < P) (h : nonceHalf m = nonceHalf m') :
    m = m' := by
  have := congrFun h ⟨0, by decide⟩
  simp only [nonceHalf, ↓reduceIte, natToF, Fin.mk.injEq] at this
  rwa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm'] at this

theorem runs_liftC_bind {β : Type} (c : Coins β) (k : β → Comp α) (E : Edges) (a : α) (E' : Edges)
    (h : Runs (liftC c >>= k) E a E') : ∃ b, May c b ∧ Runs (k b) E a E' := by
  induction c with
  | pure b => exact ⟨b, May.pure b, h⟩
  | query n f ih =>
    obtain ⟨r, E₁, hs, hk⟩ := (runs_query _ _ _ _ _).mp h
    rw [stepTo_coin hs] at hk
    obtain ⟨b, hb, hk⟩ := ih r hk
    exact ⟨b, May.query r hb, hk⟩

/-- Proof of work on rates: its nonces are `n, n + 1, …`, it takes at most `fuel` steps, and its
steps then those of the run after it keep each block's inputs apart. -/
theorem may_searchS (bits : ℕ) : ∀ fuel n r, May (searchS bits n fuel) r → n + fuel ≤ P →
    (∀ c ∈ leadRates r.2, ∃ m, n ≤ m ∧ m < n + fuel ∧ c = nonceHalf m) ∧ r.2.length ≤ fuel
      ∧ (∀ st, (r.1 = none → st = []) → leadRates (r.2 ++ st) = leadRates r.2)
      ∧ (∀ st, StepsOk st → (r.1 = none → st = []) → StepsOk (r.2 ++ st))
  | 0, n, r, h, _ => by
    rw [searchS.eq_1, may_pure] at h
    subst h
    refine ⟨by simp [leadRates], le_rfl, fun st hst => ?_, fun st hok hst => ?_⟩
    · rw [hst rfl]
      rfl
    · rw [hst rfl]
      exact trivial
  | fuel + 1, n, r, h, hn => by
    rw [searchS.eq_2, may_bind] at h
    obtain ⟨v, -, h⟩ := h
    split at h
    · rw [may_pure] at h
      subst h
      refine ⟨fun c hc => ?_, by simp, fun st _ => by simp [leadRates],
        fun st hok _ => ⟨fun h => absurd h (by decide), hok⟩⟩
      simp only [leadRates, ↓reduceIte, List.mem_singleton] at hc
      exact ⟨n, le_rfl, by omega, hc⟩
    · rw [may_bind] at h
      obtain ⟨r', hr', h⟩ := h
      rw [may_pure] at h
      subst h
      obtain ⟨hlead, hlen, hcl, hok'⟩ := may_searchS bits fuel (n + 1) r' hr' (by omega)
      refine ⟨fun c hc => ?_, by simp only [List.length_cons]; omega, fun st hst => ?_,
        fun st hok hst => ⟨fun _ hc => ?_, hok' st hok hst⟩⟩
      · simp only [leadRates, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hc
        rcases hc with hc | hc
        · exact ⟨n, le_rfl, by omega, hc⟩
        · obtain ⟨m, h1, h2, h3⟩ := hlead c hc
          exact ⟨m, by omega, by omega, h3⟩
      · simp only [List.cons_append, leadRates, Bool.false_eq_true, ↓reduceIte]
        rw [hcl st hst]
      · change nonceHalf n ∈ leadRates (r'.2 ++ st) at hc
        rw [hcl st hst] at hc
        obtain ⟨m, h1, h2, h3⟩ := hlead _ hc
        have := nonceHalf_inj (by omega) (by omega) h3
        omega

end LeanVM.Hiding
