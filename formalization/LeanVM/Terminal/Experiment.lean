module

public import LeanVM.Terminal.Sim

@[expose] public section

/-!
# The experiment over the Keccak chain

The adversary runs in the random-oracle model, its hashes recorded (`hrecord`); then the verifier
runs on what it returns. The adversary's cost is the bytes it hashes (`hashCost`). The extractor
reads the words the roots hold in the adversary's log (`wordIn`).

`ks_of_kfamily`: for a family of sessions sound round by round, whose program the verifier runs
from the session's seed, an accepting verifier hashing at most `QV` and reading a proof of at most
`T` chunks, and an acceptance bad when what is read off the adversary's words is not good, the
adversary wins with probability at most `N (ε + 4N/256^30 + T/256^30)`, `N = Q + QV`.
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

variable {α β : Type}

/-! ## Runs -/

theorem hruns_bind (x : HComp α) (f : α → HComp β) (E₀ : HLog) (b : β) (E₂ : HLog) :
    HRuns (x >>= f) E₀ b E₂ ↔ ∃ a E₁, HRuns x E₀ a E₁ ∧ HRuns (f a) E₁ b E₂ := by
  show HRuns (Free.bind x f) E₀ b E₂ ↔ _
  induction x generalizing E₀ with
  | pure a =>
    simp only [Free.bind, hruns_pure]
    constructor
    · exact fun h => ⟨a, E₀, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨a', E₁, ⟨rfl, rfl⟩, h⟩
      exact h
  | query q k ih =>
    simp only [Free.bind, hruns_query, ih]
    constructor
    · rintro ⟨r, E', hs, a, E₁, h1, h2⟩
      exact ⟨a, E₁, ⟨r, E', hs, h1⟩, h2⟩
    · rintro ⟨a, E₁, ⟨r, E', hs, h1⟩, h2⟩
      exact ⟨r, E', hs, a, E₁, h1, h2⟩

theorem mem_of_hlookup {x d : List UInt8} : ∀ {E : HLog}, List.lookup x E = some d → (x, d) ∈ E
  | [], h => by simp at h
  | (y, d') :: E, h => by
    rw [List.lookup_cons] at h
    split at h
    · next heq =>
      cases h
      rw [eq_of_beq heq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_hlookup h)

/-- A query's answer is in the log: a digest with its string. -/
def HAns (E : HLog) : (q : HQuery) → q.Answer → Prop
  | .coin _, _ => True
  | .hash x, d => (x, d) ∈ E

/-- A query's cost: the bytes hashed, and one. -/
def hashCost : HQuery → ℕ
  | .coin _ => 0
  | .hash x => x.length + 1

/-- A log with a query's hash. -/
def hlogAdd : (q : HQuery) → q.Answer → HLog → HLog
  | .coin _, _, L => L
  | .hash x, d, L => (x, d) :: L

theorem mem_hlogAdd_congr {q : HQuery} {r : q.Answer} {L L' : HLog} (h : ∀ e, e ∈ L ↔ e ∈ L')
    (e : List UInt8 × List UInt8) : e ∈ hlogAdd q r L ↔ e ∈ hlogAdd q r L' := by
  cases q with
  | coin n => exact h e
  | hash x =>
    simp only [hlogAdd, List.mem_cons]
    rw [h e]

/-- After a query: its answer is in the log, which is the log before with the query's hash, and
larger by at most the query's cost. -/
theorem hstep_facts {q : HQuery} {E E' : HLog} {r : q.Answer} (h : HStep q E r E') :
    HAns E' q r ∧ (∀ e, e ∈ E' ↔ e ∈ hlogAdd q r E) ∧ (∀ e ∈ E, e ∈ E') ∧
      logSize E' ≤ logSize E + hashCost q := by
  cases q with
  | coin n =>
    rw [hstep_coin h]
    exact ⟨trivial, fun _ => Iff.rfl, fun _ he => he, Nat.le_add_right _ _⟩
  | hash x =>
    rcases hstep_hash h with ⟨hl, rfl⟩ | ⟨-, -, rfl⟩
    · have hm := mem_of_hlookup hl
      refine ⟨hm, fun e => ?_, fun _ he => he, Nat.le_add_right _ _⟩
      simp only [hlogAdd, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | he)
        · exact hm
        · exact he
    · refine ⟨List.mem_cons_self, fun _ => Iff.rfl, fun _ he => List.mem_cons_of_mem _ he, ?_⟩
      rw [logSize_cons]
      simp only [hashCost]
      omega

/-- The log only grows. -/
theorem hruns_sub (x : HComp α) : ∀ {E₀ : HLog} {a : α} {E₁ : HLog}, HRuns x E₀ a E₁ →
    ∀ e ∈ E₀, e ∈ E₁ := by
  induction x with
  | pure a₀ =>
    intro E₀ a E₁ h
    rw [((hruns_pure _ _ _ _).mp h).2]
    exact fun _ he => he
  | query q k ih =>
    intro E₀ a E₁ h e he
    obtain ⟨r, E', hs, hk⟩ := (hruns_query _ _ _ _ _).mp h
    exact ih r hk e ((hstep_facts hs).2.2.1 e he)

/-- The oracle's digests are of 32 bytes. -/
theorem hruns_digest (x : HComp α) : ∀ {E₀ : HLog} {a : α} {E₁ : HLog}, HRuns x E₀ a E₁ →
    (∀ e ∈ E₀, e.2.length = 32) → ∀ e ∈ E₁, e.2.length = 32 := by
  induction x with
  | pure a₀ =>
    intro E₀ a E₁ h h0
    rw [((hruns_pure _ _ _ _).mp h).2]
    exact h0
  | query q k ih =>
    intro E₀ a E₁ h h0
    obtain ⟨r, E', hs, hk⟩ := (hruns_query _ _ _ _ _).mp h
    refine ih r hk ?_
    cases q with
    | coin n => rw [hstep_coin hs]; exact h0
    | hash x =>
      rcases hstep_hash hs with ⟨-, rfl⟩ | ⟨-, hd, rfl⟩
      · exact h0
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hd
        · exact h0 e he

/-- A computation of cost at most `n` adds at most `n` to the log's size. -/
theorem hruns_logSize (x : HComp α) : ∀ {n : ℕ} {E₀ : HLog} {a : α} {E₁ : HLog},
    x.QueryCostAtMost hashCost n → HRuns x E₀ a E₁ → logSize E₁ ≤ logSize E₀ + n := by
  induction x with
  | pure a₀ =>
    intro n E₀ a E₁ _ h
    rw [((hruns_pure _ _ _ _).mp h).2]
    exact Nat.le_add_right _ _
  | query q k ih =>
    intro n E₀ a E₁ hc h
    obtain ⟨r, E', hs, hk⟩ := (hruns_query _ _ _ _ _).mp h
    have h1 := (hstep_facts hs).2.2.2
    have h2 := ih r (hc.2 r) hk
    have h3 := hc.1
    omega

/-! ## A computation answered from a log -/

/-- **A computation may return `b`, its hashes answered from the log `E`.** -/
def HMayIn (E : HLog) : HComp α → α → Prop
  | .pure a, b => b = a
  | .query q k, b => ∃ r, HAns E q r ∧ HMayIn E (k r) b

theorem hmayIn_bind (E : HLog) (x : HComp α) (f : α → HComp β) (b : β) :
    HMayIn E (x >>= f) b ↔ ∃ a, HMayIn E x a ∧ HMayIn E (f a) b := by
  show HMayIn E (Free.bind x f) b ↔ _
  induction x with
  | pure a =>
    simp only [Free.bind, HMayIn]
    constructor
    · exact fun h => ⟨a, rfl, h⟩
    · rintro ⟨a', rfl, h⟩
      exact h
  | query q k ih =>
    simp only [Free.bind, HMayIn, ih]
    constructor
    · rintro ⟨r, hr, a, ha, hb⟩
      exact ⟨a, ⟨r, hr, ha⟩, hb⟩
    · rintro ⟨a, ⟨r, hr, ha⟩, hb⟩
      exact ⟨r, hr, a, ha, hb⟩

/-- The model's computations, their hashes answered from the log `E`. -/
@[instance_reducible] def hsupportIn (E : HLog) : MonadSupport HComp where
  mayReturn := HMayIn E
  mayReturn_pure _ _ := Iff.rfl
  mayReturn_bind := hmayIn_bind E

/-- **A run that ends within the log `E` is one answered from `E`.** -/
theorem hruns_mayIn {E : HLog} (x : HComp α) : ∀ {E₀ : HLog} {a : α} {E₁ : HLog},
    HRuns x E₀ a E₁ → (∀ e ∈ E₁, e ∈ E) → HMayIn E x a := by
  induction x with
  | pure a₀ =>
    intro E₀ a E₁ h _
    exact ((hruns_pure _ _ _ _).mp h).1
  | query q k ih =>
    intro E₀ a E₁ h hsub
    obtain ⟨r, E', hs, hk⟩ := (hruns_query _ _ _ _ _).mp h
    refine ⟨r, ?_, ih r hk hsub⟩
    have hr := (hstep_facts hs).1
    cases q with
    | coin n => trivial
    | hash x => exact hsub _ (hruns_sub _ hk _ hr)

/-- The model's hash, answered from the log `E`, is one whose answers are edges of `E`. -/
theorem hashIn_queryHash (E : HLog) :
    letI := hsupportIn E
    HashIn queryHash E := by
  intro x d h
  obtain ⟨r, hr, rfl⟩ := h
  exact hr

/-! ## The adversary's log -/

/-- **A query recorded**: asked of the model, its hash added to the log. -/
def hrecord (q : HQuery) : StateT HLog HComp q.Answer := fun log =>
  Free.query q fun r => Free.pure (r, hlogAdd q r log)

/-- Recording a computation's queries does not change their cost. -/
theorem hcost_record (x : HComp α) : ∀ (n : ℕ) (log : HLog),
    x.QueryCostAtMost hashCost n → ((x.interp hrecord).run log).QueryCostAtMost hashCost n := by
  induction x with
  | pure a => intro n log _; trivial
  | query q k ih =>
    intro n log h
    show Free.QueryCostAtMost hashCost
      (Free.query q fun r => ((k r).interp hrecord).run (hlogAdd q r log)) n
    exact ⟨h.1, fun r => ih r _ _ (h.2 r)⟩

/-- **The log after a recorded computation is the recorded one.** -/
theorem hruns_record (x : HComp α) : ∀ {log log' : HLog} {E₀ E₁ : HLog} {a : α},
    HRuns ((x.interp hrecord).run log) E₀ (a, log') E₁ →
    (∀ e, e ∈ E₀ ↔ e ∈ log) → ∀ e, e ∈ E₁ ↔ e ∈ log' := by
  induction x with
  | pure a₀ =>
    intro log log' E₀ E₁ a h h0
    have h' : HRuns (Free.pure (a₀, log) : HComp (α × HLog)) E₀ (a, log') E₁ := h
    obtain ⟨heq, rfl⟩ := (hruns_pure _ _ _ _).mp h'
    cases heq
    exact h0
  | query q k ih =>
    intro log log' E₀ E₁ a h h0
    have h' : HRuns (Free.query q fun r => ((k r).interp hrecord).run (hlogAdd q r log)) E₀
        (a, log') E₁ := h
    obtain ⟨r, E', hs, hk⟩ := (hruns_query _ _ _ _ _).mp h'
    refine ih r hk fun e => ?_
    rw [(hstep_facts hs).2.1 e]
    exact mem_hlogAdd_congr h0 e

/-! ## The words of two logs -/

open Classical in
theorem wordIn_congr {E E' : HLog} {root : List F}
    (h : ∀ lh idx leaf, Opens E root lh idx leaf ↔ Opens E' root lh idx leaf) :
    wordIn E root = wordIn E' root := by
  funext lh idx
  have : (fun leaf => Opens E root lh idx leaf) = fun leaf => Opens E' root lh idx leaf :=
    funext fun leaf => propext (h lh idx leaf)
  have key : ∀ p q : List F → Prop, p = q →
      (if h : ∃ leaf, p leaf then some (Classical.choose h) else none)
        = (if h : ∃ leaf, q leaf then some (Classical.choose h) else none) := by
    rintro p q rfl
    rfl
  exact key _ _ this

/-- The first `T` chunks of 8 of a proof. -/
def krootsOf (t : Array F) (T : ℕ) : List (List F) :=
  (List.range T).map fun k => (t.extract (8 * k) (8 * k + 8)).toList

theorem KRootOf.mem {t : Array F} {r : List F} {T : ℕ} (h : KRootOf t r) (hT : t.size ≤ 8 * T) :
    r ∈ krootsOf t T := by
  obtain ⟨k, hk, rfl⟩ := h
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

/-! ## Soundness from a family of sessions -/

/-- **The experiment**: the adversary, its hashes recorded from an empty log, then the verifier
on what it returns. -/
def kexperiment (A : HComp β) (verify : β → HComp Bool) : HComp (β × HLog × Bool) :=
  (A.interp hrecord).run [] >>= fun p => verify p.1 >>= fun ok => pure (p.1, p.2, ok)

variable {S : Type}

/-- **Soundness from a family of sessions.** The verifier, its hashes answered from a log,
accepts only by running the session's program on the proof, from the session's seed; an
accepting verifier adds at most `QV` to the size of a log of the oracle's (its digests of 32
bytes) and reads a proof of at most `T` chunks, on an input not good on the adversary's log;
and an acceptance is bad on a history whose words are those of a log that is not good, the log
part of one without accidents. Then an adversary hashing at most `Q` is accepted, its log not
good, with probability at most `N (ε + 4N/256^30 + T/256^30)`, `N = Q + QV`. -/
theorem ks_of_kfamily_log (fam : KFamily S) (QV T : ℕ) (verify : β → HComp Bool) (sess : β → S)
    (tr : β → Array F) (starts : β → ℕ → Prop) (good : β → HLog → Prop)
    (hverif : ∀ (E : HLog) (b : β), HMayIn E (verify b) true →
      letI := hsupportIn E
      ∃ σ σ' : KState, σ.input = fam.seed (sess b) ∧ σ.remaining = 0 ∧ KReadsAt (tr b) σ ∧
        starts b σ.offset ∧ Ret ((fam.prog (sess b)).run queryHash) σ true σ')
    (hsize : ∀ (b : β) (log E₁ E : HLog), ¬ good b log → (∀ e ∈ E₁, e.2.length = 32) →
      HRuns (verify b) E₁ true E → logSize E ≤ logSize E₁ + QV ∧ (tr b).size ≤ 8 * T)
    (hB : ∀ (b : β) (log E : HLog) (h : List KEv), NoAcc E → (∀ e ∈ log, e ∈ E) →
      ¬ good b log → (∀ off, starts b off → OnTranscript (tr b) off (msgs h) →
        (∀ r w, KEv.commit r w ∈ h → w = wordIn log r) → fam.B (sess b) h))
    (A : HComp β) (Q : ℕ) (hQ : A.QueryCostAtMost hashCost Q) :
    Pr (hrun (kexperiment A verify)) (fun o => o.2.2 = true ∧ ¬ good o.1 o.2.1)
      ≤ ((Q + QV : ℕ) : ℚ) * (kfsDelta fam.ε (Q + QV) + T / 256 ^ 30) := by
  unfold kexperiment
  refine kfs_bound_two fam (Q + QV) T _ _ (fun p => krootsOf (tr p.1) T)
    (fun p => by simp [krootsOf]) _ ?_
  intro p E₁ o E hadv hrun hbad
  obtain ⟨b, log⟩ := p
  rw [hruns_bind] at hrun
  obtain ⟨ok, E₂, hver, hret⟩ := hrun
  obtain ⟨rfl, rfl⟩ := (hruns_pure _ _ _ _).mp hret
  obtain ⟨hok, hno⟩ := hbad
  simp only at hok hno hver
  subst hok
  have hlen₁ := hruns_logSize _ (hcost_record A Q [] hQ) hadv
  obtain ⟨hlen₂, hT⟩ := hsize b log E₁ E hno (hruns_digest _ hadv (by simp)) hver
  have h0 : logSize ([] : HLog) = 0 := rfl
  refine ⟨by omega, fun hE hmv => ?_⟩
  have hsub : ∀ e ∈ E₁, e ∈ E := hruns_sub _ hver
  have hlog : ∀ e, e ∈ E₁ ↔ e ∈ log := hruns_record A hadv (by simp)
  let _ := hsupportIn E
  obtain ⟨σ, σ', hin, hrem, hat, start, hret⟩ := hverif E b (hruns_mayIn _ hver fun _ he => he)
  refine kaccepts_of_run hE (hashIn_queryHash E) hin hrem hat (fun h tape hh => ?_) hret
  refine hB b log E h hE (fun e he => hsub e ((hlog e).mpr he)) hno _ start tape fun r w hrw => ?_
  obtain ⟨rfl, hroot⟩ := hh r w hrw
  -- the root holds after the verifier the word it held in the adversary's log
  have hw₁ : wordIn log r = wordIn E₁ r := wordIn_congr fun lh idx leaf =>
    ⟨Opens.mono fun e he => (hlog e).mpr he, Opens.mono fun e he => (hlog e).mp he⟩
  rw [hw₁]
  exact wordIn_congr fun lh idx leaf =>
    ⟨fun hp => Classical.byContradiction fun hn => hmv ⟨r, hroot.mem hT, lh, idx, leaf, hp, hn⟩,
      Opens.mono hsub⟩

/-- **Soundness from a family of sessions**, for what the words of the adversary's log give
(`ks_of_kfamily_log`). -/
theorem ks_of_kfamily (fam : KFamily S) (QV T : ℕ) (verify : β → HComp Bool) (sess : β → S)
    (tr : β → Array F) (good : β → (List F → Word) → Prop)
    (hverif : ∀ (E : HLog) (b : β), HMayIn E (verify b) true →
      letI := hsupportIn E
      ∃ σ σ' : KState, σ.input = fam.seed (sess b) ∧ σ.remaining = 0 ∧ KReadsAt (tr b) σ ∧
        Ret ((fam.prog (sess b)).run queryHash) σ true σ')
    (hsize : ∀ (b : β) (log E₁ E : HLog), ¬ good b (wordIn log) →
      (∀ e ∈ E₁, e.2.length = 32) → HRuns (verify b) E₁ true E →
      logSize E ≤ logSize E₁ + QV ∧ (tr b).size ≤ 8 * T)
    (hB : ∀ (b : β) (W : List F → Word) (h : List KEv), ¬ good b W →
      (∀ r w, KEv.commit r w ∈ h → w = W r) → fam.B (sess b) h)
    (A : HComp β) (Q : ℕ) (hQ : A.QueryCostAtMost hashCost Q) :
    Pr (hrun (kexperiment A verify)) (fun o => o.2.2 = true ∧ ¬ good o.1 (wordIn o.2.1))
      ≤ ((Q + QV : ℕ) : ℚ) * (kfsDelta fam.ε (Q + QV) + T / 256 ^ 30) :=
  ks_of_kfamily_log fam QV T verify sess tr (fun _ _ => True)
    (fun b log => good b (wordIn log)) (fun E b h => by simpa using hverif E b h) hsize
    (fun b log _ h _ _ hno _ _ _ hW => hB b (wordIn log) h hno hW) A Q hQ

end LeanVM.Terminal
