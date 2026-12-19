module

public import ZkLeanVM.Fs.Seed
public import ZkLeanVM.Fs.Sim
public import ZkStatement.Soundness

@[expose] public section

/-!
# The statement's experiment, against the random-permutation bound

The experiment runs the adversary, then the verifier, against the lazily sampled permutation. Its
edges only grow, so every call is an edge of the last log: a run of the experiment is a run of
the verifier whose permutation answers from that log (`MayIn`, `runs_mayIn`), a permutation the
proofs about the verifier's code accept (`supportIn`, `permIn_oracle`). The adversary's recorded
queries cost what its queries cost (`cost_record`), and add at most that many edges
(`runs_length`).

So knowledge soundness follows (`ks_of_family`) from a family of sessions whose programs are
sound round by round, the verifier's code being the seed's permutations and then the session's
program, and a bound on the permutations and on the proof of an accepting verifier.

The extractor reads the adversary's log (`logExtractor`). The log shows the adversary's edges
(`edgesOf`, `runs_record`), in which each root holds a word; the extractor returns a valid
execution read off one of those words. An acceptance is bad when no committed word gives a valid
execution. The verifier's own calls come after the log: but for the probability that one of them
makes a root of the proof (`fs_bound_two`), the roots it reads hold the words they held in the
adversary's log.
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier

variable {α β : Type}

/-! ## Runs -/

theorem runs_bind (x : Comp α) (f : α → Comp β) (E₀ : Edges) (b : β) (E₂ : Edges) :
    Runs (x >>= f) E₀ b E₂ ↔ ∃ a E₁, Runs x E₀ a E₁ ∧ Runs (f a) E₁ b E₂ := by
  show Runs (Free.bind x f) E₀ b E₂ ↔ _
  induction x generalizing E₀ with
  | pure a =>
    simp only [Free.bind, runs_pure]
    constructor
    · exact fun h => ⟨a, E₀, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨a', E₁, ⟨rfl, rfl⟩, h⟩
      exact h
  | query q k ih =>
    simp only [Free.bind, runs_query, ih]
    constructor
    · rintro ⟨r, E', hs, a, E₁, h1, h2⟩
      exact ⟨a, E₁, ⟨r, E', hs, h1⟩, h2⟩
    · rintro ⟨a, E₁, ⟨r, E', hs, h1⟩, h2⟩
      exact ⟨r, E', hs, a, E₁, h1, h2⟩

theorem mem_of_lookup {x y : PoseidonState} :
    ∀ {E : Edges}, List.lookup x E = some y → (x, y) ∈ E
  | [], h => by simp at h
  | (a, b) :: E, h => by
    rw [List.lookup_cons] at h
    split at h
    · next heq =>
      cases h
      have : x = a := by simpa using heq
      rw [this]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem mem_of_lookup_swap {x y : PoseidonState} {E : Edges}
    (h : List.lookup y (E.map Prod.swap) = some x) : (x, y) ∈ E := by
  obtain ⟨e, he, heq⟩ := List.mem_map.mp (mem_of_lookup h)
  have : e = (x, y) := by
    rcases e with ⟨a, b⟩
    cases heq
    rfl
  rw [← this]
  exact he

/-- An answer the edges allow: any value of a coin, an edge for a call. -/
def AnsIn (E : Edges) : (q : Query) → q.Answer → Prop
  | .coin _, _ => True
  | .permutation (.forward x), y => (x, y) ∈ E
  | .permutation (.inverse y), x => (x, y) ∈ E

/-- A query's answer is allowed by the edges after it, which hold the edges before it and at most
its cost more. -/
theorem stepTo_facts {q : Query} {E E' : Edges} {r : q.Answer} (h : StepTo q E r E') :
    AnsIn E' q r ∧ (∀ e ∈ E, e ∈ E') ∧ E'.length ≤ E.length + permutationCallCost q := by
  cases q with
  | coin n =>
    rw [stepTo_coin h]
    exact ⟨trivial, fun _ he => he, le_refl _⟩
  | permutation pq =>
    cases pq with
    | forward x =>
      rcases stepTo_forward h with ⟨hl, rfl⟩ | ⟨-, -, rfl⟩
      · exact ⟨mem_of_lookup hl, fun _ he => he, Nat.le_succ _⟩
      · exact ⟨List.mem_cons_self, fun _ he => List.mem_cons_of_mem _ he, le_refl _⟩
    | inverse y =>
      rcases stepTo_inverse h with ⟨hl, rfl⟩ | ⟨-, -, rfl⟩
      · exact ⟨mem_of_lookup_swap hl, fun _ he => he, Nat.le_succ _⟩
      · exact ⟨List.mem_cons_self, fun _ he => List.mem_cons_of_mem _ he, le_refl _⟩

/-- The edges only grow. -/
theorem runs_sub (x : Comp α) : ∀ {E₀ : Edges} {a : α} {E₁ : Edges}, Runs x E₀ a E₁ →
    ∀ e ∈ E₀, e ∈ E₁ := by
  induction x with
  | pure a₀ =>
    intro E₀ a E₁ h
    rw [((runs_pure _ _ _ _).mp h).2]
    exact fun _ he => he
  | query q k ih =>
    intro E₀ a E₁ h e he
    obtain ⟨r, E', hs, hk⟩ := (runs_query _ _ _ _ _).mp h
    exact ih r hk e ((stepTo_facts hs).2.1 e he)

/-- A computation of cost at most `n` adds at most `n` edges. -/
theorem runs_length (x : Comp α) : ∀ {n : ℕ} {E₀ : Edges} {a : α} {E₁ : Edges},
    x.QueryCostAtMost permutationCallCost n → Runs x E₀ a E₁ → E₁.length ≤ E₀.length + n := by
  induction x with
  | pure a₀ =>
    intro n E₀ a E₁ _ h
    rw [((runs_pure _ _ _ _).mp h).2]
    exact Nat.le_add_right _ _
  | query q k ih =>
    intro n E₀ a E₁ hc h
    obtain ⟨r, E', hs, hk⟩ := (runs_query _ _ _ _ _).mp h
    have h1 := (stepTo_facts hs).2.2
    have h2 := ih r (hc.2 r) hk
    have h3 := hc.1
    omega

/-! ## A computation answered from a log -/

/-- **A computation may return `b`, its queries answered from the edges `E`.** -/
def MayIn (E : Edges) : Comp α → α → Prop
  | .pure a, b => b = a
  | .query q k, b => ∃ r, AnsIn E q r ∧ MayIn E (k r) b

theorem mayIn_bind (E : Edges) (x : Comp α) (f : α → Comp β) (b : β) :
    MayIn E (x >>= f) b ↔ ∃ a, MayIn E x a ∧ MayIn E (f a) b := by
  show MayIn E (Free.bind x f) b ↔ _
  induction x with
  | pure a =>
    simp only [Free.bind, MayIn]
    constructor
    · exact fun h => ⟨a, rfl, h⟩
    · rintro ⟨a', rfl, h⟩
      exact h
  | query q k ih =>
    simp only [Free.bind, MayIn, ih]
    constructor
    · rintro ⟨r, hr, a, ha, hb⟩
      exact ⟨a, ⟨r, hr, ha⟩, hb⟩
    · rintro ⟨a, ⟨r, hr, ha⟩, hb⟩
      exact ⟨r, hr, a, ha, hb⟩

/-- The model's computations, their queries answered from the edges `E`. -/
@[instance_reducible] def supportIn (E : Edges) : MonadSupport Comp where
  mayReturn := MayIn E
  mayReturn_pure _ _ := Iff.rfl
  mayReturn_bind := mayIn_bind E

/-- **A run that ends within the edges `E` is one answered from `E`.** -/
theorem runs_mayIn {E : Edges} (x : Comp α) : ∀ {E₀ : Edges} {a : α} {E₁ : Edges},
    Runs x E₀ a E₁ → (∀ e ∈ E₁, e ∈ E) → MayIn E x a := by
  induction x with
  | pure a₀ =>
    intro E₀ a E₁ h _
    exact ((runs_pure _ _ _ _).mp h).1
  | query q k ih =>
    intro E₀ a E₁ h hsub
    obtain ⟨r, E', hs, hk⟩ := (runs_query _ _ _ _ _).mp h
    refine ⟨r, ?_, ih r hk hsub⟩
    have hr := (stepTo_facts hs).1
    have hsub' : ∀ e ∈ E', e ∈ E := fun e he => hsub e (runs_sub _ hk e he)
    cases q with
    | coin n => trivial
    | permutation pq =>
      cases pq with
      | forward x => exact hsub' _ hr
      | inverse y => exact hsub' _ hr

theorem mayIn_oracle {E : Edges} {l y : List F} (h : MayIn E (oraclePermutation l) y) :
    ∃ r : PoseidonState, (Vector.ofFn (fun i : Fin 16 => l.getD i.val 0), r) ∈ E ∧
      y = r.toList := by
  obtain ⟨r, hr, hy⟩ := h
  exact ⟨r, hr, hy⟩

theorem toList_ofFn_getD {l : List F} (hl : l.length = 16) :
    (Vector.ofFn (fun i : Fin 16 => l.getD i.val 0)).toList = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

/-- The model's permutation, answered from the edges `E`, is one whose calls are edges of `E`. -/
theorem permIn_oracle (E : Edges) :
    letI := supportIn E
    PermIn oraclePermutation E := by
  intro l y h hl
  obtain ⟨r, hr, rfl⟩ := mayIn_oracle h
  exact ⟨_, hr, toList_ofFn_getD hl, rfl⟩

/-! ## The adversary's queries -/

/-- Recording a computation's queries does not change their cost. -/
theorem cost_record (x : Comp α) : ∀ (n : ℕ) (log : Log),
    x.QueryCostAtMost permutationCallCost n →
      ((x.interp recordQuery).run log).QueryCostAtMost permutationCallCost n := by
  induction x with
  | pure a => intro n log _; trivial
  | query q k ih =>
    intro n log h
    show Free.QueryCostAtMost permutationCallCost
      (Free.query q fun r => ((k r).interp recordQuery).run (log ++ [⟨q, r⟩])) n
    exact ⟨h.1, fun r => ih r _ _ (h.2 r)⟩

/-! ## The adversary's log -/

/-- The edge a recorded query shows. -/
def edgeOf : ((q : Query) × q.Answer) → List Edge
  | ⟨.coin _, _⟩ => []
  | ⟨.permutation (.forward x), y⟩ => [(x, y)]
  | ⟨.permutation (.inverse y), x⟩ => [(x, y)]

/-- **The edges a log shows**: its calls of `π` and `π⁻¹`, with their answers. -/
def edgesOf (log : Log) : Edges := log.flatMap edgeOf

/-- The edges after a query are the edges before it and the edge the query shows. -/
theorem stepTo_mem {q : Query} {E E' : Edges} {r : q.Answer} (h : StepTo q E r E') (e : Edge) :
    e ∈ E' ↔ e ∈ E ∨ e ∈ edgeOf ⟨q, r⟩ := by
  cases q with
  | coin n =>
    rw [stepTo_coin h]
    simp [edgeOf]
  | permutation pq =>
    cases pq with
    | forward x =>
      rcases stepTo_forward h with ⟨hl, rfl⟩ | ⟨-, -, rfl⟩
      · have hmem := mem_of_lookup hl
        simp only [edgeOf, List.mem_singleton]
        constructor
        · exact Or.inl
        · rintro (h | rfl)
          · exact h
          · exact hmem
      · simp only [edgeOf, List.mem_cons, List.not_mem_nil, or_false]
        exact or_comm
    | inverse y =>
      rcases stepTo_inverse h with ⟨hl, rfl⟩ | ⟨-, -, rfl⟩
      · have hmem := mem_of_lookup_swap hl
        simp only [edgeOf, List.mem_singleton]
        constructor
        · exact Or.inl
        · rintro (h | rfl)
          · exact h
          · exact hmem
      · simp only [edgeOf, List.mem_cons, List.not_mem_nil, or_false]
        exact or_comm

/-- **The edges after a recorded computation are those its log shows.** -/
theorem runs_record (x : Comp α) : ∀ {log log' : Log} {E₀ E₁ : Edges} {a : α},
    Runs ((x.interp recordQuery).run log) E₀ (a, log') E₁ →
    (∀ e, e ∈ E₀ ↔ e ∈ edgesOf log) → ∀ e, e ∈ E₁ ↔ e ∈ edgesOf log' := by
  induction x with
  | pure a₀ =>
    intro log log' E₀ E₁ a h h0
    have h' : Runs (Free.pure (a₀, log) : Comp (α × Log)) E₀ (a, log') E₁ := h
    obtain ⟨heq, rfl⟩ := (runs_pure _ _ _ _).mp h'
    cases heq
    exact h0
  | query q k ih =>
    intro log log' E₀ E₁ a h h0
    have h' : Runs (Free.query q fun r => ((k r).interp recordQuery).run (log ++ [⟨q, r⟩])) E₀
        (a, log') E₁ := h
    obtain ⟨r, E', hs, hk⟩ := (runs_query _ _ _ _ _).mp h'
    refine ih r hk fun e => ?_
    rw [stepTo_mem hs, h0]
    simp only [edgesOf, List.flatMap_append, List.mem_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]

/-- The first `T` chunks of 8 of a proof. -/
def rootsOf (t : Array F) (T : ℕ) : List (List F) :=
  (List.range T).map fun k => (t.extract (8 * k) (8 * k + 8)).toList

theorem RootOf.mem {t : Array F} {r : List F} {T : ℕ} (h : RootOf t r) (hT : t.size ≤ 8 * T) :
    r ∈ rootsOf t T := by
  obtain ⟨k, hk, rfl⟩ := h
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

/-! ## Knowledge soundness from a family of sessions -/

/-- **The extractor.** The adversary's log shows edges, and in them each root holds a word
(`wordIn`). `cand s w x` says that the execution `x` is read off the word `w`, for the statement
`s`. The extractor returns an execution read off the word of some root, and valid, if there is
one. It reads the adversary's queries and nothing else. -/
noncomputable def logExtractor (cand : Program × List F → Word → Execution → Prop) :
    StraightLineExtractor := fun program publicInput log _ =>
  open Classical in
  if h : ∃ x : Execution, (∃ r, cand (program, publicInput) (wordIn (edgesOf log) r) x) ∧
      x.Valid Poseidon.permute program publicInput then some h.choose else none

theorem pr_le_one (c : Coins α) (p : α → Prop) : Pr c p ≤ 1 := by
  rw [pr_eq_ex]
  refine ex_le_const c fun a => ?_
  split <;> norm_num

/-- The bound: `N = Q + QV` edges, each raising the potential by `fsDelta ε N`, and that of the
proof's at most `T` roots by `moveDelta T N`. -/
noncomputable def fsBound (ε : ℚ) (QV T : ℕ) (Q : ℕ) : ℚ :=
  if Q + QV < stateCount then
    ((Q + QV : ℕ) : ℚ) * (fsDelta ε (Q + QV) + moveDelta T (Q + QV))
  else 1

/-- Transfer a failure of an explicit extractor to the session bound. The adversary and
verifier use the same permutation. A root in the proof still holds the word from the
adversary's log, except on the event charged by `moveDelta`. -/
theorem ks_of_run (whirConfigs : WhirConfigs) (profile : Option Profile)
    (fam : Family Session) (extract : StraightLineExtractor) (QV T : ℕ)
    (hsize : ∀ (program : Program) (publicInput : List F) (proof : Proof) (E₁ E : Edges),
      program.WellFormed →
      Runs (verifier oraclePermutation whirConfigs profile program publicInput proof) E₁ true E →
      E.length ≤ E₁.length + QV ∧ proof.transcript.size ≤ 8 * T)
    (bad : ∀ (A : RandomPermutationAdversary) (p : Program) (x : List F) (b : Proof)
      (log : Log) (E₁ E : Edges),
      Runs ((A.interp recordQuery).run []) [] (((p, x), b), log) E₁ →
      Runs (verifier oraclePermutation whirConfigs profile p x b) E₁ true E →
      p.WellFormed → (¬ ∃ e, extract p x log b = some e ∧ e.Valid Poseidon.permute p x) →
      NoFail E → (∀ r, RootOf b.transcript r → wordIn E r = wordIn E₁ r) → Accepts fam E) :
    KnowledgeSoundness whirConfigs profile (fsBound fam.ε QV T) extract := by
  intro adversary Q hQ
  unfold fsBound
  split
  swap
  · exact pr_le_one _ _
  next hN =>
  unfold knowledgeSoundnessExperiment
  refine fs_bound_two fam (Q + QV) T hN _ _ (fun b => rootsOf b.1.2.transcript T)
    (fun b => by simp [rootsOf]) _ ?_
  intro b E₁ outcome E hadv hrun hbreak
  obtain ⟨⟨⟨program, publicInput⟩, proof⟩, transcript⟩ := b
  simp only [] at hrun
  rw [runs_bind] at hrun
  obtain ⟨accepted, E₂, hver, hret⟩ := hrun
  obtain ⟨rfl, rfl⟩ := (runs_pure _ _ _ _).mp hret
  obtain ⟨hwf, hacc, hno⟩ := hbreak
  simp only at hwf hacc hno
  subst hacc
  have hlen₁ := runs_length _ (cost_record adversary Q [] hQ) hadv
  obtain ⟨hlen₂, hT⟩ := hsize program publicInput proof E₁ E hwf hver
  refine ⟨by simp only [List.length_nil] at hlen₁; omega, fun hE hmv => ?_⟩
  have hsub : ∀ e ∈ E₁, e ∈ E := runs_sub _ hver
  refine bad adversary program publicInput proof transcript E₁ E hadv hver hwf hno hE ?_
  intro r hroot
  exact wordIn_congr fun lh idx leaf =>
    ⟨fun hp => Classical.byContradiction fun hn => hmv ⟨r, hroot.mem hT, lh, idx, leaf, hp, hn⟩,
      PathIn.mono hsub⟩

/-- **Knowledge soundness from a family of sessions.** The sessions are the statements as the
verifier reads them, a bytecode and a public input. An acceptance is bad when no word committed to gives a valid execution (`cand`). If the verifier,
over any permutation whose calls are edges of a log, accepts only by running the session's program
on the proof, from the sponge of the session's seed, an edge chain of the log, and an accepting
verifier adds at most `QV` edges and reads a proof of at most `T` chunks, then the verifier is
knowledge sound, with the random-permutation bound, for the extractor that reads the adversary's
log. -/
theorem ks_of_family (whirConfigs : WhirConfigs) (profile : Option Profile)
    (fam : Family Session) (cand : Program × List F → Word → Execution → Prop)
    (QV T : ℕ)
    (hB : ∀ (program : Program) (publicInput : List F) (h : List Ev), program.WellFormed →
      (∀ r w, Ev.commit r w ∈ h → ∀ x : Execution, cand (program, publicInput) w x →
        ¬ x.Valid Poseidon.permute program publicInput) →
      fam.B (program.bytecode, publicInput) h)
    (hverif : ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadSupport m]
      (π : List F → m (List F)) (E : Edges), PermIn π E →
      ∀ (program : Program) (publicInput : List F) (proof : Proof), program.WellFormed →
        MonadSupport.mayReturn (verifier π whirConfigs profile program publicInput proof) true →
        ∃ (e : Edge) (σ σ' : State),
          Chain E (fam.iv (program.bytecode, publicInput)) (fam.c₀ (program.bytecode, publicInput))
            (fam.steps (program.bytecode, publicInput)) e ∧
          σ.sponge = e.2.toList ∧ σ.rateFresh = true ∧ ReadsAt proof.transcript σ ∧
          Ret ((fam.prog (program.bytecode, publicInput)).run π) σ true σ')
    (hsize : ∀ (program : Program) (publicInput : List F) (proof : Proof) (E₁ E : Edges),
      program.WellFormed →
      Runs (verifier oraclePermutation whirConfigs profile program publicInput proof) E₁ true E →
      E.length ≤ E₁.length + QV ∧ proof.transcript.size ≤ 8 * T) :
    KnowledgeSoundness whirConfigs profile (fsBound fam.ε QV T) (logExtractor cand) := by
  refine ks_of_run whirConfigs profile fam _ QV T hsize ?_
  intro adversary program publicInput proof transcript E₁ E hadv hver hwf hno hE stable
  have hlog : ∀ e, e ∈ E₁ ↔ e ∈ edgesOf transcript := runs_record adversary hadv (by simp [edgesOf])
  -- no word of the adversary's log gives a valid execution
  have hnv : ∀ r (x : Execution), cand (program, publicInput) (wordIn E₁ r) x →
      ¬ x.Valid Poseidon.permute program publicInput := by
    intro r x hc hv
    have hw : wordIn (edgesOf transcript) r = wordIn E₁ r := wordIn_congr fun lh idx leaf =>
      ⟨PathIn.mono fun e he => (hlog e).mpr he, PathIn.mono fun e he => (hlog e).mp he⟩
    have hex : ∃ x : Execution,
        (∃ r, cand (program, publicInput) (wordIn (edgesOf transcript) r) x) ∧
          x.Valid Poseidon.permute program publicInput := ⟨x, ⟨r, by rw [hw]; exact hc⟩, hv⟩
    apply hno
    refine ⟨hex.choose, ?_, hex.choose_spec.2⟩
    unfold logExtractor
    rw [dite_eq_left hex]
  let _ := supportIn E
  obtain ⟨e, σ, σ', hch, hs, hf, hat, hret⟩ := hverif Comp oraclePermutation E (permIn_oracle E)
    program publicInput proof hwf (runs_mayIn _ hver fun _ he => he)
  refine accepts_of_run hE (permIn_oracle E) hch hs hf hat (fun h hh => ?_) hret
  refine hB program publicInput h hwf fun r w hrw x hc => ?_
  obtain ⟨rfl, hroot⟩ := hh r w hrw
  rw [stable r hroot] at hc
  exact hnv r x hc

end ZkLeanVM.Fs
