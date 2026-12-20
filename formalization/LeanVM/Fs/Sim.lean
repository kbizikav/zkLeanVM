module

public import LeanVM.Fs.Potential

@[expose] public section

/-!
# The verifier's run is a run in the log

The verifier's program, run as the statement's code (`VP.run`) on a proof with a permutation whose
calls are edges of a log (`PermIn`), follows the machine (`sim`): each permutation of the sponge
is an edge with a role, a Merkle path accepted is a path in the log (`ret_merkleVerifyPath`), so
the leaf opened is the one the root's word holds. A run that accepts ends at a role whose program
accepts: the log holds an accepting run (`accepts_of_run`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier

section

variable {m : Type → Type} [Monad m] [MonadSupport m] (π : List F → m (List F)) (E : Edges)

/-- The permutation's calls are edges of the log. -/
def PermIn : Prop :=
  ∀ l y, MonadSupport.mayReturn (π l) y → l.length = 16 → ∃ e ∈ E, e.1.toList = l ∧ y = e.2.toList

variable {π E}

/-! ## The transcript's operations -/

theorem ret_observe_edge (hπ : PermIn π E) {chunk : List F} (hc : chunk.length = 8)
    {σ σ₁ : State} {u : Unit} {e : Edge} (hs : σ.sponge = e.2.toList)
    (h : Ret (observe π chunk) σ u σ₁) :
    ∃ e₁ ∈ E, e₁.1.toList = capY e ++ chunk ∧
      σ₁ = { σ with sponge := e₁.2.toList, rateFresh := true } := by
  unfold observe at h
  simp only [ret_bind, ret_get, ret_liftM, ret_set] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, sponge, _, ⟨hsponge, rfl⟩, rfl⟩ := h
  obtain ⟨e₁, he₁, hx₁, rfl⟩ := hπ _ _ hsponge (by simp [hs, capacity, hc])
  refine ⟨e₁, he₁, ?_, rfl⟩
  rw [hx₁, hs]
  rfl

theorem ret_observeMany_nil {σ σ₁ : State} {u : Unit}
    (h : Ret (observeMany π ([] : List F)) σ u σ₁) : σ₁ = σ := by
  rw [observeMany] at h
  simp only [List.length_nil, Nat.zero_le, ↓reduceDIte, List.isEmpty_nil, ↓reduceIte,
    ret_pure] at h
  exact h.2

theorem ret_observeMany_eight {chunk : List F} (hc : chunk.length = 8) {σ σ₁ : State} {u : Unit}
    (h : Ret (observeMany π chunk) σ u σ₁) : Ret (observe π chunk) σ u σ₁ := by
  rw [observeMany] at h
  have hne : chunk.isEmpty = false := by
    cases chunk with
    | nil => simp at hc
    | cons _ _ => rfl
  simp only [hc, rate, le_refl, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte, Nat.sub_self,
    List.replicate_zero, List.append_nil] at h
  exact h

theorem ret_readPadded_chunk {n : ℕ} {σ σ₁ : State} {l : List F}
    (h : Ret (readPadded π n) σ l σ₁) :
    ∃ (chunk : List F) (σ₀ : State), chunk.length = padded n ∧
      (chunk.drop n).all (· == 0) = true ∧ σ₀.sponge = σ.sponge ∧ σ₀.rateFresh = σ.rateFresh ∧
      Ret (observeMany π chunk) σ₀ () σ₁ ∧ l = chunk.take n := by
  unfold readPadded at h
  simp only [ret_bind, ret_get, ret_require, ret_set, ret_pure] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hsize, rfl⟩, _, _, ⟨hzero, rfl⟩, _, _, rfl, _, _, hobs, rfl,
    rfl⟩ := h
  refine ⟨_, _, ?_, hzero, ?_, ?_, hobs, rfl⟩ <;> try rfl
  have hsize := of_decide_eq_true hsize
  simp only [padded, Array.length_toList, Array.size_extract]
  omega

theorem ret_nextMerkleOpening {σ σ₁ : State} {o : MerkleOpening}
    (h : Ret (nextMerkleOpening : VerifierM m MerkleOpening) σ o σ₁) :
    σ₁.sponge = σ.sponge ∧ σ₁.rateFresh = σ.rateFresh := by
  unfold nextMerkleOpening at h
  simp only [ret_bind, ret_get] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · exact absurd h (not_ret_failure _ _ _)
  · simp only [ret_bind, ret_set, ret_pure] at h
    obtain ⟨_, _, rfl, -, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem ret_fullyConsumed {σ σ₁ : State} {u : Unit}
    (h : Ret (fullyConsumed : VerifierM m Unit) σ u σ₁) : σ₁ = σ := by
  unfold fullyConsumed at h
  simp only [ret_bind, ret_get, ret_require] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, -, rfl⟩ := h
  rfl

/-! ## Where the proof is read -/

/-- A state reads the proof `t`, from a multiple of 8. -/
def ReadsAt (t : Array F) (σ : State) : Prop := σ.transcript = t ∧ σ.offset % 8 = 0

/-- A chunk of 8 of the proof `t`, at a multiple of 8. -/
def RootOf (t : Array F) (r : List F) : Prop :=
  ∃ k, 8 * k + 8 ≤ t.size ∧ r = (t.extract (8 * k) (8 * k + 8)).toList

theorem ret_observe_src {chunk : List F} {σ σ₁ : State} {u : Unit}
    (h : Ret (observe π chunk) σ u σ₁) :
    σ₁.transcript = σ.transcript ∧ σ₁.offset = σ.offset := by
  unfold observe at h
  simp only [ret_bind, ret_get, ret_liftM, ret_set] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨-, rfl⟩, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem ret_observeMany_src : ∀ (n : ℕ) {l : List F} {σ σ₁ : State} {u : Unit}, l.length ≤ n →
    Ret (observeMany π l) σ u σ₁ → σ₁.transcript = σ.transcript ∧ σ₁.offset = σ.offset := by
  intro n
  induction n with
  | zero =>
    intro l σ σ₁ u hl h
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    rw [ret_observeMany_nil h]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro l σ σ₁ u hl h
    rw [observeMany] at h
    split at h
    · split at h
      · rw [ret_pure] at h
        rw [h.2]
        exact ⟨rfl, rfl⟩
      · exact ret_observe_src h
    · next hgt =>
      rw [ret_bind] at h
      obtain ⟨_, σ₀, h₀, h₁⟩ := h
      obtain ⟨a₁, a₂⟩ := ret_observe_src h₀
      obtain ⟨b₁, b₂⟩ := ih (by simp only [List.length_drop, rate] at hgt ⊢; omega) h₁
      exact ⟨b₁.trans a₁, b₂.trans a₂⟩

theorem ret_readPadded_src {n : ℕ} {σ σ₁ : State} {l : List F}
    (h : Ret (readPadded π n) σ l σ₁) :
    σ₁.transcript = σ.transcript ∧ σ₁.offset = σ.offset + padded n ∧
      σ.offset + padded n ≤ σ.transcript.size ∧
      l = ((σ.transcript.extract σ.offset (σ.offset + padded n)).toList).take n := by
  unfold readPadded at h
  simp only [ret_bind, ret_get, ret_require, ret_set, ret_pure] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hsize, rfl⟩, _, _, ⟨-, rfl⟩, _, _, rfl, _, _, hobs, rfl,
    rfl⟩ := h
  obtain ⟨c₁, c₂⟩ := ret_observeMany_src _ le_rfl hobs
  exact ⟨c₁, c₂, of_decide_eq_true hsize, rfl⟩

theorem ReadsAt.read {t : Array F} {n : ℕ} {σ σ₁ : State} {l : List F} (hat : ReadsAt t σ)
    (h : Ret (readPadded π n) σ l σ₁) : ReadsAt t σ₁ := by
  obtain ⟨h1, h2, -, -⟩ := ret_readPadded_src h
  refine ⟨h1.trans hat.1, ?_⟩
  rw [h2]
  have := hat.2
  simp only [padded, rate]
  omega

theorem ReadsAt.sample {t : Array F} {σ σ₁ : State} {l : List F} (hat : ReadsAt t σ)
    (h : Ret (sampleRate : VerifierM m (List F)) σ l σ₁) : ReadsAt t σ₁ := by
  unfold sampleRate at h
  simp only [ret_bind, ret_get, ret_require, ret_set, ret_pure] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨-, rfl⟩, _, _, rfl, rfl, rfl⟩ := h
  exact hat

theorem ReadsAt.opening {t : Array F} {σ σ₁ : State} {o : MerkleOpening} (hat : ReadsAt t σ)
    (h : Ret (nextMerkleOpening : VerifierM m MerkleOpening) σ o σ₁) : ReadsAt t σ₁ := by
  unfold nextMerkleOpening at h
  simp only [ret_bind, ret_get] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · exact absurd h (not_ret_failure _ _ _)
  · simp only [ret_bind, ret_set, ret_pure] at h
    obtain ⟨_, _, rfl, -, rfl⟩ := h
    exact hat

/-- The 8 elements a state reads next are a chunk of the proof. -/
theorem rootOf_read {t : Array F} {σ : State} {l : List F} (hat : ReadsAt t σ)
    (hsize : σ.offset + padded 8 ≤ σ.transcript.size)
    (hl : l = (σ.transcript.extract σ.offset (σ.offset + padded 8)).toList) : RootOf t l := by
  have hp : padded 8 = 8 := rfl
  rw [hp] at hsize hl
  obtain ⟨rfl, ho⟩ := hat
  have hk : 8 * (σ.offset / 8) = σ.offset := by omega
  refine ⟨σ.offset / 8, by omega, ?_⟩
  rw [hk]
  exact hl

/-! ## Merkle paths -/

theorem chunks8_length_eq (xs : List F) (h : xs.length % 8 = 0) :
    ∀ c ∈ chunks8 xs, c.length = 8 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    rw [chunks8]
    split
    · next hle =>
      split
      · simp
      · next hne =>
        intro c hc
        rw [List.mem_singleton] at hc
        rw [hc]
        have : xs.length ≠ 0 := fun h0 => hne (by simp [List.length_eq_zero_iff.mp h0])
        simp only [rate] at hle
        omega
    · next hlt =>
      simp only [rate] at hlt
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp [rate]; omega
      · exact ih (xs.drop rate).length (by simp [rate]; omega) _ (by simp [rate]; omega) rfl c hc

theorem chunks8_total (xs : List F) :
    ((chunks8 xs).reverse.map List.length).foldl (· + ·) 0 = xs.length := by
  have h1 : ((chunks8 xs).reverse.map List.length).foldl (· + ·) 0
      = ((chunks8 xs).reverse.map List.length).sum := (List.sum_eq_foldl).symm
  rw [h1, List.map_reverse, List.sum_reverse, ← List.length_flatten, chunks8_flatten]

/-- The sponge of a leaf's hash, from an edge of a chain. -/
theorem leaf_fold (hπ : PermIn π E) {iv c₀ : List F} :
    ∀ (rest : List (List F)) (e : Edge) (steps : List Step) (full out : List F) (σ σ' : State),
      (∀ c ∈ rest, c.length = 8) → full = e.2.toList → Chain E iv c₀ steps e →
      Ret (rest.foldlM (fun (full : List F) chunk =>
        (liftM (π (full.take capacity ++ chunk)) : VerifierM m (List F))) full) σ out σ' →
      σ' = σ ∧ ∃ e', Chain E iv c₀ (rest.reverse.map absStep ++ steps) e' ∧ out = e'.2.toList := by
  intro rest
  induction rest with
  | nil =>
    intro e steps full out σ σ' _ hfull hch h
    rw [List.foldlM_nil, ret_pure] at h
    exact ⟨h.2, e, by simpa using hch, h.1.trans hfull⟩
  | cons c rest ih =>
    intro e steps full out σ σ' hlen hfull hch h
    rw [List.foldlM_cons, ret_bind] at h
    obtain ⟨full₁, σ₁, h₁, h₂⟩ := h
    rw [ret_liftM] at h₁
    obtain ⟨h₁, rfl⟩ := h₁
    have hc : c.length = 8 := hlen c List.mem_cons_self
    obtain ⟨e₁, he₁, hx₁, rfl⟩ := hπ _ _ h₁ (by simp [hfull, capacity, hc])
    have hch₁ : Chain E iv c₀ (absStep c :: steps) e₁ :=
      .step hch he₁ (by rw [absStep_input, hx₁, hfull]; rfl)
    obtain ⟨hσ, e', hch', hout⟩ := ih e₁ _ _ out _ _
      (fun c' hc' => hlen c' (List.mem_cons_of_mem _ hc')) rfl hch₁ h₂
    refine ⟨hσ, e', ?_, hout⟩
    simpa [List.reverse_cons, List.map_append] using hch'

/-- A leaf's hash is a chain in the log. -/
theorem ret_spongeHash (hπ : PermIn π E) {chunks : List (List F)} {σ σ' : State} {d : List F}
    (hlen : (chunks.map List.length).foldl (· + ·) 0 % 8 = 0 → ∀ c ∈ chunks, c.length = 8)
    (h : Ret (spongeHash π chunks) σ d σ') :
    σ' = σ ∧ ∃ c rest e, chunks = c :: rest ∧
      Chain E (leafIv chunks) c (rest.reverse.map absStep) e ∧ d = rateY e := by
  unfold spongeHash at h
  simp only [ret_bind, ret_require, ret_pure] at h
  obtain ⟨_, _, ⟨hreq, rfl⟩, full, σ₁, hfold, rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, rate] at hreq
  have hlen := hlen hreq.1
  cases chunks with
  | nil => simp at hreq
  | cons c rest =>
    rw [List.foldlM_cons, ret_bind] at hfold
    obtain ⟨full₁, σ₂, h₁, h₂⟩ := hfold
    rw [ret_liftM] at h₁
    obtain ⟨h₁, rfl⟩ := h₁
    have hc : c.length = 8 := hlen c List.mem_cons_self
    have htake : (natToF ((List.map List.length (c :: rest)).foldl (· + ·) 0)
        :: List.replicate (capacity - 1) 0 ++ List.replicate rate 0).take capacity
        = leafIv (c :: rest) := by
      simp [capacity, leafIv]
    rw [htake] at h₁
    obtain ⟨e₁, he₁, hx₁, rfl⟩ := hπ _ _ h₁ (by simp [leafIv, hc])
    obtain ⟨hσ, e', hch', hout⟩ := leaf_fold hπ rest e₁ [] _ full _ _
      (fun c' hc' => hlen c' (List.mem_cons_of_mem _ hc')) rfl (.first he₁ hx₁) h₂
    refine ⟨hσ, c, rest, e', rfl, by simpa using hch', ?_⟩
    rw [hout]
    rfl

/-- Two digests compressed: an edge of the log, and its digest. -/
theorem ret_compress (hπ : PermIn π E) {l r : List F} {σ σ' : State} {d : List F}
    (hl : l.length = 8) (hr : r.length = 8) (h : Ret (compress π l r) σ d σ') :
    σ' = σ ∧ ∃ e ∈ E, e.1.toList = l ++ r ∧ d = dig e := by
  unfold compress at h
  simp only [ret_bind, ret_liftM, ret_pure] at h
  obtain ⟨permuted, _, ⟨hp, rfl⟩, rfl, rfl⟩ := h
  obtain ⟨e, he, hx, rfl⟩ := hπ _ _ hp (by simp [hl, hr])
  refine ⟨rfl, e, he, hx, ?_⟩
  rw [List.take_zipWith, ← hx]
  rfl

/-- The nodes of a path are steps of a chain in the log. -/
theorem ret_path_fold (hπ : PermIn π E) {iv c₀ : List F}
    (f : List F × ℕ → List F → VerifierM m (List F × ℕ))
    (hf : ∀ cur idx sib, f (cur, idx) sib =
      if idx % 2 = 0 then compress π cur sib >>= fun next => pure (next, idx / 2)
      else compress π sib cur >>= fun next => pure (next, idx / 2)) :
    ∀ (sibs : List (List F)) (first : Bool) (idx : ℕ) (e : Edge) (steps : List Step)
      (cur : List F) (σ σ' : State) (out : List F × ℕ),
      (∀ s ∈ sibs, s.length = 8) → Chain E iv c₀ steps e →
      cur = (if first then rateY e else dig e) →
      Ret (sibs.foldlM f (cur, idx)) σ out σ' →
      σ' = σ ∧ ∃ e', Chain E iv c₀ ((nodeSteps first idx sibs).reverse ++ steps) e' ∧
        (out.1 = if sibs = [] then cur else dig e') ∧ (sibs = [] → e' = e) := by
  intro sibs
  induction sibs with
  | nil =>
    intro first idx e steps cur σ σ' out _ hch hcur h
    rw [List.foldlM_nil, ret_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, e, by simpa [nodeSteps] using hch, by simp, fun _ => rfl⟩
  | cons sib sibs ih =>
    intro first idx e steps cur σ σ' out hlen hch hcur h
    rw [List.foldlM_cons, ret_bind] at h
    obtain ⟨⟨next, idx'⟩, σ₁, h₁, h₂⟩ := h
    rw [hf] at h₁
    have h₁ : ∃ next' σ₁', Ret (if idx % 2 = 0 then compress π cur sib else compress π sib cur)
        σ next' σ₁' ∧ Ret (pure (next', idx / 2) : VerifierM m (List F × ℕ)) σ₁' (next, idx') σ₁ := by
      by_cases hpar : idx % 2 = 0
      · rw [ite_eq_left hpar] at h₁ ⊢; exact (ret_bind _ _ _ _ _).mp h₁
      · rw [ite_eq_right hpar] at h₁ ⊢; exact (ret_bind _ _ _ _ _).mp h₁
    obtain ⟨next', σ₁', hcomp, hpure⟩ := h₁
    rw [ret_pure] at hpure
    obtain ⟨hpair, rfl⟩ := hpure
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hsib : sib.length = 8 := hlen sib List.mem_cons_self
    have hcurlen : cur.length = 8 := by
      rw [hcur]; split
      · exact rateOf_length _
      · exact dig_length _
    -- the node's edge
    have hnode : σ₁ = σ ∧ ∃ e₁ ∈ E,
        e₁.1.toList = (Step.mk (if first then .rateY else .dig) (decide (idx % 2 = 0)) sib).input e
          ∧ next = dig e₁ := by
      have hsel : (if first then Sel.rateY else Sel.dig).get e = cur := by
        rw [hcur]; cases first <;> rfl
      by_cases hpar : idx % 2 = 0
      · rw [ite_eq_left hpar] at hcomp
        obtain ⟨hσ, e₁, he₁, hx₁, hd⟩ := ret_compress hπ hcurlen hsib hcomp
        exact ⟨hσ, e₁, he₁, by simp [Step.input, hpar, hsel, hx₁], hd⟩
      · rw [ite_eq_right hpar] at hcomp
        obtain ⟨hσ, e₁, he₁, hx₁, hd⟩ := ret_compress hπ hsib hcurlen hcomp
        exact ⟨hσ, e₁, he₁, by simp [Step.input, hpar, hsel, hx₁], hd⟩
    obtain ⟨rfl, e₁, he₁, hx₁, rfl⟩ := hnode
    obtain ⟨hσ, e', hch', hout, hnil⟩ := ih false (idx / 2) e₁ _ (dig e₁) _ σ' out
      (fun s hs => hlen s (List.mem_cons_of_mem _ hs)) (.step hch he₁ hx₁) rfl h₂
    refine ⟨hσ, e', ?_, ?_, fun h => absurd h (List.cons_ne_nil _ _)⟩
    · simpa [nodeSteps, List.reverse_cons, List.append_assoc] using hch'
    · rw [hout, ite_eq_right (List.cons_ne_nil _ _)]
      split
      · next hs => rw [hnil hs]
      · rfl

/-- **A Merkle path the verifier accepts is a path in the log.** -/
theorem ret_merkleVerifyPath (hπ : PermIn π E) {root : List F} {lh idx : ℕ} {o : MerkleOpening}
    {σ σ' : State} {u : Unit} (h : Ret (merkleVerifyPath π root lh idx o) σ u σ') :
    σ' = σ ∧ PathIn E root lh idx o.leafData := by
  unfold merkleVerifyPath at h
  simp only [ret_bind, ret_require] at h
  obtain ⟨_, _, ⟨hlen, rfl⟩, _, _, ⟨hall, rfl⟩, leaf, σ₁, hleaf, ⟨cur, idx'⟩, σ₂, hfold, hroot,
    rfl⟩ := h
  have hlen : o.path.length = lh := by simpa using hlen
  have hall : ∀ s ∈ o.path, s.length = 8 := by simpa using hall
  obtain ⟨rfl, c, rest, e, hc, hch, rfl⟩ := ret_spongeHash hπ
    (fun h => by
      rw [chunks8_total] at h
      intro c hc
      exact chunks8_length_eq _ h c (List.mem_reverse.mp hc)) hleaf
  obtain ⟨rfl, e', hch', hout, -⟩ := ret_path_fold hπ _ (fun _ _ _ => rfl) o.path true idx e _
    (rateY e) _ _ _ hall hch rfl hfold
  have hroot : root = cur := by simpa using hroot
  simp only at hout
  by_cases h0 : lh = 0
  · have hnil : o.path = [] := List.length_eq_zero_iff.mp (hlen.trans h0)
    refine ⟨rfl, c, rest, o.path, e, hc, hlen, ?_, ?_⟩
    · simpa [hnil, leafSteps, nodeSteps] using hch
    · rw [hroot, hout, ite_eq_left hnil, ite_eq_left h0]
  · have hne : o.path ≠ [] := fun h => h0 (by rw [← hlen, h]; rfl)
    refine ⟨rfl, c, rest, o.path, e', hc, hlen, hch', ?_⟩
    rw [hroot, hout, ite_eq_right hne, ite_eq_right h0]

end

/-! ## The machine's moves -/

theorem advance_absorb {W : List F → Word} {G : List Ev → VP Bool → Prop} {st : MState}
    {chunk : List F} {h : List Ev} {c : List F} {k : VP Bool} {v : View}
    (hs : settle st.h st.p st.v = (h, .absorb c k, v)) :
    advance W G st chunk = if pad8 c = chunk then some ⟨st.dm, h, k, v, []⟩ else none := by
  unfold advance; rw [hs]

theorem advance_read {W : List F → Word} {G : List Ev → VP Bool → Prop} {st : MState}
    {chunk : List F} {h : List Ev} {n : ℕ} {k : List F → VP Bool} {v : View}
    (hs : settle st.h st.p st.v = (h, .read (n + 1) k, v)) :
    advance W G st chunk =
      if (st.got ++ chunk).length < padded (n + 1) then
        some ⟨st.dm, h, .read (n + 1) k, v, st.got ++ chunk⟩
      else if ((st.got ++ chunk).drop (n + 1)).all (· == 0) then
        some ⟨G (h ++ [Ev.read ((st.got ++ chunk).take (n + 1))])
            (k ((st.got ++ chunk).take (n + 1))),
          h ++ [Ev.read ((st.got ++ chunk).take (n + 1))], k ((st.got ++ chunk).take (n + 1)), v, []⟩
      else none := by
  unfold advance; rw [hs]

theorem advance_commit {W : List F → Word} {G : List Ev → VP Bool → Prop} {st : MState}
    {chunk : List F} {h : List Ev} {k : List F → VP Bool} {v : View}
    (hs : settle st.h st.p st.v = (h, .commit k, v)) :
    advance W G st chunk = some ⟨G (h ++ [Ev.commit chunk (W chunk)]) (k chunk),
      h ++ [Ev.commit chunk (W chunk)], k chunk, v, []⟩ := by
  unfold advance; rw [hs]

theorem wordOf_mem {h : List Ev} {root : List F} {w : Word} (hw : wordOf h root = some w) :
    Ev.commit root w ∈ h := by
  unfold wordOf at hw
  obtain ⟨ev, hev, h⟩ := List.exists_of_findSome?_eq_some hw
  cases ev with
  | commit r w' =>
    simp only at h
    split at h
    · next hr => cases h; rw [← hr]; exact hev
    · cases h
  | read _ => cases h
  | rate _ => cases h

theorem look_commit {h : List Ev} {v : View} {r : List F} {w : Word}
    (hm : Ev.commit r w ∈ look h v) : Ev.commit r w ∈ h := by
  unfold look at hm
  split at hm
  · exact hm
  · rcases List.mem_append.mp hm with hm | hm
    · exact hm
    · simp at hm

/-! ## The run -/

section

variable {m : Type → Type} [Monad m] [MonadSupport m] {π : List F → m (List F)} {E : Edges}
  {S : Type} {fam : Family S}

theorem ret_sampleRate' {σ σ₁ : State} {l : List F}
    (h : Ret (sampleRate : VerifierM m (List F)) σ l σ₁) :
    σ.rateFresh = true ∧ l = σ.sponge.drop capacity ∧ σ₁.sponge = σ.sponge ∧
      σ₁.rateFresh = false := by
  unfold sampleRate at h
  simp only [ret_bind, ret_get, ret_require, ret_set, ret_pure] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hf, rfl⟩, _, _, rfl, rfl, rfl⟩ := h
  exact ⟨hf, rfl, rfl, rfl⟩

/-- **A message of the prover, absorbed chunk by chunk**: the run moves with it, to the message
read. -/
theorem sim_read (hπ : PermIn π E) {s : S} {h : List Ev} {n : ℕ} {k : List F → VP Bool}
    {v : View} :
    ∀ (j : ℕ) (rest : List F) (e : Edge) (st : MState) (σ σ₁ : State),
      rest.length = 8 * (j + 1) → st.got.length + rest.length = padded (n + 1) →
      ((st.got ++ rest).drop (n + 1)).all (· == 0) = true →
      Role fam E e s st → settle st.h st.p st.v = (h, .read (n + 1) k, v) →
      σ.sponge = e.2.toList → Ret (observeMany π rest) σ () σ₁ →
      ∃ e₁, Role fam E e₁ s ⟨fam.G s (h ++ [Ev.read ((st.got ++ rest).take (n + 1))])
            (k ((st.got ++ rest).take (n + 1))),
          h ++ [Ev.read ((st.got ++ rest).take (n + 1))], k ((st.got ++ rest).take (n + 1)),
          View.permuted (rateY e₁), []⟩ ∧ σ₁.sponge = e₁.2.toList ∧ σ₁.rateFresh = true := by
  intro j
  induction j with
  | zero =>
    intro rest e st σ σ₁ hlen hpad hzero hr hset hs hobs
    have hc : rest.length = 8 := by omega
    obtain ⟨e₁, he₁, hx₁, rfl⟩ := ret_observe_edge hπ hc hs (ret_observeMany_eight hc hobs)
    have hadv := advance_read (W := wordIn E) (G := fam.G s) (chunk := rest) hset
    rw [ite_eq_right (by rw [List.length_append]; omega), ite_eq_left hzero] at hadv
    exact ⟨e₁, Role.step hr he₁ hx₁ hadv, rfl, rfl⟩
  | succ j ih =>
    intro rest e st σ σ₁ hlen hpad hzero hr hset hs hobs
    rw [observeMany, dite_eq_right (by simp only [rate]; omega), ret_bind] at hobs
    obtain ⟨_, σ₀, hobs₀, hobs⟩ := hobs
    have hc : (rest.take rate).length = 8 := by simp only [List.length_take, rate]; omega
    obtain ⟨e₁, he₁, hx₁, rfl⟩ := ret_observe_edge hπ hc hs hobs₀
    have hadv := advance_read (W := wordIn E) (G := fam.G s) (chunk := rest.take rate) hset
    rw [ite_eq_left (by rw [List.length_append, hc]; omega)] at hadv
    have hne : st.got ++ rest.take rate ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_append, hc] at this
      simp at this
    have hr₁ := Role.step hr he₁ hx₁ hadv
    have hland : (MState.mk st.dm h (.read (n + 1) k) v (st.got ++ rest.take rate)).land
        (rateY e₁) = ⟨st.dm, h, .read (n + 1) k, v, st.got ++ rest.take rate⟩ := by
      unfold MState.land; rw [ite_eq_right hne]
    rw [hland] at hr₁
    have hgot : (st.got ++ rest.take rate) ++ rest.drop rate = st.got ++ rest := by
      rw [List.append_assoc, List.take_append_drop]
    obtain ⟨e₂, hr₂, hs₂, hf₂⟩ := ih (rest.drop rate) e₁ _ _ σ₁
      (by simp only [List.length_drop, rate]; omega)
      (by
        have := hc
        simp only [List.length_append, List.length_drop, rate] at hpad this ⊢
        omega)
      (by rw [hgot]; exact hzero) hr₁ (by simp only [settle]) rfl hobs
    refine ⟨e₂, ?_, hs₂, hf₂⟩
    rw [← hgot]
    exact hr₂

/-- The position of each prover message in the corresponding proof. Rates are
sampled locally, while a commitment occupies a full eight-element chunk. -/
def OnTape (t : Array F) : ℕ → List Ev → Prop
  | _, [] => True
  | off, .rate _ :: rest => OnTape t off rest
  | off, .read xs :: rest =>
    xs = ((t.extract off (off + padded xs.length)).toList.take xs.length) ∧
    OnTape t (off + padded xs.length) rest
  | off, .commit r _ :: rest =>
    off + 8 ≤ t.size ∧ r = (t.extract off (off + 8)).toList ∧ OnTape t (off + 8) rest

/-- Preserve an arbitrary property of the history by appending the exact messages
read from the transcript. This lets the extractor use the first commitment directly. -/
private def Carries (t : Array F) (P : List Ev → Prop) (h : List Ev) (off : ℕ) : Prop :=
  ∀ rest, OnTape t off rest → P (h ++ rest)

private theorem Carries.look {t : Array F} {P : List Ev → Prop} {h : List Ev} {off : ℕ}
    (keep : Carries t P h off) (v : View) : Carries t P (look h v) off := by
  unfold LeanVM.Fs.look
  split
  · exact keep
  · intro rest ok
    rw [List.append_assoc]
    exact keep (.rate v.rate :: rest) ok

private theorem Carries.read {t : Array F} {P : List Ev → Prop} {h : List Ev}
    {σ σ₁ : State} {n : ℕ} {xs : List F} (keep : Carries t P h σ.offset)
    (hat : ReadsAt t σ) (read : Ret (readPadded π n) σ xs σ₁) :
    Carries t P (h ++ [.read xs]) σ₁.offset := by
  obtain ⟨_, off, enough, values⟩ := ret_readPadded_src read
  have len : xs.length = n := by
    rw [values, List.length_take, Array.length_toList, Array.size_extract]
    have := le_padded n
    omega
  intro rest ok
  rw [List.append_assoc]
  refine keep (.read xs :: rest) ?_
  rw [OnTape, len]
  rw [hat.1] at values
  rw [off] at ok
  exact ⟨values, ok⟩

private theorem Carries.commit {t : Array F} {P : List Ev → Prop} {h : List Ev}
    {σ σ₁ : State} {xs : List F} (keep : Carries t P h σ.offset)
    (hat : ReadsAt t σ) (read : Ret (readPadded π 8) σ xs σ₁) (w : Word) :
    Carries t P (h ++ [.commit xs w]) σ₁.offset := by
  obtain ⟨_, off, enough, values⟩ := ret_readPadded_src read
  rw [List.take_of_length_le (by
    simp only [Array.length_toList, Array.size_extract, padded, rate]
    omega)] at values
  intro rest ok
  rw [List.append_assoc]
  refine keep (.commit xs w :: rest) ?_
  rw [OnTape]
  rw [hat.1] at values enough
  rw [off] at ok
  exact ⟨enough, values, ok⟩

private theorem sample_offset {σ σ' : State} {r : List F}
    (hs : Ret (sampleRate : VerifierM m (List F)) σ r σ') : σ'.offset = σ.offset := by
  unfold sampleRate at hs
  simp only [ret_bind, ret_get, ret_require, ret_set, ret_pure] at hs
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨-, rfl⟩, _, _, rfl, rfl, rfl⟩ := hs
  rfl

private theorem opening_offset {σ σ' : State} {o : MerkleOpening}
    (ho : Ret (nextMerkleOpening : VerifierM m MerkleOpening) σ o σ') :
    σ'.offset = σ.offset := by
  unfold nextMerkleOpening at ho
  simp only [ret_bind, ret_get] at ho
  obtain ⟨_, _, ⟨rfl, rfl⟩, ho⟩ := ho
  split at ho
  · exact absurd ho (not_ret_failure _ _ _)
  · simp only [ret_bind, ret_set, ret_pure] at ho
    obtain ⟨_, _, rfl, -, rfl⟩ := ho
    rfl

/-- **The verifier's run follows the machine**: from an edge with a role, the program left to
that edge's next permutation, a run that accepts ends at a role whose program accepts, on a
history whose roots are chunks of the proof and whose words are those the roots hold in the
log. -/
private theorem sim_preserves (P : List Ev → Prop) (hE : NoFail E) (hπ : PermIn π E) {s : S} (t : Array F) (p : VP Bool) :
    ∀ (h : List Ev) (v : View) (σ σ' : State) (e : Edge) (st : MState),
      Role fam E e s st → st.got = [] → settle h p v = settle st.h st.p st.v →
      Start (fam.prog s) ⟨h, p, v⟩ → σ.sponge = e.2.toList → v.rate = rateY e →
      σ.rateFresh = v.fresh → ReadsAt t σ →
      (∀ r w, Ev.commit r w ∈ h → w = wordIn E r ∧ RootOf t r) →
      Carries t P h σ.offset → Ret (p.run π) σ true σ' →
      ∃ e' st', Role fam E e' s st' ∧ (settle st'.h st'.p st'.v).2.1 = .ret true ∧
        P (settle st'.h st'.p st'.v).1 ∧
        ∀ r w, Ev.commit r w ∈ (settle st'.h st'.p st'.v).1 → w = wordIn E r ∧ RootOf t r := by
  induction p with
  | ret a =>
    intro h v σ σ' e st hr _ hset _ _ _ _ _ hw keep hrun
    rw [VP.run, ret_pure] at hrun
    obtain ⟨rfl, -⟩ := hrun
    refine ⟨e, st, hr, ?_, ?_, ?_⟩
    · rw [← hset]
      simp only [settle]
    · rw [← hset]
      simpa only [settle, List.append_nil] using keep [] (by trivial)
    · rw [← hset]
      simp only [settle]
      exact hw
  | fail =>
    intro h v σ σ' e st _ _ _ _ _ _ _ _ _ _ hrun
    rw [VP.run] at hrun
    exact absurd hrun (not_ret_failure _ _ _)
  | absorb c k ih =>
    intro h v σ σ' e st hr _ hset _ hs _ _ hat hw keep hrun
    rw [VP.run, ret_bind] at hrun
    obtain ⟨_, σ₁, hobs, hk⟩ := hrun
    obtain ⟨e₁, he₁, hx₁, rfl⟩ := ret_observe_edge hπ (pad8_length c) hs hobs
    have hset' : settle st.h st.p st.v = (h, .absorb c k, v) := by rw [← hset]; simp only [settle]
    have hadv := advance_absorb (W := wordIn E) (G := fam.G s) (chunk := pad8 c) hset'
    rw [ite_eq_left rfl] at hadv
    have hr₁ := Role.step hr he₁ hx₁ hadv
    have hreach := hr₁.reach
    rw [land_h, land_p, land_v _ _ rfl] at hreach
    exact ih h (View.permuted (rateY e₁)) { σ with sponge := e₁.2.toList, rateFresh := true } σ'
      e₁ _ hr₁ (by rw [land_got])
      (by rw [land_h, land_p, land_v _ _ rfl]) hreach rfl rfl rfl hat hw keep hk
  | sample k ih =>
    intro h v σ σ' e st hr hgot hset hstart hs hv hfv hat hw keep hrun
    rw [VP.run, ret_bind] at hrun
    obtain ⟨l, σ₁, hsamp, hk⟩ := hrun
    obtain ⟨hf, rfl, hsp, hfr⟩ := ret_sampleRate' hsamp
    have hfresh : v.fresh = true := by rw [← hfv]; exact hf
    have hl : σ.sponge.drop capacity = v.rate := by rw [hv, hs]; rfl
    rw [hl] at hk
    obtain ⟨r, hreach⟩ := hstart
    exact ih v.rate (look h v) ⟨v.rate, true, false⟩ σ₁ σ' e st hr hgot
      (by rw [← hset]; simp only [settle, hfresh, ↓reduceIte]) ⟨r, Reach.sample hreach hfresh⟩
      (hsp.trans hs) hv hfr (hat.sample hsamp) (fun r w hm => hw r w (look_commit hm))
      (by rw [sample_offset hsamp]; exact keep.look v) hk
  | peek k ih =>
    intro h v σ σ' e st hr hgot hset hstart hs hv hfv hat hw keep hrun
    rw [VP.run, ret_bind] at hrun
    obtain ⟨σa, σb, hget, hk⟩ := hrun
    rw [ret_get] at hget
    rw [hget.1, hget.2] at hk
    have hl : σ.sponge.getD capacity 0 = v.rate.getD 0 0 := by
      rw [hv, hs]
      simp [rateY, rateOf, capacity, List.getD_eq_getElem?_getD]
    rw [hl] at hk
    obtain ⟨r, hreach⟩ := hstart
    exact ih _ (look h v) ⟨v.rate, true, v.fresh⟩ σ σ' e st hr hgot
      (by rw [← hset]; simp only [settle]) ⟨r, Reach.peek hreach⟩ hs hv hfv hat
      (fun r w hm => hw r w (look_commit hm)) (keep.look v) hk
  | read n k ih =>
    intro h v σ σ' e st hr hgot hset hstart hs hv hfv hat hw keep hrun
    rw [VP.run, ret_bind] at hrun
    obtain ⟨l, σ₁, hread, hk⟩ := hrun
    have more := keep.read hat hread
    have hat₁ := hat.read hread
    obtain ⟨chunk, σ₀, hlen, hzero, hsp, hfr, hobs, rfl⟩ := ret_readPadded_chunk hread
    cases n with
    | zero =>
      have hnil : chunk = [] := List.length_eq_zero_iff.mp (by rw [hlen]; rfl)
      subst hnil
      have := ret_observeMany_nil hobs
      subst this
      obtain ⟨r, hreach⟩ := hstart
      exact ih [] h v σ₁ σ' e st hr hgot (by rw [← hset]; simp only [settle])
        ⟨r, Reach.readNone hreach⟩ (hsp.trans hs) hv (hfr.trans hfv) hat₁ hw
        (by rw [(ret_readPadded_src hread).2.1]; exact keep) hk
    | succ n =>
      obtain ⟨j, hj⟩ : ∃ j, chunk.length = 8 * (j + 1) :=
        ⟨(n + 1 + rate - 1) / rate - 1, by rw [hlen]; simp only [padded, rate]; omega⟩
      have hset' : settle st.h st.p st.v = (h, .read (n + 1) k, v) := by
        rw [← hset]; simp only [settle]
      obtain ⟨e₁, hr₁, hs₁, hf₁⟩ := sim_read hπ j chunk e st σ₀ σ₁ hj
        (by rw [hgot]; simpa using hlen) (by rw [hgot]; simpa using hzero) hr hset'
        (hsp.trans hs) hobs
      rw [hgot, List.nil_append] at hr₁
      refine ih _ _ (View.permuted (rateY e₁)) σ₁ σ' e₁ _ hr₁ rfl rfl hr₁.reach hs₁ rfl hf₁ hat₁
        (fun r w hm => ?_) more hk
      rcases List.mem_append.mp hm with hm | hm
      · exact hw r w hm
      · simp at hm
  | commit k ih =>
    intro h v σ σ' e st hr _ hset _ hs _ _ hat hw keep hrun
    rw [VP.run, ret_bind] at hrun
    obtain ⟨l, σ₁, hread, hk⟩ := hrun
    have hat₁ := hat.read hread
    have more := keep.commit hat hread
    have hsrc := ret_readPadded_src hread
    obtain ⟨chunk, σ₀, hlen, -, hsp, -, hobs, rfl⟩ := ret_readPadded_chunk hread
    have hc : chunk.length = 8 := by rw [hlen]; rfl
    have hroot : RootOf t chunk := by
      refine rootOf_read hat hsrc.2.2.1 ?_
      have h4 := hsrc.2.2.2
      rw [List.take_of_length_le hc.le, List.take_of_length_le (by
        simp only [Array.length_toList, Array.size_extract, padded, rate]; omega)] at h4
      exact h4
    rw [List.take_of_length_le hc.le] at hk more
    obtain ⟨e₁, he₁, hx₁, rfl⟩ :=
      ret_observe_edge hπ hc (hsp.trans hs) (ret_observeMany_eight hc hobs)
    have hset' : settle st.h st.p st.v = (h, .commit k, v) := by rw [← hset]; simp only [settle]
    have hr₁ := Role.step hr he₁ hx₁ (advance_commit (W := wordIn E) (G := fam.G s) (chunk := chunk) hset')
    have hreach := hr₁.reach
    rw [land_h, land_p, land_v _ _ rfl] at hreach
    refine ih chunk _ (View.permuted (rateY e₁)) _ σ' e₁ _ hr₁ (by rw [land_got])
      (by rw [land_h, land_p, land_v _ _ rfl]) hreach rfl rfl rfl hat₁ (fun r w hm => ?_) (more _) hk
    rcases List.mem_append.mp hm with hm | hm
    · exact hw r w hm
    · rw [List.mem_singleton] at hm
      cases hm
      exact ⟨rfl, hroot⟩
  | opening root lh i pre k ih =>
    intro h v σ σ' e st hr hgot hset hstart hs hv hfv hat hw keep hrun
    rw [VP.run] at hrun
    simp only [ret_bind, ret_require] at hrun
    obtain ⟨o, σ₁, hopen, _, _, ⟨hpre, rfl⟩, _, σ₂, hpath, hk⟩ := hrun
    obtain ⟨hsp, hfr⟩ := ret_nextMerkleOpening hopen
    obtain ⟨rfl, hpathIn⟩ := ret_merkleVerifyPath hπ hpath
    have hans : answer h root lh i = some o.leafData := by
      obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp (fam.opens s hstart)
      unfold answer
      rw [hw', Option.bind_some, (hw root w (wordOf_mem hw')).1]
      exact wordIn_eq_some hE hpathIn
    obtain ⟨r, hreach⟩ := hstart
    exact ih o.leafData h v _ σ' e st hr hgot
      (by rw [← hset]; simp only [settle, hans, hpre, ↓reduceIte])
      ⟨r, Reach.opening hreach hans hpre⟩ (hsp.trans hs) hv (hfr.trans hfv) (hat.opening hopen)
      hw (by rw [opening_offset hopen]; exact keep) hk
  | consumed k ih =>
    intro h v σ σ' e st hr hgot hset hstart hs hv hfv hat hw keep hrun
    rw [VP.run, ret_bind] at hrun
    obtain ⟨_, σ₁, hc, hk⟩ := hrun
    have := ret_fullyConsumed hc
    subst this
    obtain ⟨r, hreach⟩ := hstart
    exact ih h v _ σ' e st hr hgot (by rw [← hset]; simp only [settle])
      ⟨r, Reach.consumed hreach⟩ hs hv hfv hat hw keep hk

/-- **The verifier's run follows the machine**: from an edge with a role, the program left to
that edge's next permutation, a run that accepts ends at a role whose program accepts, on a
history whose roots are chunks of the proof and whose words are those the roots hold in the
log. -/
theorem sim (hE : NoFail E) (hπ : PermIn π E) {s : S} (t : Array F) (p : VP Bool) :
    ∀ (h : List Ev) (v : View) (σ σ' : State) (e : Edge) (st : MState),
      Role fam E e s st → st.got = [] → settle h p v = settle st.h st.p st.v →
      Start (fam.prog s) ⟨h, p, v⟩ → σ.sponge = e.2.toList → v.rate = rateY e →
      σ.rateFresh = v.fresh → ReadsAt t σ →
      (∀ r w, Ev.commit r w ∈ h → w = wordIn E r ∧ RootOf t r) →
      Ret (p.run π) σ true σ' →
      ∃ e' st', Role fam E e' s st' ∧ (settle st'.h st'.p st'.v).2.1 = .ret true ∧
        ∀ r w, Ev.commit r w ∈ (settle st'.h st'.p st'.v).1 → w = wordIn E r ∧ RootOf t r := by
  intro h v σ σ' e st hr hg he hi hs hv hf hat hw hrun
  obtain ⟨a, b, role, stop, _, words⟩ := sim_preserves (fun _ => True) hE hπ t p
    h v σ σ' e st hr hg he hi hs hv hf hat hw (fun _ _ => trivial) hrun
  exact ⟨a, b, role, stop, words⟩

/-- **A run of the verifier's program that accepts is an accepting run in the log**: from the
sponge of the session's seed, if the histories whose roots are chunks of the proof and whose
words are the log's are bad. -/
theorem accepts_of_run_on_tape (hE : NoFail E) (hπ : PermIn π E) {s : S} {e : Edge} {σ σ' : State}
    {t : Array F} (hseed : Chain E (fam.iv s) (fam.c₀ s) (fam.steps s) e)
    (hs : σ.sponge = e.2.toList) (hf : σ.rateFresh = true) (hat : ReadsAt t σ)
    (hB : ∀ h, OnTape t σ.offset h → (∀ r w, Ev.commit r w ∈ h → w = wordIn E r ∧ RootOf t r) → fam.B s h)
    (hrun : Ret ((fam.prog s).run π) σ true σ') : Accepts fam E := by
  have hr : Role fam E e s ((MState.init (fam.prog s)).land (rateY e)) := Role.seed hseed
  have hreach := hr.reach
  rw [land_h, land_p, land_v _ _ rfl] at hreach
  obtain ⟨e', st', hr', hret, onTape, hw⟩ := sim_preserves (OnTape t σ.offset) hE hπ t (fam.prog s) [] (View.permuted (rateY e)) σ σ' e
    _ hr (by rw [land_got]; rfl) (by rw [land_h, land_p, land_v _ _ rfl]; rfl) hreach hs rfl hf
    hat (by simp) (fun _ ok => ok) hrun
  exact ⟨s, e', st', hr', hret, hB _ onTape hw⟩

/-- **A run of the verifier's program that accepts is an accepting run in the log**: from the
sponge of the session's seed, if the histories whose roots are chunks of the proof and whose
words are the log's are bad. -/
theorem accepts_of_run (hE : NoFail E) (hπ : PermIn π E) {s : S} {e : Edge} {σ σ' : State}
    {t : Array F} (hseed : Chain E (fam.iv s) (fam.c₀ s) (fam.steps s) e)
    (hs : σ.sponge = e.2.toList) (hf : σ.rateFresh = true) (hat : ReadsAt t σ)
    (hB : ∀ h, (∀ r w, Ev.commit r w ∈ h → w = wordIn E r ∧ RootOf t r) → fam.B s h)
    (hrun : Ret ((fam.prog s).run π) σ true σ') : Accepts fam E := by
  exact accepts_of_run_on_tape hE hπ hseed hs hf hat (fun h _ => hB h) hrun

end

end LeanVM.Fs
