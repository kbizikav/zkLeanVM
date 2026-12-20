module

public import LeanVM.Fs.Experiment
public import LeanVM.Fs.Prog

@[expose] public section

/-!
# What a verification costs

An accepting verifier makes few calls of the permutation and reads a short proof. A program's
cost is counted on the tree (`VP.costs`): an absorption is a call, reading `n` elements is a call
by chunk of 8, a Merkle opening a call by chunk of 8 of the leaf and one by level. The count
bounds all calls including repeats and, eight times, the elements read (`run_costs`),
since every chunk read is absorbed.

The transcript's operations make at most so many calls whatever they are answered
(`CostV`, from the statement's `QueryCostAtMost`), and a run on the model splits along a
sequence (`runsV_bind`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier

variable {α β : Type}

/-! ## Calls on every path -/

theorem qc_mono {x : Comp α} : ∀ {n n' : ℕ}, n ≤ n' →
    x.QueryCostAtMost permutationCallCost n → x.QueryCostAtMost permutationCallCost n' := by
  induction x with
  | pure a => intro _ _ _ _; trivial
  | query q k ih =>
    intro n n' hn h
    exact ⟨le_trans h.1 hn, fun r => ih r (by omega) (h.2 r)⟩

theorem qc_bind (x : Comp α) (f : α → Comp β) : ∀ {n₁ n₂ : ℕ},
    x.QueryCostAtMost permutationCallCost n₁ →
    (∀ a, (f a).QueryCostAtMost permutationCallCost n₂) →
    (x >>= f).QueryCostAtMost permutationCallCost (n₁ + n₂) := by
  show ∀ {n₁ n₂ : ℕ}, _ → _ → (Free.bind x f).QueryCostAtMost permutationCallCost (n₁ + n₂)
  induction x with
  | pure a =>
    intro n₁ n₂ _ h
    exact qc_mono (by omega) (h a)
  | query q k ih =>
    intro n₁ n₂ h hf
    have h1 := h.1
    exact ⟨by omega, fun r => qc_mono (by omega) (ih r (h.2 r) hf)⟩

theorem qc_oracle (l : List F) :
    (oraclePermutation l).QueryCostAtMost permutationCallCost 1 :=
  ⟨Nat.le_refl 1, fun _ => trivial⟩

/-- **A computation of the verifier makes at most `n` calls**, from any state, whatever the
answers. -/
def CostV (x : VerifierM Comp α) (n : ℕ) : Prop :=
  ∀ σ, ((x.run σ).run).QueryCostAtMost permutationCallCost n

theorem costV_mono {x : VerifierM Comp α} {n n' : ℕ} (hn : n ≤ n') (h : CostV x n) :
    CostV x n' := fun σ => qc_mono hn (h σ)

theorem costV_pure (a : α) (n : ℕ) : CostV (pure a : VerifierM Comp α) n := fun _ => trivial

theorem costV_failure (n : ℕ) : CostV (failure : VerifierM Comp α) n := by
  intro σ
  simp only [StateT.run_failure, OptionT.run_failure]
  exact trivial

theorem costV_bind {x : VerifierM Comp α} {f : α → VerifierM Comp β} {n₁ n₂ : ℕ}
    (hx : CostV x n₁) (hf : ∀ a, CostV (f a) n₂) : CostV (x >>= f) (n₁ + n₂) := by
  intro σ
  simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
  refine qc_bind _ _ (hx σ) fun o => ?_
  cases o with
  | none => exact trivial
  | some p => exact hf p.1 p.2

theorem costV_require (c : Bool) (n : ℕ) : CostV (require c : VerifierM Comp Unit) n := by
  unfold require
  split
  · exact costV_pure _ _
  · exact costV_failure _

theorem costV_get (n : ℕ) : CostV (get : VerifierM Comp State) n := fun _ => trivial

theorem costV_set (t : State) (n : ℕ) : CostV (set t : VerifierM Comp PUnit) n := fun _ => trivial

theorem costV_liftM {x : Comp α} {n : ℕ} (hx : x.QueryCostAtMost permutationCallCost n) :
    CostV (liftM x : VerifierM Comp α) n := by
  intro σ
  show Free.QueryCostAtMost permutationCallCost
    (OptionT.run (OptionT.lift x >>= fun a => pure (a, σ))) n
  simp only [OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM]
  have h1 : Free.QueryCostAtMost permutationCallCost
      (x >>= fun a => (pure (some a) : Comp (Option α))) (n + 0) :=
    qc_bind x _ hx fun _ => trivial
  exact qc_bind _ (fun o : Option α => o.elim (pure none : Comp (Option (α × State)))
    fun x => pure (some (x, σ))) h1 (n₂ := 0) fun o => by cases o <;> exact trivial

theorem costV_observe (chunk : List F) : CostV (observe oraclePermutation chunk) 1 := by
  unfold observe
  exact costV_bind (n₁ := 0) (costV_get 0) fun s =>
    costV_bind (n₂ := 0) (costV_liftM (qc_oracle _)) fun _ => costV_set _ 0

theorem costV_observeMany : ∀ (n : ℕ) (l : List F), l.length ≤ n →
    CostV (observeMany oraclePermutation l) ((l.length + 7) / 8) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn
    rw [observeMany]
    split
    · split
      · exact costV_pure _ _
      · next hne =>
        refine costV_mono ?_ (costV_observe _)
        have : 0 < l.length := List.length_pos_iff.mpr (by simpa using hne)
        omega
    · next hlong =>
      simp only [rate, not_le] at hlong
      refine costV_mono ?_ (costV_bind (costV_observe _) fun _ =>
        ih (l.drop rate).length (by simp only [rate, List.length_drop]; omega) _ le_rfl)
      simp only [rate, List.length_drop]
      omega

theorem costV_readPadded (n : ℕ) : CostV (readPadded oraclePermutation n) ((n + 7) / 8) := by
  unfold readPadded
  refine costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_get 0) fun s => ?_)
  refine costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_require _ 0) fun _ => ?_)
  refine costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_require _ 0) fun _ => ?_)
  refine costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_set _ 0) fun _ => ?_)
  refine costV_mono ?_ (costV_bind (n₂ := 0) (costV_observeMany _ _ le_rfl) fun _ =>
    costV_pure _ 0)
  simp only [rate, Array.length_toList, Array.size_extract]
  omega

theorem costV_sampleRate (n : ℕ) : CostV (sampleRate : VerifierM Comp (List F)) n := by
  unfold sampleRate
  refine costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_get 0) fun s => ?_)
  refine costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_require _ 0) fun _ => ?_)
  exact costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_set _ 0) fun _ =>
    costV_pure _ n)

theorem costV_nextMerkleOpening (n : ℕ) :
    CostV (nextMerkleOpening : VerifierM Comp MerkleOpening) n := by
  unfold nextMerkleOpening
  refine costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_get 0) fun s => ?_)
  split
  · exact costV_failure _
  · exact costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_set _ 0) fun _ =>
      costV_pure _ n)

theorem costV_fullyConsumed (n : ℕ) : CostV (fullyConsumed : VerifierM Comp Unit) n := by
  unfold fullyConsumed
  exact costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_get 0) fun s =>
    costV_require _ n)

theorem costV_foldlM {γ : Type} (f : β → γ → VerifierM Comp β) (n : ℕ)
    (hf : ∀ b c, CostV (f b c) n) : ∀ (l : List γ) (b : β), CostV (l.foldlM f b) (l.length * n)
  | [], b => by
    rw [List.foldlM_nil]
    exact costV_pure _ _
  | c :: l, b => by
    rw [List.foldlM_cons]
    refine costV_mono ?_ (costV_bind (hf b c) fun b' => costV_foldlM f n hf l b')
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem costV_spongeHash (chunks : List (List F)) :
    CostV (spongeHash oraclePermutation chunks) chunks.length := by
  unfold spongeHash
  refine costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_require _ 0) fun _ => ?_)
  refine costV_mono ?_ (costV_bind (n₂ := 0) (costV_foldlM _ 1 (fun _ _ =>
    costV_liftM (qc_oracle _)) _ _) fun _ => costV_pure _ 0)
  omega

theorem costV_compress (l r : List F) : CostV (compress oraclePermutation l r) 1 := by
  unfold compress
  exact costV_bind (n₂ := 0) (costV_liftM (qc_oracle _)) fun _ => costV_pure _ 0

theorem costV_merkleVerifyPath (root : List F) (h i : ℕ) (o : MerkleOpening) :
    CostV (merkleVerifyPath oraclePermutation root h i o)
      ((chunks8 o.leafData).length + o.path.length) := by
  unfold merkleVerifyPath
  refine costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_require _ 0) fun _ => ?_)
  refine costV_mono (Nat.le_of_eq (Nat.zero_add _)) (costV_bind (costV_require _ 0) fun _ => ?_)
  refine costV_mono (by rw [List.length_reverse]) (costV_bind (costV_spongeHash _) fun leaf => ?_)
  refine costV_mono (by omega) (costV_bind (n₂ := 0) (costV_foldlM _ 1 (fun acc sibling => ?_)
    _ _) fun _ => costV_require _ 0)
  obtain ⟨current, index⟩ := acc
  dsimp only
  split <;> exact costV_bind (n₂ := 0) (costV_compress _ _) fun _ => costV_pure _ 0
/-! ## Where the operations leave the proof -/

section Src

variable {m : Type → Type} [Monad m] [MonadSupport m] {π : List F → m (List F)}

theorem ret_sampleRate_src {σ σ₁ : State} {l : List F}
    (h : Ret (sampleRate : VerifierM m (List F)) σ l σ₁) :
    σ₁.transcript = σ.transcript ∧ σ₁.offset = σ.offset := by
  unfold sampleRate at h
  simp only [ret_bind, ret_get, ret_require, ret_set, ret_pure] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨-, rfl⟩, _, _, rfl, -, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem ret_nextMerkleOpening_src {σ σ₁ : State} {o : MerkleOpening}
    (h : Ret (nextMerkleOpening : VerifierM m MerkleOpening) σ o σ₁) :
    σ₁.transcript = σ.transcript ∧ σ₁.offset = σ.offset := by
  unfold nextMerkleOpening at h
  simp only [ret_bind, ret_get] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · exact absurd h (not_ret_failure _ _ _)
  · simp only [ret_bind, ret_set, ret_pure] at h
    obtain ⟨_, _, rfl, -, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem ret_fullyConsumed_size {σ σ₁ : State} {u : Unit}
    (h : Ret (fullyConsumed : VerifierM m Unit) σ u σ₁) : σ.offset = σ.transcript.size := by
  unfold fullyConsumed at h
  simp only [ret_bind, ret_get, ret_require] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, hc, -⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1

theorem ret_merkle_src {root : List F} {lh idx : ℕ} {o : MerkleOpening} {σ σ' : State} {u : Unit}
    (h : Ret (merkleVerifyPath π root lh idx o) σ u σ') : o.path.length = lh := by
  unfold merkleVerifyPath at h
  rw [ret_bind] at h
  obtain ⟨_, _, h1, -⟩ := h
  rw [ret_require] at h1
  simpa using h1.1

end Src

theorem chunks8_length_le : ∀ (n : ℕ) (xs : List F), xs.length ≤ n →
    (chunks8 xs).length ≤ xs.length / 8 + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs hn
    rw [chunks8]
    split
    · split <;> simp
    · next hlong =>
      simp only [rate, not_le] at hlong
      have := ih (xs.drop rate).length (by simp only [rate, List.length_drop]; omega) _ le_rfl
      simp only [rate, List.length_drop, List.length_cons] at this ⊢
      omega

/-! ## Counting a verifier path -/

/-- The permutation table remembers distinct edges. For work bounds we
also allow a log which records every repeated call. Either accounting
preserves earlier answers and appends at most one edge per paid query. -/
def CallPath : Comp α → Edges → α → Edges → Prop
  | .pure a, E, b, H => b = a ∧ H = E
  | .query q k, E, b, H =>
    ∃ r G, (AnsIn G q r ∧ (∀ e ∈ E, e ∈ G) ∧ G.length ≤ E.length + permutationCallCost q) ∧
      CallPath (k r) G b H

namespace CallPath

variable {E H : Edges} {a : α} {b : β}

theorem of_runs {x : Comp α} (run : Runs x E a H) : CallPath x E a H := by
  induction x generalizing E with
  | pure => exact (runs_pure _ _ _ _).mp run
  | query q k ih =>
    obtain ⟨r, G, step, rest⟩ := (runs_query _ _ _ _ _).mp run
    exact ⟨r, G, stepTo_facts step, ih r rest⟩

theorem bind {x : Comp α} {f : α → Comp β} (h : CallPath (x >>= f) E b H) :
    ∃ a G, CallPath x E a G ∧ CallPath (f a) G b H := by
  induction x generalizing E with
  | pure a => exact ⟨a, E, ⟨rfl, rfl⟩, h⟩
  | query q k ih =>
    obtain ⟨r, G, step, rest⟩ := h
    obtain ⟨a, M, first, last⟩ := ih r rest
    exact ⟨a, M, ⟨r, G, step, first⟩, last⟩

theorem support {x : Comp α} (h : CallPath x E a H) : (∀ e ∈ E, e ∈ H) ∧ MayIn H x a := by
  induction x generalizing E with
  | pure =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ he => he, rfl⟩
  | query q k ih =>
    obtain ⟨r, G, ⟨ans, sub, _⟩, rest⟩ := h
    obtain ⟨grow, ret⟩ := ih r rest
    refine ⟨fun e he => grow e (sub e he), r, ?_, ret⟩
    cases q with
    | coin => trivial
    | permutation p => cases p <;> exact grow _ ans

theorem length {x : Comp α} {n : ℕ} (h : CallPath x E a H)
    (cost : x.QueryCostAtMost permutationCallCost n) : H.length ≤ E.length + n := by
  induction x generalizing E n with
  | pure =>
    obtain ⟨_, rfl⟩ := h
    exact Nat.le_add_right _ _
  | query q k ih =>
    obtain ⟨r, G, ⟨_, _, step⟩, rest⟩ := h
    have bound := ih r rest (cost.2 r)
    have := cost.1
    omega

end CallPath

/-- The verifier returns successfully on this path, with the indicated final state. -/
def RunsV (x : VerifierM Comp α) (σ : State) (E₀ : Edges) (a : α) (σ' : State) (E₁ : Edges) :
    Prop :=
  CallPath (x.run σ).run E₀ (some (a, σ')) E₁

theorem runsV_bind {x : VerifierM Comp α} {f : α → VerifierM Comp β} {σ σ' : State}
    {E₀ E₂ : Edges} {b : β} (h : RunsV (x >>= f) σ E₀ b σ' E₂) :
    ∃ a σ₁ E₁, RunsV x σ E₀ a σ₁ E₁ ∧ RunsV (f a) σ₁ E₁ b σ' E₂ := by
  unfold RunsV at h
  simp only [StateT.run_bind, OptionT.run_bind, Option.elimM] at h
  obtain ⟨o, E₁, h1, h2⟩ := CallPath.bind h
  cases o with
  | none => exact (Option.some_ne_none _ h2.1).elim
  | some p => exact ⟨p.1, p.2, E₁, h1, h2⟩

/-- Every query along the path can be answered from its final log. -/
theorem runsV_ret {x : VerifierM Comp α} {σ σ' : State} {E₀ E₁ : Edges} {a : α}
    (h : RunsV x σ E₀ a σ' E₁) :
    let _ := supportIn E₁
    Ret x σ a σ' :=
  CallPath.support h |>.2

theorem runsV_len {x : VerifierM Comp α} {n : ℕ} (hc : CostV x n) {σ σ' : State}
    {E₀ E₁ : Edges} {a : α} (h : RunsV x σ E₀ a σ' E₁) : E₁.length ≤ E₀.length + n :=
  CallPath.length h (hc σ)

/-! ## The cost of a program -/

namespace VP

/-- **A program's cost**: from `c` calls made, `Q` holds of what it returns and the calls made
then. An absorption is a call, a read a call by chunk of 8, an opening a call by chunk of the leaf
and one by level. Where the program checks that the proof is read, `z` is at most the calls made:
`z` stands for the eighth of the proof's length. -/
def costs (z : ℕ) : VP α → (α → ℕ → Prop) → ℕ → Prop
  | ret a, Q, c => Q a c
  | fail, _, _ => True
  | absorb _ k, Q, c => k.costs z Q (c + 1)
  | sample k, Q, c => ∀ r, (k r).costs z Q c
  | peek k, Q, c => ∀ r, (k r).costs z Q c
  | read n k, Q, c => ∀ v : List F, v.length = n → (k v).costs z Q (c + (n + 7) / 8)
  | commit k, Q, c => ∀ v : List F, (k v).costs z Q (c + 1)
  | opening _ h _ pre k, Q, c => ∀ v : List F, pre v = true →
      (k v).costs z Q (c + (v.length / 8 + 1 + h))
  | consumed k, Q, c => z ≤ c → k.costs z Q c

theorem costs_bind (z : ℕ) (p : VP α) (f : α → VP β) (Q : β → ℕ → Prop) :
    ∀ c : ℕ, (p.bind f).costs z Q c ↔ p.costs z (fun a c' => (f a).costs z Q c') c := by
  induction p with
  | ret a => exact fun c => Iff.rfl
  | fail => exact fun c => Iff.rfl
  | absorb ch k ih => exact fun c => ih _
  | sample k ih => exact fun c => forall_congr' fun v => ih v c
  | peek k ih => exact fun c => forall_congr' fun a => ih a c
  | read n k ih => exact fun c => forall_congr' fun v => imp_congr Iff.rfl (ih v _)
  | commit k ih => exact fun c => forall_congr' fun v => ih v _
  | opening root lh i pre k ih =>
    exact fun c => forall_congr' fun v => imp_congr Iff.rfl (ih v _)
  | consumed k ih => exact fun c => imp_congr Iff.rfl (ih c)

end VP

/-- **A run of a program on the model costs what the program costs**: it adds at most as many
edges as the calls counted, and reads at most eight elements by call. If `8 z` is at most what is
left of the proof, eight elements by call made, it is so after the run. -/
theorem run_costs (z : ℕ) (p : VP α) : ∀ {Q : α → ℕ → Prop} {c : ℕ} {σ : State} {E₀ : Edges}
    {a : α} {σ' : State} {E₁ : Edges}, p.costs z Q c →
    8 * z + σ.offset ≤ σ.transcript.size + 8 * c →
    RunsV (p.run oraclePermutation) σ E₀ a σ' E₁ →
    ∃ c', Q a c' ∧ E₁.length + c ≤ E₀.length + c' ∧
      8 * z + σ'.offset ≤ σ'.transcript.size + 8 * c' := by
  induction p with
  | ret a₀ =>
    intro Q c σ E₀ a σ' E₁ hp hz h
    obtain ⟨hr, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    exact ⟨c, hp, le_rfl, hz⟩
  | fail =>
    intro Q c σ E₀ a σ' E₁ hp hz h
    unfold RunsV VP.run at h
    simp only [StateT.run_failure, OptionT.run_failure] at h
    exact (Option.some_ne_none _ h.1).elim
  | absorb ch k ih =>
    intro Q c σ E₀ a σ' E₁ hp hz h
    obtain ⟨u, σ₁, E', h1, h2⟩ := runsV_bind h
    have hl := runsV_len (costV_observe _) h1
    let _ := supportIn E'
    have hs := ret_observe_src (runsV_ret h1)
    obtain ⟨c', hQ, hE, hz'⟩ := ih hp (by rw [hs.1, hs.2]; omega) h2
    exact ⟨c', hQ, by omega, hz'⟩
  | sample k ih =>
    intro Q c σ E₀ a σ' E₁ hp hz h
    obtain ⟨r, σ₁, E', h1, h2⟩ := runsV_bind h
    have hl := runsV_len (costV_sampleRate 0) h1
    let _ := supportIn E'
    have hs := ret_sampleRate_src (runsV_ret h1)
    obtain ⟨c', hQ, hE, hz'⟩ := ih r (hp r) (by rw [hs.1, hs.2]; omega) h2
    exact ⟨c', hQ, by omega, hz'⟩
  | peek k ih =>
    intro Q c σ E₀ a σ' E₁ hp hz h
    obtain ⟨s, σ₁, E', h1, h2⟩ := runsV_bind h
    have hl := runsV_len (costV_get 0) h1
    let _ := supportIn E'
    obtain ⟨rfl, rfl⟩ := (ret_get _ _ _).mp (runsV_ret h1)
    obtain ⟨c', hQ, hE, hz'⟩ := ih _ (hp _) hz h2
    exact ⟨c', hQ, by omega, hz'⟩
  | read n k ih =>
    intro Q c σ E₀ a σ' E₁ hp hz h
    obtain ⟨v, σ₁, E', h1, h2⟩ := runsV_bind h
    have hl := runsV_len (costV_readPadded n) h1
    let _ := supportIn E'
    obtain ⟨ht, ho, hsz, hv⟩ := ret_readPadded_src (runsV_ret h1)
    have hpad : padded n = (n + 7) / 8 * 8 := by unfold padded rate; rfl
    have hvl : v.length = n := by
      rw [hv, List.length_take, Array.length_toList, Array.size_extract]
      have := le_padded n
      omega
    obtain ⟨c', hQ, hE, hz'⟩ := ih v (hp v hvl) (by rw [ht, ho]; omega) h2
    exact ⟨c', hQ, by omega, hz'⟩
  | commit k ih =>
    intro Q c σ E₀ a σ' E₁ hp hz h
    obtain ⟨v, σ₁, E', h1, h2⟩ := runsV_bind h
    have hl := runsV_len (costV_readPadded 8) h1
    let _ := supportIn E'
    obtain ⟨ht, ho, hsz, hv⟩ := ret_readPadded_src (runsV_ret h1)
    have hpad : padded 8 = 8 := by decide
    obtain ⟨c', hQ, hE, hz'⟩ := ih v (hp v) (by rw [ht, ho]; omega) h2
    exact ⟨c', hQ, by omega, hz'⟩
  | opening root lh i pre k ih =>
    intro Q c σ E₀ a σ' E₁ hp hz h
    obtain ⟨o, σ₁, E', h1, h⟩ := runsV_bind h
    obtain ⟨_, σ₂, E'', h2, h⟩ := runsV_bind h
    obtain ⟨_, σ₃, E₃, h3, h4⟩ := runsV_bind h
    have hl1 := runsV_len (costV_nextMerkleOpening 0) h1
    have hl2 := runsV_len (costV_require _ 0) h2
    have hl3 := runsV_len (costV_merkleVerifyPath _ _ _ _) h3
    have hs1 := letI := supportIn E'; ret_nextMerkleOpening_src (runsV_ret h1)
    obtain ⟨hpre, rfl⟩ := letI := supportIn E''; (ret_require _ _ _ _).mp (runsV_ret h2)
    let _ := supportIn E₃
    obtain ⟨rfl, -⟩ := ret_merkleVerifyPath (permIn_oracle E₃) (runsV_ret h3)
    have hlen := ret_merkle_src (runsV_ret h3)
    have hch := chunks8_length_le _ o.leafData le_rfl
    obtain ⟨c', hQ, hE, hz'⟩ := ih _ (hp _ hpre) (by rw [hs1.1, hs1.2]; omega) h4
    exact ⟨c', hQ, by omega, hz'⟩
  | consumed k ih =>
    intro Q c σ E₀ a σ' E₁ hp hz h
    obtain ⟨u, σ₁, E', h1, h2⟩ := runsV_bind h
    have hl := runsV_len (costV_fullyConsumed 0) h1
    let _ := supportIn E'
    have hsize := ret_fullyConsumed_size (runsV_ret h1)
    obtain rfl := ret_fullyConsumed (runsV_ret h1)
    obtain ⟨c', hQ, hE, hz'⟩ := ih (hp (by omega)) hz h2
    exact ⟨c', hQ, by omega, hz'⟩
/-! ## A bound on a computation's cost -/

-- A monad with a failure, as the statement's `logupClaims` takes one.
set_option linter.overlappingInstances false

/-- **A monad whose computations are bounded in cost**: `Spends x B P` says that `x` makes at most
`B` calls and that `P` holds of what it returns. The trees are such (`VP`), and the trees with a
state. -/
class Costed (n : Type → Type) [Monad n] where
  Spends : {α : Type} → n α → ℕ → (α → Prop) → Prop
  spends_le : ∀ {α : Type} {x : n α} {B B' : ℕ} {P : α → Prop},
    Spends x B' P → B' ≤ B → Spends x B P
  spends_post : ∀ {α : Type} {x : n α} {B : ℕ} {P P' : α → Prop},
    Spends x B P → (∀ a, P a → P' a) → Spends x B P'
  spends_pure : ∀ {α : Type} (a : α) {P : α → Prop}, P a → Spends (pure a) 0 P
  spends_bind : ∀ {α β : Type} {x : n α} {f : α → n β} {B₁ B₂ : ℕ} {P₁ : α → Prop}
    {P₂ : β → Prop}, Spends x B₁ P₁ → (∀ a, P₁ a → Spends (f a) B₂ P₂) →
    Spends (x >>= f) (B₁ + B₂) P₂

export Costed (Spends)

/-- A failure costs nothing, and the two ways to return a value are one. -/
class CostedFail (n : Type → Type) [Monad n] [Alternative n] [Costed n] : Prop where
  spends_failure : ∀ {α : Type} (B : ℕ) (P : α → Prop), Spends (failure : n α) B P
  pure_eq : ∀ {α : Type} (a : α),
    @pure n (@Applicative.toPure n Alternative.toApplicative) α a
      = @pure n (@Applicative.toPure n Monad.toApplicative) α a

section Generic

variable {n : Type → Type} [Monad n] [Costed n] {γ : Type}

theorem Costed.Spends.le {x : n α} {B B' : ℕ} {P : α → Prop} (h : Spends x B' P) (hB : B' ≤ B) :
    Spends x B P := Costed.spends_le h hB

theorem Costed.Spends.post {x : n α} {B : ℕ} {P P' : α → Prop} (h : Spends x B P)
    (hP : ∀ a, P a → P' a) : Spends x B P' := Costed.spends_post h hP

theorem spends_pure' (a : α) : Spends (pure a : n α) 0 (fun _ => True) :=
  Costed.spends_pure a trivial

theorem spends_pure_post (a : α) {P : α → Prop} (h : P a) : Spends (pure a : n α) 0 P :=
  Costed.spends_pure a h

theorem spends_failure [Alternative n] [CostedFail n] (B : ℕ) (P : α → Prop) :
    Spends (failure : n α) B P :=
  CostedFail.spends_failure B P

/-- A value returned by way of `Alternative` is one returned by way of `Monad`. -/
theorem pure_alt [Alternative n] [CostedFail n] (a : α) :
    @pure n (@Applicative.toPure n Alternative.toApplicative) α a
      = @pure n (@Applicative.toPure n Monad.toApplicative) α a :=
  CostedFail.pure_eq a

theorem spends_bind {x : n α} {f : α → n β} {B₁ B₂ : ℕ} {P₁ : α → Prop} {P₂ : β → Prop}
    (hx : Spends x B₁ P₁) (hf : ∀ a, P₁ a → Spends (f a) B₂ P₂) :
    Spends (x >>= f) (B₁ + B₂) P₂ := Costed.spends_bind hx hf

/-- A computation that returns nothing costs nothing. -/
theorem spends_false {x : n α} {B : ℕ} {P : α → Prop} (h : Spends x 0 fun _ => False) :
    Spends x B P :=
  (h.post fun _ hf => hf.elim).le (Nat.zero_le _)

theorem spends_ite (c : Prop) [Decidable c] {p q : n α} {B₁ B₂ : ℕ} {P : α → Prop}
    (hp : c → Spends p B₁ P) (hq : ¬ c → Spends q B₂ P) :
    Spends (if c then p else q) (max B₁ B₂) P := by
  split
  · next h => exact (hp h).le (le_max_left _ _)
  · next h => exact (hq h).le (le_max_right _ _)

/-- **A loop costs the sum of its turns**, an invariant `I` kept. -/
theorem spends_forIn (f : γ → β → n (ForInStep β)) (w : γ → ℕ) (I : β → Prop) :
    ∀ (l : List γ) (b : β), I b →
      (∀ a ∈ l, ∀ b, I b → Spends (f a b) (w a) fun r => I r.value) →
      Spends (forIn l b f) (l.map w).sum I := by
  intro l
  induction l with
  | nil =>
    intro b hb _
    rw [List.forIn_nil]
    exact (spends_pure_post (n := n) b hb).le (Nat.zero_le _)
  | cons a l ih =>
    intro b hb hf
    rw [List.forIn_cons]
    refine (spends_bind (B₂ := (l.map w).sum) (hf a List.mem_cons_self b hb) fun r hr =>
      ?_).le (by simp)
    cases r with
    | done b' =>
      exact (spends_pure_post (n := n) b' hr).le (Nat.zero_le _)
    | yield b' =>
      exact ih b' hr fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')

/-- A loop whose invariant counts the turns. -/
theorem spends_forIn_idx (f : γ → β → n (ForInStep β)) (w : γ → ℕ) (I : ℕ → β → Prop) :
    ∀ (l : List γ) (k : ℕ) (b : β), I k b →
      (∀ a ∈ l, ∀ j b, I j b → Spends (f a b) (w a) fun r => I (j + 1) r.value) →
      Spends (forIn l b f) (l.map w).sum fun b' => ∃ j, j ≤ k + l.length ∧ I j b' := by
  intro l
  induction l with
  | nil =>
    intro k b hb _
    rw [List.forIn_nil]
    exact (spends_pure_post (n := n) b ⟨k, Nat.le_refl _, hb⟩).le (Nat.zero_le _)
  | cons a l ih =>
    intro k b hb hf
    rw [List.forIn_cons]
    refine (spends_bind (B₂ := (l.map w).sum) (hf a List.mem_cons_self k b hb) fun r hr =>
      ?_).le (by simp)
    cases r with
    | done b' =>
      exact (spends_pure_post (n := n) b' ⟨k + 1, by simp, hr⟩).le (Nat.zero_le _)
    | yield b' =>
      exact (ih (k + 1) b' hr fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')).post
        fun b'' ⟨j, hj, hI⟩ => ⟨j, by rw [List.length_cons]; omega, hI⟩

/-- A loop of turns that cost at most `B` each. -/
theorem spends_forIn_le (f : γ → β → n (ForInStep β)) (B : ℕ) (I : β → Prop) (l : List γ)
    (b : β) (hb : I b) (hf : ∀ a ∈ l, ∀ b, I b → Spends (f a b) B fun r => I r.value) :
    Spends (forIn l b f) (l.length * B) I :=
  (spends_forIn f (fun _ => B) I l b hb hf).le (by simp)

/-- A loop of turns that cost nothing and keep an invariant. -/
theorem spends_forIn_pure (f : γ → β → n (ForInStep β)) (I : β → Prop) (l : List γ) (b : β)
    (hb : I b) (hf : ∀ a ∈ l, ∀ b, I b → Spends (f a b) 0 fun r => I r.value) :
    Spends (forIn l b f) 0 I :=
  (spends_forIn_le f 0 I l b hb hf).le (by simp)

/-- A loop of turns that cost nothing. -/
theorem spends_forIn_free (f : γ → β → n (ForInStep β)) (l : List γ) (b : β)
    (hf : ∀ a b, Spends (f a b) 0 fun _ => True) : Spends (forIn l b f) 0 fun _ => True :=
  (spends_forIn_le f 0 (fun _ => True) l b trivial fun a _ b _ => (hf a b).post
    fun _ _ => trivial).le (by simp)

/-- A loop over a range. -/
theorem spends_forInRange (f : ℕ → β → n (ForInStep β)) (B : ℕ) (I : β → Prop)
    (r : Std.Legacy.Range) (b : β) (hb : I b)
    (hf : ∀ a ∈ List.range' r.start r.size r.step, ∀ b, I b →
      Spends (f a b) B fun r => I r.value) :
    Spends (forIn r b f) (r.size * B) I := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (spends_forIn_le f B I _ b hb hf).le (by simp)

/-- A loop over a range, its invariant counting the turns. -/
theorem spends_forInRange_idx (f : ℕ → β → n (ForInStep β)) (B : ℕ) (I : ℕ → β → Prop)
    (r : Std.Legacy.Range) (b : β) (hb : I 0 b)
    (hf : ∀ a ∈ List.range' r.start r.size r.step, ∀ j b, I j b →
      Spends (f a b) B fun r => I (j + 1) r.value) :
    Spends (forIn r b f) (r.size * B) fun b' => ∃ j, j ≤ r.size ∧ I j b' := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ((spends_forIn_idx f (fun _ => B) I _ 0 b hb hf).le (by simp)).post
    fun b' ⟨j, hj, hI⟩ => ⟨j, by simpa using hj, hI⟩

theorem range_size (a b : ℕ) : ([a:b] : Std.Legacy.Range).size = b - a := by
  simp [Std.Legacy.Range.size]

/-- **A loop that never stops early**, its invariant counting the turns. -/
theorem spends_forIn_turns (f : γ → β → n (ForInStep β)) (w : γ → ℕ) (I : ℕ → β → Prop) :
    ∀ (l : List γ) (k : ℕ) (b : β), I k b →
      (∀ (j : ℕ) (hj : j < l.length) (b : β), I (k + j) b →
        Spends (f l[j] b) (w l[j]) fun r => ∃ b', r = .yield b' ∧ I (k + j + 1) b') →
      Spends (forIn l b f) (l.map w).sum fun b' => I (k + l.length) b' := by
  intro l
  induction l with
  | nil =>
    intro k b hb _
    rw [List.forIn_nil]
    exact (spends_pure_post (n := n) b hb).le (Nat.zero_le _)
  | cons a l ih =>
    intro k b hb hf
    rw [List.forIn_cons]
    refine (spends_bind (B₂ := (l.map w).sum) (hf 0 (by simp) b hb) fun r hr => ?_).le (by simp)
    obtain ⟨b', rfl, hI⟩ := hr
    have e : ∀ j, k + (j + 1) = k + 1 + j := fun j => by omega
    refine (ih (k + 1) b' hI fun j hj b hb' => ?_).post fun b'' hb'' => ?_
    · have := hf (j + 1) (by simp only [List.length_cons]; omega) b (by rw [e]; exact hb')
      rw [e] at this
      exact this
    · rw [List.length_cons, e]
      exact hb''

/-- A loop over a range that never stops early. -/
theorem spends_forInRange_turns (f : ℕ → β → n (ForInStep β)) (B : ℕ) (I : ℕ → β → Prop)
    (s e : ℕ) (b : β) (hb : I 0 b)
    (hf : ∀ j, j < e - s → ∀ b, I j b →
      Spends (f (s + j) b) B fun r => ∃ b', r = .yield b' ∧ I (j + 1) b') :
    Spends (forIn [s:e] b f) ((e - s) * B) fun b' => I (e - s) b' := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size]
  refine ((spends_forIn_turns f (fun _ => B) I _ 0 b hb fun j hj b hb' => ?_).le
    (by simp)).post fun b' hb' => by simpa using hb'
  rw [List.length_range'] at hj
  rw [List.getElem_range', Nat.zero_add, Nat.one_mul]
  exact hf j hj b (by rwa [Nat.zero_add] at hb')

/-- A loop is left to be bounded by hand. -/
theorem spends_forIn_stop {f : γ → β → n (ForInStep β)} {l : List γ} {b : β} {B : ℕ}
    {P : β → Prop} (h : Spends (forIn l b f) B P) : Spends (forIn l b f) B P := h

theorem spends_forInRange_stop {f : ℕ → β → n (ForInStep β)} {r : Std.Legacy.Range} {b : β}
    {B : ℕ} {P : β → Prop} (h : Spends (forIn r b f) B P) : Spends (forIn r b f) B P := h

theorem spends_mapM_stop {f : γ → n β} {l : List γ} {B : ℕ} {P : List β → Prop}
    (h : Spends (l.mapM f) B P) : Spends (l.mapM f) B P := h

theorem le_foldl_max : ∀ (l : List ℕ) (m x : ℕ), x ≤ m ∨ x ∈ l → x ≤ l.foldl max m
  | [], m, x, h => by simpa using h
  | a :: l, m, x, h => by
    rw [List.foldl_cons]
    apply le_foldl_max
    rcases h with h | h
    · exact Or.inl (le_trans h (le_max_left _ _))
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr h

/-- Each element of a list read in turn. -/
theorem spends_mapM [LawfulMonad n] (f : γ → n β) (B : ℕ) (P : β → Prop) :
    ∀ l : List γ, (∀ a ∈ l, Spends (f a) B P) →
      Spends (l.mapM f) (l.length * B) fun r => r.length = l.length ∧ ∀ x ∈ r, P x := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [List.mapM_nil]
    exact (spends_pure_post (n := n) (P := fun r : List β => r.length = ([] : List γ).length ∧
      ∀ x ∈ r, P x) _ ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩).le (Nat.zero_le _)
  | cons a l ih =>
    intro hf
    rw [List.mapM_cons]
    refine Costed.Spends.le (B' := B + (l.length * B + 0)) (spends_bind
      (hf a List.mem_cons_self) fun b hb =>
      spends_bind (ih fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) fun bs hbs =>
        spends_pure_post (n := n) (P := fun r : List β => r.length = (a :: l).length ∧
          ∀ x ∈ r, P x) _ ?_) (by rw [List.length_cons, Nat.succ_mul]; omega)
    exact ⟨by rw [List.length_cons, List.length_cons, hbs.1], fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hbs.2 x hx⟩

end Generic

/-- **A tree makes at most `B` calls**: from any count, `Q` holds of what it returns and of a
count at most `B` more. -/
instance : Costed VP where
  Spends x B P := ∀ (z : ℕ) (Q : _ → ℕ → Prop) (c : ℕ),
    (∀ a c', P a → c' ≤ c + B → Q a c') → x.costs z Q c
  spends_le h hB := fun z Q c hQ => h z Q c fun a c' ha hc => hQ a c' ha (by omega)
  spends_post h hP := fun z Q c hQ => h z Q c fun a c' ha hc => hQ a c' (hP a ha) hc
  spends_pure a _ h := fun _ _ c hQ => hQ a c h (Nat.le_refl _)
  spends_bind {_ _ x f _ _ _ _} hx hf := by
    intro z Q c hQ
    rw [VP.bind_eq, VP.costs_bind]
    exact hx z _ c fun a c' ha hc => hf a ha z Q c' fun b c'' hb hc' => hQ b c'' hb (by omega)

instance : CostedFail VP where
  spends_failure _ _ := fun _ _ _ _ => trivial
  pure_eq _ := rfl

/-- A tree with a state makes at most `B` calls if it does from every state. -/
instance {σ : Type} {n : Type → Type} [Monad n] [LawfulMonad n] [Costed n] :
    Costed (StateT σ n) where
  Spends x B P := ∀ s, Costed.Spends (n := n) (x.run s) B fun r => P r.1
  spends_le h hB := fun s => (h s).le hB
  spends_post h hP := fun s => (h s).post fun r hr => hP r.1 hr
  spends_pure a _ h := fun s => by
    rw [StateT.run_pure]
    exact spends_pure_post (n := n) _ h
  spends_bind hx hf := fun s => by
    rw [StateT.run_bind]
    exact spends_bind (hx s) fun p hp => hf p.1 hp p.2

instance {σ : Type} {n : Type → Type} [Monad n] [Alternative n] [LawfulMonad n] [Costed n]
    [CostedFail n] : CostedFail (StateT σ n) where
  spends_failure _ _ := fun s => by
    rw [StateT.run_failure]
    exact spends_failure _ _
  pure_eq _ := rfl

theorem spends_requireP (c : Bool) : Spends (requireP c) 0 (fun _ => c = true) := by
  unfold requireP
  split
  · next h => exact spends_pure_post _ h
  · exact spends_failure _ _

theorem spends_readPaddedP (n : ℕ) : Spends (readPaddedP n) ((n + 7) / 8) (fun v => v.length = n) :=
  fun _ _ _ hQ v hv => hQ v _ hv (Nat.le_refl _)

theorem spends_rootP : Spends rootP 1 (fun _ => True) :=
  fun _ _ _ hQ v => hQ v _ trivial (Nat.le_refl _)

theorem spends_duplexP : Spends duplexP 1 (fun _ => True) :=
  fun _ _ _ hQ => hQ () _ trivial (Nat.le_refl _)

theorem spends_sampleRateP : Spends sampleRateP 0 (fun _ => True) :=
  fun _ _ _ hQ v => hQ v _ trivial (Nat.le_refl _)

theorem spends_peekP : Spends peekP 0 (fun _ => True) :=
  fun _ _ _ hQ v => hQ v _ trivial (Nat.le_refl _)

/-- **An opening, then what reads its leaf**: a leaf longer than `L` is rejected. -/
theorem spends_openingP {root : List F} {lh i : ℕ} {pre : List F → Bool} {f : List F → VP β}
    {L B : ℕ} {P : β → Prop}
    (hf : ∀ v, pre v = true → v.length ≤ L → Spends (f v) B P)
    (hlong : ∀ v, pre v = true → ¬ v.length ≤ L → Spends (f v) 0 fun _ => False) :
    Spends (openingP root lh i pre >>= f) (L / 8 + 1 + lh + B) P := by
  intro z Q c hQ
  rw [VP.bind_eq, VP.costs_bind]
  intro v hv
  by_cases hl : v.length ≤ L
  · refine hf v hv hl z Q _ fun b c' hb hc => hQ b c' hb ?_
    have : v.length / 8 ≤ L / 8 := Nat.div_le_div_right hl
    omega
  · exact hlong v hv hl z Q _ fun _ _ hf _ => hf.elim

/-- A computation in a state costs what it does from each state. -/
theorem spends_run {σ : Type} {x : StateT σ VP α} {B : ℕ} {P : α → Prop} (h : Spends x B P)
    (s : σ) : Spends (x.run s) B fun r => P r.1 := h s

/-- A tree, in a state. -/
theorem spends_lift {σ : Type} {x : VP α} {B : ℕ} {P : α → Prop} (h : Spends x B P) :
    Spends (monadLift x : StateT σ VP α) B P := fun s => by
  rw [StateT.run_monadLift]
  exact (spends_bind h fun a ha => spends_pure_post (P := fun r : α × σ => P r.1) (a, s) ha).le
    (Nat.le_refl _)

theorem spends_modifyGet {σ : Type} (f : σ → α × σ) :
    Spends (modifyGet f : StateT σ VP α) 0 (fun _ => True) := fun s => by
  rw [StateT.run_modifyGet]
  exact spends_pure' _

theorem spends_get {σ : Type} : Spends (get : StateT σ VP σ) 0 (fun _ => True) := fun s => by
  rw [StateT.run_get]
  exact spends_pure' _

/-! ### A program that ends by checking that the proof is read -/

/-- **A program makes at most `B` calls and checks that the proof is read**: `z` is at most the
calls made when it returns. -/
def Closes (x : VP α) (B : ℕ) : Prop :=
  ∀ (z : ℕ) (Q : α → ℕ → Prop) (c : ℕ), (∀ a c', c' ≤ c + B → z ≤ c' → Q a c') → x.costs z Q c

theorem Closes.le {x : VP α} {B B' : ℕ} (h : Closes x B') (hB : B' ≤ B) : Closes x B :=
  fun z Q c hQ => h z Q c fun a c' hc hz => hQ a c' (by omega) hz

theorem closes_failure (B : ℕ) : Closes (failure : VP α) B := fun _ _ _ _ => trivial

theorem closes_fullyConsumedP : Closes fullyConsumedP 0 :=
  fun _ _ c hQ hz => hQ () c (Nat.le_refl _) hz

theorem closes_bind {x : VP α} {f : α → VP β} {B₁ B₂ : ℕ} {P : α → Prop}
    (hx : Spends x B₁ P) (hf : ∀ a, P a → Closes (f a) B₂) : Closes (x >>= f) (B₁ + B₂) := by
  intro z Q c hQ
  rw [VP.bind_eq, VP.costs_bind]
  exact hx z _ c fun a c' ha hc => hf a ha z Q c' fun b c'' hc' hz => hQ b c'' (by omega) hz

/-! ### Following a program's shape -/

/-- A cost lemma for the program at hand: extended as they are proved. -/
syntax "spends_atom" : tactic

macro_rules | `(tactic| spends_atom) => `(tactic| fail "no cost lemma")

/-- Bounds a program's cost following its shape; what it cannot bound is left. -/
syntax "spends" : tactic

macro_rules
  | `(tactic| spends) => `(tactic| ((try dsimp only); first
    | spends_atom
    | with_reducible exact spends_pure' _
    | with_reducible apply (newGoals := .nonDependentOnly) spends_pure_post
    | with_reducible exact spends_failure 0 (fun _ => False)
    | with_reducible exact spends_failure _ (fun _ => False)
    | with_reducible exact spends_failure 0 _
    | with_reducible exact spends_failure _ _
    | with_reducible exact spends_requireP _
    | with_reducible exact Costed.Spends.post (spends_requireP _) fun _ _ => trivial
    | ((with_reducible apply (newGoals := .nonDependentOnly) spends_lift); spends)
    | with_reducible exact spends_modifyGet _
    | with_reducible exact spends_get
    | ((with_reducible apply (newGoals := .nonDependentOnly) spends_bind) <;> [spends; (intro _ _; spends)])
    | ((with_reducible apply (newGoals := .nonDependentOnly) spends_ite) <;> (intro _; spends))
    | with_reducible apply (newGoals := .nonDependentOnly) spends_mapM_stop
    | with_reducible apply (newGoals := .nonDependentOnly) spends_forIn_stop
    | with_reducible apply (newGoals := .nonDependentOnly) spends_forInRange_stop
    | (split <;> spends)
    | skip))

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_readPaddedP _)
macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_rootP)
macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_duplexP)
macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_sampleRateP)
macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_peekP)

/-- Bounds a program's cost following its shape: what it cannot bound is left, then the
comparison of the bounds. -/
macro "costed" : tactic =>
  `(tactic| (apply (newGoals := .nonDependentOnly) Costed.Spends.le <;> [spends; skip]))

/-- A step with its bound given apart. -/
theorem closes_bind_le {x : VP α} {f : α → VP β} {B B₁ B₂ : ℕ} {P : α → Prop}
    (hx : Spends x B₁ P) (hf : ∀ a, P a → Closes (f a) B₂) (hB : B₁ + B₂ ≤ B) :
    Closes (x >>= f) B :=
  (closes_bind hx hf).le hB

/-- Bounds the cost of a program that ends by checking that the proof is read. -/
syntax "closes" : tactic

macro_rules
  | `(tactic| closes) => `(tactic| ((try dsimp only); first
    | with_reducible exact closes_fullyConsumedP
    | with_reducible exact closes_failure _
    | ((with_reducible apply (newGoals := .nonDependentOnly) closes_bind) <;> [spends; (intro _ _; closes)])
    | (split <;> closes)
    | skip))

end LeanVM.Fs
