module

public import ZkLeanVM.Terminal.Experiment
public import ZkLeanVM.Terminal.Prog
public import ZkLeanVM.Fs.Cost

@[expose] public section

/-!
# What a terminal program hashes

As `Fs/Cost.lean` for the sponge: a program of the Keccak transcript's operations (`KP`), run on
the oracle from a log whose digests are of 32 bytes, adds to the log's size at most what its
operations are counted for (`KP.costs`, `krun_costs`), in bytes:

* an absorption, 4 bytes by element;
* a byte drawn, 33: a new digest hashes what was absorbed since the last, which the 32 bytes of
  the digest then replace. What is held to be hashed counts with the log's size;
* elements read, 4 bytes each, padding counted: what is read is absorbed, and 4 bytes by element
  of the proof read are enough for the proof's length (`KCloses`);
* an opening, its leaf and 66 bytes by level.

`Costed` (`Fs/Cost.lean`) gives the bounds along a program's shape.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier ZkLeanVM.Fs

variable {α β : Type}

/-! ## Bytes hashed on every path -/

theorem hqc_mono {x : HComp α} : ∀ {n n' : ℕ}, n ≤ n' →
    x.QueryCostAtMost hashCost n → x.QueryCostAtMost hashCost n' := by
  induction x with
  | pure a => intro _ _ _ _; trivial
  | query q k ih =>
    intro n n' hn h
    exact ⟨le_trans h.1 hn, fun r => ih r (by omega) (h.2 r)⟩

theorem hqc_bind (x : HComp α) (f : α → HComp β) : ∀ {n₁ n₂ : ℕ},
    x.QueryCostAtMost hashCost n₁ → (∀ a, (f a).QueryCostAtMost hashCost n₂) →
    (x >>= f).QueryCostAtMost hashCost (n₁ + n₂) := by
  show ∀ {n₁ n₂ : ℕ}, _ → _ → (Free.bind x f).QueryCostAtMost hashCost (n₁ + n₂)
  induction x with
  | pure a =>
    intro n₁ n₂ _ h
    exact hqc_mono (by omega) (h a)
  | query q k ih =>
    intro n₁ n₂ h hf
    have h1 := h.1
    exact ⟨by omega, fun r => hqc_mono (by omega) (ih r (h.2 r) hf)⟩

theorem hqc_queryHash (x : List UInt8) :
    (queryHash x).QueryCostAtMost hashCost (x.length + 1) :=
  ⟨Nat.le_refl _, fun _ => trivial⟩

/-- **From the state `σ`, a computation of the verifier hashes at most `n` bytes**, whatever the
answers. -/
def CostK (x : KM HComp α) (σ : KState) (n : ℕ) : Prop :=
  ((x.run σ).run).QueryCostAtMost hashCost n

theorem CostK.mono {x : KM HComp α} {σ : KState} {n n' : ℕ} (h : CostK x σ n) (hn : n ≤ n') :
    CostK x σ n' := hqc_mono hn h

theorem costK_pure (a : α) (σ : KState) (n : ℕ) : CostK (pure a : KM HComp α) σ n := trivial

theorem costK_failure (σ : KState) (n : ℕ) : CostK (failure : KM HComp α) σ n := by
  unfold CostK
  simp only [StateT.run_failure, OptionT.run_failure]
  exact trivial

theorem costK_bind {x : KM HComp α} {f : α → KM HComp β} {σ : KState} {n₁ n₂ : ℕ}
    (hx : CostK x σ n₁) (hf : ∀ a σ', CostK (f a) σ' n₂) : CostK (x >>= f) σ (n₁ + n₂) := by
  unfold CostK
  simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
  refine hqc_bind _ _ hx fun o => ?_
  cases o with
  | none => exact trivial
  | some p => exact hf p.1 p.2

theorem costK_bind0 {x : KM HComp α} {f : α → KM HComp β} {σ : KState}
    (hx : CostK x σ 0) (hf : ∀ a σ', CostK (f a) σ' 0) : CostK (x >>= f) σ 0 :=
  costK_bind hx hf

theorem costK_need (c : Bool) (σ : KState) (n : ℕ) : CostK (need c : KM HComp Unit) σ n := by
  unfold need
  split
  · exact costK_pure _ _ _
  · exact costK_failure _ _

theorem costK_get (σ : KState) (n : ℕ) : CostK (get : KM HComp KState) σ n := trivial

theorem costK_set (t σ : KState) (n : ℕ) : CostK (set t : KM HComp PUnit) σ n := trivial

theorem costK_modify (f : KState → KState) (σ : KState) (n : ℕ) :
    CostK (modify f : KM HComp PUnit) σ n := trivial

theorem costK_liftM {x : HComp α} {n : ℕ} (hx : x.QueryCostAtMost hashCost n) (σ : KState) :
    CostK (liftM x : KM HComp α) σ n := by
  show Free.QueryCostAtMost hashCost (OptionT.run (OptionT.lift x >>= fun a => pure (a, σ))) n
  simp only [OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM]
  have h1 : Free.QueryCostAtMost hashCost
      (x >>= fun a => (pure (some a) : HComp (Option α))) (n + 0) :=
    hqc_bind x _ hx fun _ => trivial
  exact hqc_bind _ (fun o : Option α => o.elim (pure none : HComp (Option (α × KState)))
    fun x => pure (some (x, σ))) h1 (n₂ := 0) fun o => by cases o <;> exact trivial

/-- Bounds by nothing a computation that does not hash, following its shape. -/
local syntax "kfree" : tactic

local macro_rules
  | `(tactic| kfree) => `(tactic| first
    | exact costK_pure _ _ 0
    | exact costK_failure _ 0
    | exact costK_need _ _ 0
    | exact costK_get _ 0
    | exact costK_set _ _ 0
    | (refine costK_bind0 ?_ (fun _ _ => ?_) <;> kfree)
    | (split <;> kfree))

theorem costK_absorb (s : List F) (σ : KState) : CostK (absorb s : KM HComp Unit) σ 0 := by
  unfold absorb
  split
  · exact costK_pure _ _ _
  · exact costK_modify _ _ _

/-- A byte drawn hashes what was absorbed, when no byte of the digest is left. -/
theorem costK_drawByte (σ : KState) :
    CostK (drawByte queryHash) σ (if σ.remaining = 0 then σ.input.length + 1 else 0) := by
  unfold CostK drawByte
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hz : σ.remaining = 0
  · rw [ite_eq_left hz, ite_eq_left hz]
    exact costK_bind (n₂ := 0) (costK_liftM (hqc_queryHash _) σ) fun _ _ =>
      costK_bind0 (costK_set _ _ _) fun _ _ => costK_pure _ _ _
  · rw [ite_eq_right hz, ite_eq_right hz]
    exact costK_bind0 (costK_set _ _ _) fun _ _ => costK_pure _ _ _

theorem costK_readRaw (n : ℕ) (σ : KState) : CostK (readRaw n : KM HComp (List F)) σ 0 := by
  unfold readRaw
  kfree

theorem costK_readBase (n : ℕ) (σ : KState) : CostK (readBase n : KM HComp (List F)) σ 0 := by
  unfold readBase
  exact costK_bind0 (costK_readRaw _ _) fun _ _ =>
    costK_bind0 (costK_absorb _ _) fun _ _ => costK_pure _ _ _

theorem costK_readRoot (σ : KState) : CostK (readRoot : KM HComp (List F)) σ 0 := by
  unfold readRoot
  exact costK_bind0 (costK_readBase _ _) fun _ _ =>
    costK_bind0 (costK_need _ _ _) fun _ _ => costK_pure _ _ _

theorem costK_nextOpening (σ : KState) : CostK (nextOpening : KM HComp MerkleOpening) σ 0 := by
  unfold nextOpening
  kfree

theorem costK_consumed (σ : KState) : CostK (consumed : KM HComp Unit) σ 0 := by
  unfold consumed
  kfree

theorem costK_leafDigest (sc : List F) (σ : KState) :
    CostK (leafDigest queryHash sc) σ (4 * sc.length + 2) := by
  unfold leafDigest
  refine (costK_bind (n₂ := 0) (costK_liftM (hqc_queryHash _) σ) fun _ _ =>
    costK_pure _ _ _).mono ?_
  rw [List.length_cons, length_flatMap_beBytes]

theorem costK_nodeDigest (a b : List F) (σ : KState) :
    CostK (nodeDigest queryHash a b) σ 66 := by
  unfold nodeDigest
  split
  · next l r hl hr =>
    refine (costK_bind (n₂ := 0) (costK_liftM (hqc_queryHash _) σ) fun _ _ =>
      costK_pure _ _ _).mono ?_
    have e1 := length_of_decode240 hl
    have e2 := length_of_decode240 hr
    simp only [List.length_cons, List.length_append]
    omega
  · exact costK_failure _ _

theorem costK_foldlM {γ : Type} (f : β → γ → KM HComp β) (n : ℕ)
    (hf : ∀ b c σ, CostK (f b c) σ n) :
    ∀ (l : List γ) (b : β) (σ : KState), CostK (l.foldlM f b) σ (l.length * n)
  | [], b, σ => by
    rw [List.foldlM_nil]
    exact costK_pure _ _ _
  | c :: l, b, σ => by
    rw [List.foldlM_cons]
    refine (costK_bind (hf b c σ) fun b' σ' => costK_foldlM f n hf l b' σ').mono ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- A path checked hashes its leaf, and 66 bytes by digest of the path. -/
theorem costK_verifyPath (root : List F) (lh idx : ℕ) (o : MerkleOpening) (σ : KState) :
    CostK (verifyPath queryHash root lh idx o) σ
      (4 * o.leafData.length + 2 + o.path.length * 66) := by
  unfold verifyPath
  refine (costK_bind (n₁ := 0) (costK_need _ _ _) fun _ σ₁ =>
    (costK_bind (n₁ := 0) (costK_need _ _ _) fun _ σ₂ =>
      costK_bind (costK_leafDigest _ σ₂) fun leaf σ₃ =>
        costK_bind (n₂ := 0) (costK_foldlM _ 66 (fun acc sib σ' => ?_) _ _ σ₃) fun x _ => ?_)).mono
    (by omega)
  · obtain ⟨current, index⟩ := acc
    dsimp only
    split <;> exact costK_bind (n₂ := 0) (costK_nodeDigest _ _ _) fun _ _ => costK_pure _ _ _
  · obtain ⟨current, index⟩ := x
    exact costK_need _ _ _

/-! ## A run on the oracle -/

/-- **A verifier's computation runs on the oracle** from the state `σ` and the log `E₀`: it
returns `a` in the state `σ'`, the log then `E₁`. -/
def KRuns (x : KM HComp α) (σ : KState) (E₀ : HLog) (a : α) (σ' : KState) (E₁ : HLog) : Prop :=
  HRuns (x.run σ).run E₀ (some (a, σ')) E₁

theorem kruns_bind {x : KM HComp α} {f : α → KM HComp β} {σ σ' : KState} {E₀ E₂ : HLog} {b : β}
    (h : KRuns (x >>= f) σ E₀ b σ' E₂) :
    ∃ a σ₁ E₁, KRuns x σ E₀ a σ₁ E₁ ∧ KRuns (f a) σ₁ E₁ b σ' E₂ := by
  unfold KRuns at h
  simp only [StateT.run_bind, OptionT.run_bind, Option.elimM] at h
  obtain ⟨o, E₁, h1, h2⟩ := (hruns_bind _ _ _ _ _).mp h
  cases o with
  | none => exact absurd ((hruns_pure _ _ _ _).mp h2).1 (by simp)
  | some p => exact ⟨p.1, p.2, E₁, h1, h2⟩

/-- A run on the oracle is one answered from the log it ends with. -/
theorem kruns_ret {x : KM HComp α} {σ σ' : KState} {E₀ E₁ : HLog} {a : α}
    (h : KRuns x σ E₀ a σ' E₁) :
    let _ := hsupportIn E₁
    Ret x σ a σ' :=
  hruns_mayIn _ h fun _ he => he

theorem kruns_size {x : KM HComp α} {n : ℕ} {σ σ' : KState} (hc : CostK x σ n) {E₀ E₁ : HLog}
    {a : α} (h : KRuns x σ E₀ a σ' E₁) : logSize E₁ ≤ logSize E₀ + n :=
  hruns_logSize _ hc h

theorem kruns_digest {x : KM HComp α} {σ σ' : KState} {E₀ E₁ : HLog} {a : α}
    (h : KRuns x σ E₀ a σ' E₁) (h0 : ∀ e ∈ E₀, e.2.length = 32) : ∀ e ∈ E₁, e.2.length = 32 :=
  hruns_digest _ h h0

/-! ## Where the operations leave the state -/

section Src

variable {m : Type → Type} [Monad m] [MonadSupport m]
  {hash : List UInt8 → m (List UInt8)}

theorem absorb_state {sc : List F} {s s' : KState} {u : Unit}
    (h : Ret (absorb sc : KM m Unit) s u s') :
    s'.input.length ≤ s.input.length + 4 * sc.length ∧ s'.offset = s.offset
      ∧ s'.transcript = s.transcript := by
  rw [ret_absorb h]
  split
  · exact ⟨Nat.le_add_right _ _, rfl, rfl⟩
  · refine ⟨?_, rfl, rfl⟩
    show (s.input ++ sc.flatMap leBytes).length ≤ _
    rw [List.length_append, length_flatMap_leBytes]

theorem readBase_state {n : ℕ} {s s' : KState} {l : List F}
    (h : Ret (readBase n : KM m (List F)) s l s') :
    l.length = n ∧ s'.input.length ≤ s.input.length + 4 * n
      ∧ s'.offset = s.offset + (n + 7) / 8 * 8 ∧ s'.transcript = s.transcript := by
  obtain ⟨s₀, hraw, rfl⟩ := ret_readBase_spec h
  obtain ⟨hlen, -, -, rfl⟩ := ret_readRaw_spec hraw
  refine ⟨hlen, ?_⟩
  split
  · exact ⟨Nat.le_add_right _ _, rfl, rfl⟩
  · refine ⟨?_, rfl, rfl⟩
    show (s.input ++ l.flatMap leBytes).length ≤ _
    rw [List.length_append, length_flatMap_leBytes, hlen]

theorem readRoot_state {s s' : KState} {l : List F}
    (h : Ret (readRoot : KM m (List F)) s l s') :
    s'.input.length ≤ s.input.length + 32 ∧ s'.offset = s.offset + 8
      ∧ s'.transcript = s.transcript := by
  unfold readRoot at h
  simp only [ret_bind, ret_need, ret_pure] at h
  obtain ⟨_, _, hb, _, _, ⟨-, rfl⟩, -, rfl⟩ := h
  obtain ⟨-, h1, h2, h3⟩ := readBase_state hb
  exact ⟨h1, h2, h3⟩

theorem consumed_state {s s' : KState} {u : Unit} (h : Ret (consumed : KM m Unit) s u s') :
    s' = s ∧ s.offset = s.transcript.size := by
  have hs := ret_consumed h
  unfold consumed at h
  simp only [ret_bind, ret_get, ret_need] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, hc, -⟩ := h
  rw [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hs, hc.1⟩

theorem verifyPath_len {root : List F} {lh idx : ℕ} {o : MerkleOpening} {s s' : KState}
    {u : Unit} (h : Ret (verifyPath hash root lh idx o) s u s') : o.path.length = lh := by
  unfold verifyPath at h
  simp only [ret_bind, ret_need] at h
  obtain ⟨_, _, ⟨hc, -⟩, -⟩ := h
  rw [Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1

end Src

/-! ## The cost of a program -/

namespace KP

/-- **A program's cost**: from `c` bytes counted, `Q` holds of what it returns and the bytes
counted then. Where the program checks that the proof is read, `4 z` is at most the bytes
counted: `z` stands for the proof's length. -/
def costs (z : ℕ) : KP α → (α → ℕ → Prop) → ℕ → Prop
  | ret a, Q, c => Q a c
  | fail, _, _ => True
  | absorb s k, Q, c => k.costs z Q (c + 4 * s.length)
  -- ponytail: 33 by byte drawn, though a digest gives 32 of them: the bytes left would be part
  -- of what is counted. The bound is not what limits the theorem.
  | draw k, Q, c => ∀ b, (k b).costs z Q (c + 33)
  | read n k, Q, c => ∀ v : List F, v.length = n → (k v).costs z Q (c + 4 * ((n + 7) / 8 * 8))
  | commit k, Q, c => ∀ v : List F, (k v).costs z Q (c + 32)
  | opening _ h _ pre k, Q, c => ∀ v : List F, pre v = true →
      (k v).costs z Q (c + (4 * v.length + 2 + h * 66))
  | consumed k, Q, c => 4 * z ≤ c → k.costs z Q c

theorem costs_bind (z : ℕ) (p : KP α) (f : α → KP β) (Q : β → ℕ → Prop) :
    ∀ c : ℕ, (p.bind f).costs z Q c ↔ p.costs z (fun a c' => (f a).costs z Q c') c := by
  induction p with
  | ret a => exact fun c => Iff.rfl
  | fail => exact fun c => Iff.rfl
  | absorb s k ih => exact fun c => ih _
  | draw k ih => exact fun c => forall_congr' fun b => ih b _
  | read n k ih => exact fun c => forall_congr' fun v => imp_congr Iff.rfl (ih v _)
  | commit k ih => exact fun c => forall_congr' fun v => ih v _
  | opening root lh i pre k ih =>
    exact fun c => forall_congr' fun v => imp_congr Iff.rfl (ih v _)
  | consumed k ih => exact fun c => imp_congr Iff.rfl (ih c)

end KP

/-- **A run of a program on the oracle costs what the program costs.** From a log whose digests
are of 32 bytes: the log's size and what is held to be hashed grow by at most the bytes counted,
and four bytes are counted by element of the proof read. -/
theorem krun_costs (z : ℕ) (p : KP α) : ∀ {Q : α → ℕ → Prop} {c : ℕ} {σ : KState} {E₀ : HLog}
    {a : α} {σ' : KState} {E₁ : HLog}, p.costs z Q c → (∀ e ∈ E₀, e.2.length = 32) →
    4 * z + 4 * σ.offset ≤ 4 * σ.transcript.size + c →
    KRuns (p.run queryHash) σ E₀ a σ' E₁ →
    ∃ c', Q a c' ∧ logSize E₁ + σ'.input.length + c ≤ logSize E₀ + σ.input.length + c' ∧
      4 * z + 4 * σ'.offset ≤ 4 * σ'.transcript.size + c' := by
  induction p with
  | ret a₀ =>
    intro Q c σ E₀ a σ' E₁ hp _ hz h
    obtain ⟨hr, rfl⟩ := (hruns_pure _ _ _ _).mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    exact ⟨c, hp, le_rfl, hz⟩
  | fail =>
    intro Q c σ E₀ a σ' E₁ _ _ _ h
    unfold KRuns KP.run at h
    simp only [StateT.run_failure, OptionT.run_failure] at h
    exact absurd ((hruns_pure _ _ _ _).mp h).1 (by simp)
  | absorb s k ih =>
    intro Q c σ E₀ a σ' E₁ hp h0 hz h
    obtain ⟨u, σ₁, E', h1, h2⟩ := kruns_bind h
    have hl := kruns_size (costK_absorb s σ) h1
    obtain ⟨hin, hoff, htr⟩ := letI := hsupportIn E'; absorb_state (kruns_ret h1)
    obtain ⟨c', hQ, hE, hz'⟩ := ih hp (kruns_digest h1 h0) (by rw [hoff, htr]; omega) h2
    exact ⟨c', hQ, by omega, hz'⟩
  | draw k ih =>
    intro Q c σ E₀ a σ' E₁ hp h0 hz h
    obtain ⟨y, σ₁, E', h1, h2⟩ := kruns_bind h
    have hl := kruns_size (costK_drawByte σ) h1
    have hd := kruns_digest h1 h0
    have hs := letI := hsupportIn E'; ret_drawByte (hashIn_queryHash E') (kruns_ret h1)
    rcases hs with ⟨hrem, out, hout, rfl, -⟩ | ⟨hrem, rfl, -⟩
    · rw [ite_eq_left hrem] at hl
      have h32 : out.length = 32 := hd _ hout
      obtain ⟨c', hQ, hE, hz'⟩ := ih y (hp y) hd (by dsimp only; omega) h2
      dsimp only at hE
      exact ⟨c', hQ, by omega, hz'⟩
    · rw [ite_eq_right hrem] at hl
      obtain ⟨c', hQ, hE, hz'⟩ := ih y (hp y) hd (by dsimp only; omega) h2
      dsimp only at hE
      exact ⟨c', hQ, by omega, hz'⟩
  | read n k ih =>
    intro Q c σ E₀ a σ' E₁ hp h0 hz h
    obtain ⟨v, σ₁, E', h1, h2⟩ := kruns_bind h
    have hl := kruns_size (costK_readBase n σ) h1
    obtain ⟨hv, hin, hoff, htr⟩ := letI := hsupportIn E'; readBase_state (kruns_ret h1)
    obtain ⟨c', hQ, hE, hz'⟩ := ih v (hp v hv) (kruns_digest h1 h0)
      (by rw [hoff, htr]; omega) h2
    exact ⟨c', hQ, by omega, hz'⟩
  | commit k ih =>
    intro Q c σ E₀ a σ' E₁ hp h0 hz h
    obtain ⟨v, σ₁, E', h1, h2⟩ := kruns_bind h
    have hl := kruns_size (costK_readRoot σ) h1
    obtain ⟨hin, hoff, htr⟩ := letI := hsupportIn E'; readRoot_state (kruns_ret h1)
    obtain ⟨c', hQ, hE, hz'⟩ := ih v (hp v) (kruns_digest h1 h0) (by rw [hoff, htr]; omega) h2
    exact ⟨c', hQ, by omega, hz'⟩
  | opening root lh i pre k ih =>
    intro Q c σ E₀ a σ' E₁ hp h0 hz h
    obtain ⟨o, σ₁, E', h1, h⟩ := kruns_bind h
    obtain ⟨_, σ₂, E'', h2, h⟩ := kruns_bind h
    obtain ⟨_, σ₃, E₃, h3, h4⟩ := kruns_bind h
    have hl1 := kruns_size (costK_nextOpening σ) h1
    have hl2 := kruns_size (costK_need _ σ₁ 0) h2
    have hl3 := kruns_size (costK_verifyPath root lh i o σ₂) h3
    obtain ⟨hin, -, -, htr, hoff⟩ := letI := hsupportIn E'; ret_nextOpening (kruns_ret h1)
    obtain ⟨hpre, rfl⟩ := letI := hsupportIn E''; (ret_need _ _ _ _).mp (kruns_ret h2)
    let _ := hsupportIn E₃
    obtain ⟨rfl, -⟩ := ret_verifyPath (hashIn_queryHash E₃) (kruns_ret h3)
    have hlen := verifyPath_len (kruns_ret h3)
    have hin' := congrArg List.length hin
    rw [hlen] at hl3
    obtain ⟨c', hQ, hE, hz'⟩ := ih _ (hp _ hpre)
      (kruns_digest h3 (kruns_digest h2 (kruns_digest h1 h0))) (by rw [hoff, htr]; omega) h4
    exact ⟨c', hQ, by omega, hz'⟩
  | consumed k ih =>
    intro Q c σ E₀ a σ' E₁ hp h0 hz h
    obtain ⟨u, σ₁, E', h1, h2⟩ := kruns_bind h
    have hl := kruns_size (costK_consumed σ) h1
    obtain ⟨rfl, hsize⟩ := letI := hsupportIn E'; consumed_state (kruns_ret h1)
    obtain ⟨c', hQ, hE, hz'⟩ := ih (hp (by omega)) (kruns_digest h1 h0) hz h2
    exact ⟨c', hQ, by omega, hz'⟩

/-! ## A bound on a program's cost -/

/-- **A program counts at most `B` bytes**: from any count, `Q` holds of what it returns and of
a count at most `B` more. -/
instance : Costed KP where
  Spends x B P := ∀ (z : ℕ) (Q : _ → ℕ → Prop) (c : ℕ),
    (∀ a c', P a → c' ≤ c + B → Q a c') → x.costs z Q c
  spends_le h hB := fun z Q c hQ => h z Q c fun a c' ha hc => hQ a c' ha (by omega)
  spends_post h hP := fun z Q c hQ => h z Q c fun a c' ha hc => hQ a c' (hP a ha) hc
  spends_pure a _ h := fun _ _ c hQ => hQ a c h (Nat.le_refl _)
  spends_bind {_ _ x f _ _ _ _} hx hf := by
    intro z Q c hQ
    rw [KP.bind_eq, KP.costs_bind]
    exact hx z _ c fun a c' ha hc => hf a ha z Q c' fun b c'' hb hc' => hQ b c'' hb (by omega)

instance : CostedFail KP where
  spends_failure _ _ := fun _ _ _ _ => trivial
  pure_eq _ := rfl

theorem spends_needP (c : Bool) : Spends (needP c) 0 (fun _ => c = true) := by
  unfold needP
  split
  · next h => exact spends_pure_post _ h
  · exact spends_failure _ _

theorem spends_absorbP (s : List F) : Spends (absorbP s) (4 * s.length) (fun _ => True) :=
  fun _ _ _ hQ => hQ () _ trivial (Nat.le_refl _)

theorem spends_drawByteP : Spends drawByteP 33 (fun _ => True) :=
  fun _ _ _ hQ b => hQ b _ trivial (Nat.le_refl _)

theorem spends_readBaseP (n : ℕ) :
    Spends (readBaseP n) (4 * ((n + 7) / 8 * 8)) (fun v => v.length = n) :=
  fun _ _ _ hQ v hv => hQ v _ hv (Nat.le_refl _)

theorem spends_readRootP : Spends readRootP 32 (fun _ => True) :=
  fun _ _ _ hQ v => hQ v _ trivial (Nat.le_refl _)

/-- **An opening, then what reads its leaf**: a leaf longer than `L` is rejected. -/
theorem spends_kopeningP {root : List F} {lh i : ℕ} {pre : List F → Bool} {f : List F → KP β}
    {L B : ℕ} {P : β → Prop}
    (hf : ∀ v, pre v = true → v.length ≤ L → Spends (f v) B P)
    (hlong : ∀ v, pre v = true → ¬ v.length ≤ L → Spends (f v) 0 fun _ => False) :
    Spends (openingP root lh i pre >>= f) (4 * L + 2 + lh * 66 + B) P := by
  intro z Q c hQ
  rw [KP.bind_eq, KP.costs_bind]
  intro v hv
  by_cases hl : v.length ≤ L
  · exact hf v hv hl z Q _ fun b c' hb hc => hQ b c' hb (by omega)
  · exact hlong v hv hl z Q _ fun _ _ hf _ => hf.elim

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact Costed.Spends.post (spends_needP _) fun _ _ => trivial)
macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_needP _)
macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_absorbP _)
macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_drawByteP)
macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_readBaseP _)
macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_readRootP)

/-! ### A program that ends by checking that the proof is read -/

/-- **A program counts at most `B` bytes and checks that the proof is read**: four bytes by
element of the proof are counted when it returns. -/
def KCloses (x : KP α) (B : ℕ) : Prop :=
  ∀ (z : ℕ) (Q : α → ℕ → Prop) (c : ℕ), (∀ a c', c' ≤ c + B → 4 * z ≤ c' → Q a c') →
    x.costs z Q c

theorem KCloses.le {x : KP α} {B B' : ℕ} (h : KCloses x B') (hB : B' ≤ B) : KCloses x B :=
  fun z Q c hQ => h z Q c fun a c' hc hz => hQ a c' (by omega) hz

theorem kcloses_failure (B : ℕ) : KCloses (failure : KP α) B := fun _ _ _ _ => trivial

theorem kcloses_consumedP : KCloses consumedP 0 :=
  fun _ _ c hQ hz => hQ () c (Nat.le_refl _) hz

theorem kcloses_bind {x : KP α} {f : α → KP β} {B₁ B₂ : ℕ} {P : α → Prop}
    (hx : Spends x B₁ P) (hf : ∀ a, P a → KCloses (f a) B₂) : KCloses (x >>= f) (B₁ + B₂) := by
  intro z Q c hQ
  rw [KP.bind_eq, KP.costs_bind]
  exact hx z _ c fun a c' ha hc => hf a ha z Q c' fun b c'' hc' hz => hQ b c'' (by omega) hz

/-- **A program that counts at most `B` bytes and checks that the proof is read**, run on the
oracle from the proof's first element and a log whose digests are of 32 bytes: the log's size
grows by at most `B` and what was held to be hashed, and the proof has at most `B / 4`
elements. -/
theorem ksize_of_closes {body : KP α} {B : ℕ} (hB : KCloses body B) {σ s' : KState}
    {E₀ E : HLog} {a : α} (h0 : ∀ e ∈ E₀, e.2.length = 32)
    (hb : KRuns (body.run queryHash) σ E₀ a s' E) (hσ : σ.offset = 0) :
    logSize E ≤ logSize E₀ + σ.input.length + B ∧ 4 * σ.transcript.size ≤ B := by
  obtain ⟨c', ⟨hc, hz⟩, hE, -⟩ := krun_costs σ.transcript.size body
    (hB σ.transcript.size (fun _ c' => c' ≤ 0 + B ∧ 4 * σ.transcript.size ≤ c') 0
      fun _ _ h1 h2 => ⟨h1, h2⟩)
    h0 (by rw [hσ]) hb
  omega

end ZkLeanVM.Terminal
