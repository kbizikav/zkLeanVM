module

public import ZkLeanVM.Fs.Machine
public import ZkLeanVM.Terminal.Run
public import ZkLeanVM.Terminal.Potential
public import ZkLeanVM.Terminal.Mean

@[expose] public section

/-!
# The terminal verifier's run is a run in the log

The verifier's program, run as the code (`KP.run`) on a proof with a hash whose answers are edges
of a log (`HashIn`), follows the feeds (`ksim`): each digest drawn is an edge with a role, a
Merkle path accepted is a path in the log (`ret_verifyPath`), so the leaf opened is the one the
root's word holds. A run that accepts ends after a role whose program accepts: the log holds an
accepting run (`kaccepts_of_run`).
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier ZkLeanVM.Fs

section

variable {m : Type → Type} [Monad m] [MonadSupport m] (hash : List UInt8 → m (List UInt8))
  (E : HLog)

/-- The hash's answers are edges of the log. -/
def HashIn : Prop := ∀ x d, MonadSupport.mayReturn (hash x) d → (x, d) ∈ E

variable {hash E}

/-! ## The transcript's operations -/

theorem ret_modify {σ : Type} (f : σ → σ) (s : σ) (u : PUnit) (s' : σ) :
    Ret (modify f : StateT σ (OptionT m) PUnit) s u s' ↔ s' = f s := by
  simp [Ret, MonadSupport.mayReturn_pure]

theorem ret_absorb {sc : List F} {s s' : KState} {u : Unit}
    (h : Ret (absorb sc : KM m Unit) s u s') :
    s' = if sc.isEmpty then s
      else { s with input := s.input ++ sc.flatMap leBytes, remaining := 0 } := by
  unfold absorb at h
  split at h
  · next he =>
    rw [ret_pure] at h
    rw [ite_eq_left he]
    exact h.2
  · next he =>
    rw [ret_modify] at h
    rw [ite_eq_right he]
    exact h

/-- A byte drawn: of a new digest, an edge of the log, or of the digest being read. -/
theorem ret_drawByte (hH : HashIn hash E) {s s' : KState} {y : UInt8}
    (h : Ret (drawByte hash) s y s') :
    (s.remaining = 0 ∧ ∃ out, (s.input, out) ∈ E ∧
        s' = { s with input := out, output := out, remaining := 31 } ∧ y = out.getD 31 0) ∨
      (s.remaining ≠ 0 ∧ s' = { s with remaining := s.remaining - 1 } ∧
        y = s.output.getD (s.remaining - 1) 0) := by
  unfold drawByte at h
  rw [ret_bind] at h
  obtain ⟨s₀, s₁, hget, h⟩ := h
  rw [ret_get] at hget
  obtain ⟨rfl, rfl⟩ := hget
  split at h
  · next hz =>
    simp only [ret_bind, ret_liftM, ret_set, ret_pure] at h
    obtain ⟨out, _, ⟨hout, rfl⟩, _, _, rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨hz, out, hH _ _ hout, rfl, rfl⟩
  · next hz =>
    simp only [ret_bind, ret_set, ret_pure] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact Or.inr ⟨hz, rfl, rfl⟩

/-- What `readRaw` reads, and the state it leaves. -/
theorem ret_readRaw_spec {n : ℕ} {s s' : KState} {l : List F}
    (h : Ret (readRaw n : KM m _) s l s') :
    l.length = n ∧ s.offset + (n + rate - 1) / rate * rate ≤ s.transcript.size ∧
      l = ((s.transcript.extract s.offset
        (s.offset + (n + rate - 1) / rate * rate)).toList).take n ∧
      s' = { s with offset := s.offset + (n + rate - 1) / rate * rate } := by
  have hlen := ret_readRaw h
  unfold readRaw at h
  simp only [ret_bind, ret_get, ret_need, ret_set, ret_pure] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hle, rfl⟩, _, _, ⟨-, rfl⟩, _, _, rfl, rfl, rfl⟩ := h
  exact ⟨hlen, of_decide_eq_true hle, rfl, rfl⟩

theorem ret_readBase_spec {n : ℕ} {s s' : KState} {l : List F}
    (h : Ret (readBase n : KM m _) s l s') :
    ∃ s₀, Ret (readRaw n : KM m _) s l s₀ ∧ s' = if l.isEmpty then s₀
      else { s₀ with input := s₀.input ++ l.flatMap leBytes, remaining := 0 } := by
  unfold readBase at h
  simp only [ret_bind, ret_pure] at h
  obtain ⟨l', s₀, hraw, _, s₁, habs, rfl, rfl⟩ := h
  exact ⟨s₀, hraw, ret_absorb habs⟩

theorem ret_nextOpening {s s' : KState} {o : MerkleOpening}
    (h : Ret (nextOpening : KM m _) s o s') :
    s'.input = s.input ∧ s'.remaining = s.remaining ∧ s'.output = s.output ∧
      s'.transcript = s.transcript ∧ s'.offset = s.offset := by
  unfold nextOpening at h
  rw [ret_bind] at h
  obtain ⟨_, _, hget, h⟩ := h
  rw [ret_get] at hget
  obtain ⟨rfl, rfl⟩ := hget
  split at h
  · exact absurd h (not_ret_failure _ _ _)
  · simp only [ret_bind, ret_set, ret_pure] at h
    obtain ⟨_, _, rfl, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ret_consumed {s s' : KState} {u : Unit} (h : Ret (consumed : KM m _) s u s') :
    s' = s := by
  unfold consumed at h
  simp only [ret_bind, ret_get, ret_need] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, -, rfl⟩ := h
  rfl

/-! ## Where the proof is read -/

/-- The state reads the proof `t`, at a multiple of 8. -/
def KReadsAt (t : Array F) (σ : KState) : Prop := σ.transcript = t ∧ σ.offset % 8 = 0

/-- `r` is a chunk of 8 of the proof `t`. -/
def KRootOf (t : Array F) (r : List F) : Prop :=
  ∃ k, 8 * k + 8 ≤ t.size ∧ r = (t.extract (8 * k) (8 * k + 8)).toList

theorem KReadsAt.raw {t : Array F} {n : ℕ} {σ σ₁ : KState} {l : List F} (hat : KReadsAt t σ)
    (h : Ret (readRaw n : KM m _) σ l σ₁) :
    KReadsAt t σ₁ ∧ σ₁.input = σ.input ∧ σ₁.remaining = σ.remaining ∧ σ₁.output = σ.output := by
  obtain ⟨-, -, -, rfl⟩ := ret_readRaw_spec h
  refine ⟨⟨hat.1, ?_⟩, rfl, rfl, rfl⟩
  have := hat.2
  show (σ.offset + (n + rate - 1) / rate * rate) % 8 = 0
  simp only [rate]
  omega

/-- Eight elements read are a chunk of the proof. -/
theorem krootOf_raw {t : Array F} {σ σ₁ : KState} {l : List F} (hat : KReadsAt t σ)
    (h : Ret (readRaw 8 : KM m _) σ l σ₁) : KRootOf t l := by
  obtain ⟨-, hle, rfl, -⟩ := ret_readRaw_spec h
  obtain ⟨rfl, hoff⟩ := hat
  simp only [rate] at hle ⊢
  refine ⟨σ.offset / 8, by omega, ?_⟩
  have e : 8 * (σ.offset / 8) = σ.offset := by omega
  rw [e, List.take_of_length_le (by simp)]

/-! ## Merkle paths -/

theorem ret_leafDigest (hH : HashIn hash E) {sc : List F} {s s' : KState} {d : List F}
    (h : Ret (leafDigest hash sc) s d s') :
    ∃ D, (0 :: sc.flatMap beBytes, D) ∈ E ∧ d = encode240 D ∧ s' = s := by
  unfold leafDigest at h
  simp only [ret_bind, ret_liftM, ret_pure] at h
  obtain ⟨D, _, ⟨hD, rfl⟩, rfl, rfl⟩ := h
  exact ⟨D, hH _ _ hD, rfl, rfl⟩

theorem ret_nodeDigest (hH : HashIn hash E) {a b : List F} {s s' : KState} {d : List F}
    (h : Ret (nodeDigest hash a b) s d s') :
    ∃ l r D, decode240 a = some l ∧ decode240 b = some r ∧ (1 :: l ++ r, D) ∈ E ∧
      d = encode240 D ∧ s' = s := by
  unfold nodeDigest at h
  split at h
  · next l r hl hr =>
    simp only [ret_bind, ret_liftM, ret_pure] at h
    obtain ⟨D, _, ⟨hD, rfl⟩, rfl, rfl⟩ := h
    exact ⟨l, r, D, hl, hr, hH _ _ hD, rfl, rfl⟩
  · exact absurd h (not_ret_failure _ _ _)

/-- The path's fold: after `j` siblings, the digest is that of the leaf's subtree of height
`j`. -/
theorem ret_path_fold {idx : ℕ} {leaf : List F}
    (f : List F × ℕ → List F → KM m (List F × ℕ))
    (hf : ∀ (cur : List F) (i : ℕ) (sib : List F) (s s' : KState) (out : List F × ℕ),
      Ret (f (cur, i) sib) s out s' → s' = s ∧ out.2 = i / 2 ∧
        ((i % 2 = 0 ∧ ∃ l r D, decode240 cur = some l ∧ decode240 sib = some r ∧
            (1 :: l ++ r, D) ∈ E ∧ out.1 = encode240 D) ∨
          (i % 2 ≠ 0 ∧ ∃ l r D, decode240 sib = some l ∧ decode240 cur = some r ∧
            (1 :: l ++ r, D) ∈ E ∧ out.1 = encode240 D))) :
    ∀ (path : List (List F)) (cur : List F) (j : ℕ) (s s' : KState) (out : List F × ℕ),
      Opens E cur j (idx % 2 ^ j) leaf → Ret (path.foldlM f (cur, idx / 2 ^ j)) s out s' →
      Opens E out.1 (j + path.length) (idx % 2 ^ (j + path.length)) leaf ∧ s' = s
  | [], cur, j, s, s', out, ho, h => by
    rw [List.foldlM_nil, ret_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ho, rfl⟩
  | sib :: path, cur, j, s, s', out, ho, h => by
    rw [List.foldlM_cons, ret_bind] at h
    obtain ⟨⟨next, i'⟩, s₁, hstep, hrest⟩ := h
    obtain ⟨rfl, hi', hnode⟩ := hf cur _ sib s s₁ _ hstep
    have hlt : idx % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
    have hi : i' = idx / 2 ^ (j + 1) := by
      rw [show i' = idx / 2 ^ j / 2 from hi', Nat.div_div_eq_div_mul, pow_succ]
    have ho' : Opens E next (j + 1) (idx % 2 ^ (j + 1)) leaf := by
      rw [Nat.mod_pow_succ]
      rcases hnode with ⟨hbit, l, r, D, hl, hr, hmem, hD⟩ | ⟨hbit, l, r, D, hl, hr, hmem, hD⟩
      · rw [hbit, Nat.mul_zero, Nat.add_zero, show next = encode240 D from hD]
        exact .left ho hlt hl hr hmem
      · have hbit' : idx / 2 ^ j % 2 = 1 := by omega
        rw [hbit', Nat.mul_one, show next = encode240 D from hD]
        exact .right ho hlt hl hr hmem
    rw [hi] at hrest
    have := ret_path_fold f hf path next (j + 1) s₁ s' out ho' hrest
    rw [List.length_cons, show j + (path.length + 1) = j + 1 + path.length by omega]
    exact this

/-- **A Merkle path the verifier accepts is a path in the log.** -/
theorem ret_verifyPath (hH : HashIn hash E) {root : List F} {lh idx : ℕ} {o : MerkleOpening}
    {s s' : KState} {u : Unit} (h : Ret (verifyPath hash root lh idx o) s u s') :
    s' = s ∧ Opens E root lh idx o.leafData := by
  unfold verifyPath at h
  simp only [ret_bind, ret_need] at h
  obtain ⟨_, _, ⟨hc1, rfl⟩, _, _, ⟨-, rfl⟩, leaf, s₁, hleaf, ⟨cur, i⟩, s₂, hfold, hfin, rfl⟩ := h
  obtain ⟨D, hD, rfl, rfl⟩ := ret_leafDigest hH hleaf
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
  have h0 : Opens E (encode240 D) 0 (idx % 2 ^ 0) o.leafData := by
    rw [pow_zero, Nat.mod_one]
    exact .leaf hD
  have h1 : idx = idx / 2 ^ 0 := by rw [pow_zero, Nat.div_one]
  rw [h1] at hfold
  have hfold' := ret_path_fold (idx := idx) (leaf := o.leafData) _ (fun cur i sib s s' out hr => by
    dsimp only at hr
    by_cases hbit : i % 2 = 0
    · rw [ite_eq_left hbit, ret_bind] at hr
      obtain ⟨next, s₁, hnode, hp⟩ := hr
      rw [ret_pure] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨l, r, D, hl, hr, hmem, rfl, rfl⟩ := ret_nodeDigest hH hnode
      exact ⟨rfl, rfl, Or.inl ⟨hbit, l, r, D, hl, hr, hmem, rfl⟩⟩
    · rw [ite_eq_right hbit, ret_bind] at hr
      obtain ⟨next, s₁, hnode, hp⟩ := hr
      rw [ret_pure] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨l, r, D, hl, hr, hmem, rfl, rfl⟩ := ret_nodeDigest hH hnode
      exact ⟨rfl, rfl, Or.inr ⟨hbit, l, r, D, hl, hr, hmem, rfl⟩⟩)
    o.path (encode240 D) 0 _ _ (cur, i) h0 hfold
  obtain ⟨hopen, rfl⟩ := hfold'
  rw [Nat.zero_add, hc1.1, Nat.mod_eq_of_lt hc1.2] at hopen
  rw [beq_iff_eq] at hfin
  exact ⟨rfl, hfin ▸ hopen⟩

/-! ## The run follows the feeds -/

variable {S : Type} {fam : KFamily S} {s : S}

/-- **Where a run's string starts**: at the session's seed, or at the digest of an edge with a
role. -/
inductive Src (fam : KFamily S) (E : HLog) (s : S) :
    List UInt8 → List KEv → KP Bool → Buf → Prop → Prop
  | seed : Src fam E s (fam.seed s) [] (fam.prog s) Buf.empty True
  | edge {e : List UInt8 × List UInt8} {st : KSt} : KRole fam E e s st →
      Src fam E s e.2 st.h st.p st.b st.dm

/-- The string of a run's next digest, once an edge, has a role. -/
theorem Src.role {base : List UInt8} {h₀ : List KEv} {p₀ : KP Bool} {b₀ : Buf} {dm₀ : Prop}
    (hs : Src fam E s base h₀ p₀ b₀ dm₀) {x d : List UInt8} {h' : List KEv}
    {k : UInt8 → KP Bool} {g' : Option Prop} (hm : (base ++ x, d) ∈ E)
    (hf : Feed (wordIn E) (fam.G s) h₀ p₀ b₀ x none h' (.draw k) g') :
    KRole fam E (base ++ x, d) s (landK (g'.getD dm₀) h' k d) := by
  cases hs with
  | seed => exact .seed hm hf
  | edge hr => exact .step hr hm hf

/-- A session's program does not accept on a bad history before its first digest. -/
theorem no_accept_at_seed (fam : KFamily S) {W : List F → Word} {s : S} {x : List UInt8}
    {h' : List KEv} {g' : Option Prop}
    (hf : Feed W (fam.G s) [] (fam.prog s) Buf.empty x none h' (.ret true) g')
    (hB : fam.B s h') : False := by
  classical
  have hret : kesc fam.ε (fam.B s) h' (.ret true) Buf.empty = 1 := by
    simp only [kesc]
    rw [ite_eq_left hB]
  have hroot : kesc fam.ε (fam.B s) [] (fam.prog s) Buf.empty ≤ fam.ε := fam.root s
  cases g' with
  | none =>
    rw [hf.kesc_eq fam.ε (fam.B s) rfl rfl, hret] at hroot
    exact absurd hroot (not_le.mpr fam.ε_lt)
  | some q =>
    have hq : q := Feed.doomed fam.ε_lt hf hroot (fun q' hq' => by cases hq') q rfl
    have := Feed.kesc_le hf (fun q' hq' => by cases hq') q rfl hq
    rw [hret] at this
    exact absurd this (not_le.mpr fam.ε_lt)

/-- Commitments occupy a full chunk. A read keeps the unpadded values. -/
def OnTranscript (t : Array F) : ℕ → List KEv → Prop
  | _, [] => True
  | off, .digest _ :: rest => OnTranscript t off rest
  | off, .read xs :: rest =>
    xs = (t.extract off (off + padded xs.length)).toList.take xs.length ∧
    OnTranscript t (off + padded xs.length) rest
  | off, .commit r _ :: rest =>
    off + 8 ≤ t.size ∧ r = (t.extract off (off + 8)).toList ∧ OnTranscript t (off + 8) rest

/-- A digest changes the hash state but cannot change which proof bytes were read. -/
def TranscriptPrefix (t : Array F) (start : ℕ) (h : List KEv) (off : ℕ) : Prop :=
  ∀ rest, OnTranscript t off rest → OnTranscript t start (msgs h ++ rest)

private theorem TranscriptPrefix.read {t : Array F} {start : ℕ} {h : List KEv} {σ σ' : KState}
    {n : ℕ} {l : List F} (pre : TranscriptPrefix t start h σ.offset) (hat : KReadsAt t σ)
    (hr : Ret (readRaw n : KM m _) σ l σ') :
    TranscriptPrefix t start (h ++ [.read l]) σ'.offset := by
  obtain ⟨len, _, data, rfl⟩ := ret_readRaw_spec hr
  intro rest ok
  rw [msgs_read, List.append_assoc]
  refine pre (.read l :: rest) ?_
  rw [OnTranscript, len]
  rw [hat.1] at data
  exact ⟨data, ok⟩

private theorem TranscriptPrefix.commit {t : Array F} {start : ℕ} {h : List KEv} {σ σ' : KState}
    {r : List F} (pre : TranscriptPrefix t start h σ.offset) (hat : KReadsAt t σ)
    (hr : Ret (readRaw 8 : KM m _) σ r σ') (w : Word) :
    TranscriptPrefix t start (h ++ [.commit r w]) σ'.offset := by
  obtain ⟨_, fit, data, rfl⟩ := ret_readRaw_spec hr
  rw [hat.1] at data fit
  intro rest ok
  rw [msgs_commit, List.append_assoc]
  refine pre (.commit r w :: rest) ?_
  rw [OnTranscript]
  rw [List.take_of_length_le (by
    simp only [Array.length_toList, Array.size_extract, rate]
    omega)] at data
  exact ⟨fit, data, ok⟩

/-- **The verifier's run follows the feeds**: from a string's start, the program read so far
against the bytes held, a run that accepts ends at a string's start whose program, read against
the bytes held, accepts, on a history whose roots are chunks of the proof and whose words are
those the roots hold in the log. -/
theorem ksim (hE : NoAcc E) (hH : HashIn hash E) (t : Array F) (start : ℕ) (p : KP Bool) :
    ∀ (h : List KEv) (b : Buf) (g : Option Prop) (σ σ' : KState) (base pend : List UInt8)
      (h₀ : List KEv) (p₀ : KP Bool) (b₀ : Buf) (dm₀ : Prop),
      Src fam E s base h₀ p₀ b₀ dm₀ →
      (∀ {x' h' p' g'}, Feed (wordIn E) (fam.G s) h p b x' g h' p' g' →
        Feed (wordIn E) (fam.G s) h₀ p₀ b₀ (pend ++ x') none h' p' g') →
      σ.input = base ++ pend → σ.remaining = b.rem → (b.rem ≠ 0 → σ.output = b.out) →
      KReadsAt t σ → TranscriptPrefix t start h σ.offset →
      (∀ r w, KEv.commit r w ∈ h → w = wordIn E r ∧ KRootOf t r) →
      p.wp (fun _ _ => True) (kcommitted h) →
      Ret (p.run hash) σ true σ' →
      ∃ (base' : List UInt8) (h₀' : List KEv) (p₀' : KP Bool) (b₀' : Buf) (dm₀' : Prop)
        (x : List UInt8) (h' : List KEv) (g' : Option Prop),
        Src fam E s base' h₀' p₀' b₀' dm₀' ∧
        Feed (wordIn E) (fam.G s) h₀' p₀' b₀' x none h' (.ret true) g' ∧
        OnTranscript t start (msgs h') ∧
        ∀ r w, KEv.commit r w ∈ h' → w = wordIn E r ∧ KRootOf t r := by
  induction p with
  | ret a =>
    intro h b g σ σ' base pend h₀ p₀ b₀ dm₀ hsrc hpart _ _ _ _ tape hw _ hrun
    rw [KP.run, ret_pure] at hrun
    obtain ⟨rfl, -⟩ := hrun
    have := hpart (Feed.done (W := wordIn E) (G := fam.G s) (h := h) (a := true) (b := b) (g := g))
    rw [List.append_nil] at this
    exact ⟨base, h₀, p₀, b₀, dm₀, pend, h, g, hsrc, this, by simpa using tape [] trivial, hw⟩
  | fail =>
    intro h b g σ σ' base pend h₀ p₀ b₀ dm₀ _ _ _ _ _ _ _ _ _ hrun
    rw [KP.run] at hrun
    exact absurd hrun (not_ret_failure _ _ _)
  | absorb sc k ih =>
    intro h b g σ σ' base pend h₀ p₀ b₀ dm₀ hsrc hpart hin hrem hout hat tape hw hwp hrun
    rw [KP.run, ret_bind] at hrun
    obtain ⟨_, σ₁, habs, hk⟩ := hrun
    have hσ₁ := ret_absorb habs
    by_cases he : sc.isEmpty = true
    · rw [ite_eq_left he] at hσ₁
      subst hσ₁
      have hnil : sc = [] := List.isEmpty_iff.mp he
      refine ih h b g σ₁ σ' base pend h₀ p₀ b₀ dm₀ hsrc (fun hf => ?_) hin hrem hout hat tape hw
        hwp hk
      have := hpart (Feed.absorb (s := sc) (b := b) rfl (by rw [ite_eq_left he]; exact hf))
      rwa [hnil, List.flatMap_nil, List.nil_append] at this
    · rw [ite_eq_right he] at hσ₁
      subst hσ₁
      refine ih h Buf.empty g { σ with input := σ.input ++ sc.flatMap leBytes, remaining := 0 }
        σ' base (pend ++ sc.flatMap leBytes) h₀ p₀ b₀ dm₀ hsrc
        (fun hf => ?_) ?_ rfl (fun h0 => absurd rfl h0) ⟨hat.1, hat.2⟩ tape hw hwp hk
      · have := hpart (Feed.absorb (s := sc) (b := b) rfl (by rw [ite_eq_right he]; exact hf))
        rwa [← List.append_assoc] at this
      · show σ.input ++ sc.flatMap leBytes = base ++ (pend ++ sc.flatMap leBytes)
        rw [hin, List.append_assoc]
  | draw k ih =>
    intro h b g σ σ' base pend h₀ p₀ b₀ dm₀ hsrc hpart hin hrem hout hat tape hw hwp hrun
    rw [KP.run, ret_bind] at hrun
    obtain ⟨y, σ₁, hdraw, hk⟩ := hrun
    rcases ret_drawByte hH hdraw with ⟨hz, out, hmem, rfl, rfl⟩ | ⟨hnz, rfl, rfl⟩
    · have hb : b.rem = 0 := by rw [← hrem]; exact hz
      have hfeed := hpart (Feed.hash (W := wordIn E) (G := fam.G s) (h := h) (k := k) (g := g) hb)
      rw [List.append_nil] at hfeed
      rw [hin] at hmem
      have hr := hsrc.role hmem hfeed
      refine ih (out.getD 31 0) (h ++ [KEv.digest out]) ⟨out, 31⟩ none
        { σ with input := out, output := out, remaining := 31 } σ' out [] _ _ _ _
        (Src.edge hr) (fun hf => hf) (List.append_nil _).symm rfl (fun _ => rfl) ⟨hat.1, hat.2⟩
        (by unfold TranscriptPrefix; rw [msgs_digest]; exact tape) (fun r w hm => ?_) ?_ hk
      · rcases List.mem_append.mp hm with hm | hm
        · exact hw r w hm
        · simp at hm
      · rw [kcommitted_digest]
        exact hwp _
    · have hb : b.rem ≠ 0 := by rw [← hrem]; exact hnz
      rw [hout hb, hrem] at hk
      exact ih _ h ⟨b.out, b.rem - 1⟩ g { σ with output := b.out, remaining := b.rem - 1 } σ'
        base pend h₀ p₀ b₀ dm₀ hsrc (fun hf => hpart (Feed.draw hb hf)) hin rfl
        (fun _ => rfl) ⟨hat.1, hat.2⟩ tape hw (hwp _) hk
  | read n k ih =>
    intro h b g σ σ' base pend h₀ p₀ b₀ dm₀ hsrc hpart hin hrem hout hat tape hw hwp hrun
    rw [KP.run, ret_bind] at hrun
    obtain ⟨l, σ₁, hread, hk⟩ := hrun
    obtain ⟨σ₀, hraw, hσ₁⟩ := ret_readBase_spec hread
    obtain ⟨hat₀, hin₀, hrem₀, hout₀⟩ := hat.raw hraw
    have hlen := ret_readRaw hraw
    cases n with
    | zero =>
      have hnil : l = [] := List.length_eq_zero_iff.mp hlen
      subst hnil
      rw [ite_eq_left (List.isEmpty_nil : ([] : List F).isEmpty = true)] at hσ₁
      subst hσ₁
      exact ih [] h b g σ₁ σ' base pend h₀ p₀ b₀ dm₀ hsrc (fun hf => hpart (Feed.read0 hf))
        (hin₀.trans hin) (hrem₀.trans hrem) (fun hb => hout₀.trans (hout hb)) hat₀
        (by obtain ⟨_, _, _, rfl⟩ := ret_readRaw_spec hraw; simpa [rate] using tape) hw (hwp _) hk
    | succ n =>
      have hne : ¬ l.isEmpty = true := by
        intro he
        rw [List.isEmpty_iff.mp he] at hlen
        exact absurd hlen (by simp)
      rw [ite_eq_right hne] at hσ₁
      subst hσ₁
      refine ih l (h ++ [KEv.read l]) Buf.empty (some (fam.G s (h ++ [KEv.read l]) (k l)))
        { σ₀ with input := σ₀.input ++ l.flatMap leBytes, remaining := 0 } σ'
        base (pend ++ l.flatMap leBytes) h₀ p₀ b₀ dm₀ hsrc (fun hf => ?_) ?_ rfl
        (fun h0 => absurd rfl h0) ⟨hat₀.1, hat₀.2⟩
        (tape.read (σ' := σ₀) hat hraw) (fun r w hm => ?_) ?_ hk
      · have := hpart (Feed.read (b := b) (g := g) l hlen rfl hf)
        rwa [← List.append_assoc] at this
      · show σ₀.input ++ l.flatMap leBytes = base ++ (pend ++ l.flatMap leBytes)
        rw [hin₀, hin, List.append_assoc]
      · rcases List.mem_append.mp hm with hm | hm
        · exact hw r w hm
        · simp at hm
      · rw [kcommitted_read]
        exact hwp _
  | commit k ih =>
    intro h b g σ σ' base pend h₀ p₀ b₀ dm₀ hsrc hpart hin hrem hout hat tape hw hwp hrun
    rw [KP.run, ret_bind] at hrun
    obtain ⟨root, σ₁, hroot, hk⟩ := hrun
    unfold readRoot at hroot
    simp only [ret_bind, ret_need, ret_pure] at hroot
    obtain ⟨root', σ₂, hread, _, _, ⟨hd, rfl⟩, rfl, rfl⟩ := hroot
    obtain ⟨σ₀, hraw, hσ₁⟩ := ret_readBase_spec hread
    obtain ⟨hat₀, hin₀, hrem₀, hout₀⟩ := hat.raw hraw
    have hlen := ret_readRaw hraw
    have hrootOf := krootOf_raw hat hraw
    have hne : ¬ root.isEmpty = true := by
      intro he
      rw [List.isEmpty_iff.mp he] at hlen
      exact absurd hlen (by simp)
    rw [ite_eq_right hne] at hσ₁
    subst hσ₁
    refine ih root (h ++ [KEv.commit root (wordIn E root)]) Buf.empty
      (some (fam.G s (h ++ [KEv.commit root (wordIn E root)]) (k root)))
      { σ₀ with input := σ₀.input ++ root.flatMap leBytes, remaining := 0 } σ' base
      (pend ++ root.flatMap leBytes) h₀ p₀ b₀ dm₀ hsrc (fun hf => ?_) ?_ rfl
      (fun h0 => absurd rfl h0) ⟨hat₀.1, hat₀.2⟩
      (tape.commit (σ' := σ₀) hat hraw _) (fun r w hm => ?_) ?_ hk
    · have := hpart (Feed.commit (b := b) (g := g) root hlen hd rfl hf)
      rwa [← List.append_assoc] at this
    · show σ₀.input ++ root.flatMap leBytes = base ++ (pend ++ root.flatMap leBytes)
      rw [hin₀, hin, List.append_assoc]
    · rcases List.mem_append.mp hm with hm | hm
      · exact hw r w hm
      · rw [List.mem_singleton] at hm
        cases hm
        exact ⟨rfl, hrootOf⟩
    · rw [kcommitted_commit]
      exact hwp _
  | opening root lh i pre k ih =>
    intro h b g σ σ' base pend h₀ p₀ b₀ dm₀ hsrc hpart hin hrem hout hat tape hw hwp hrun
    rw [KP.run] at hrun
    simp only [ret_bind, ret_need] at hrun
    obtain ⟨o, _, hopen, _, σ₁, ⟨hpre, rfl⟩, _, σ₂, hpath, hk⟩ := hrun
    obtain ⟨hin₁, hrem₁, hout₁, htr₁, hoff₁⟩ := ret_nextOpening hopen
    obtain ⟨hσ₂, hopens⟩ := ret_verifyPath hH hpath
    rw [hσ₂] at hk
    have hans : kanswer h root lh i = some o.leafData := by
      obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp hwp.1
      unfold kanswer
      rw [hw', Option.bind_some, (hw root w (kwordOf_mem hw')).1]
      exact wordIn_spec hE hopens
    exact ih o.leafData h b g σ₁ σ' base pend h₀ p₀ b₀ dm₀ hsrc
      (fun hf => hpart (Feed.opening hans hpre hf)) (hin₁.trans hin) (hrem₁.trans hrem)
      (fun hb => hout₁.trans (hout hb)) ⟨htr₁.trans hat.1, by rw [hoff₁]; exact hat.2⟩
      (by rw [hoff₁]; exact tape) hw
      (hwp.2 _) hk
  | consumed k ih =>
    intro h b g σ σ' base pend h₀ p₀ b₀ dm₀ hsrc hpart hin hrem hout hat tape hw hwp hrun
    rw [KP.run, ret_bind] at hrun
    obtain ⟨_, σ₁, hc, hk⟩ := hrun
    have := ret_consumed hc
    subst this
    exact ih h b g σ₁ σ' base pend h₀ p₀ b₀ dm₀ hsrc (fun hf => hpart (Feed.consumed hf)) hin
      hrem hout hat tape hw hwp hk

/-- **A run of the verifier's program that accepts is an accepting run in the log**: from the
session's seed, if the histories whose roots are chunks of the proof and whose words are the
log's are bad. -/
theorem kaccepts_of_run (hE : NoAcc E) (hH : HashIn hash E) {σ σ' : KState} {t : Array F}
    (hin : σ.input = fam.seed s) (hrem : σ.remaining = 0) (hat : KReadsAt t σ)
    (hB : ∀ h, OnTranscript t σ.offset (msgs h) → (∀ r w, KEv.commit r w ∈ h → w = wordIn E r ∧ KRootOf t r) → fam.B s h)
    (hrun : Ret ((fam.prog s).run hash) σ true σ') : KAccepts fam E := by
  obtain ⟨base', h₀', p₀', b₀', dm₀', x, h', g', hsrc, hf, tape, hw⟩ :=
    ksim (fam := fam) (s := s) hE hH t σ.offset (fam.prog s) [] Buf.empty none σ σ' (fam.seed s) [] []
      (fam.prog s) Buf.empty True .seed (fun hf => hf) (by rw [hin, List.append_nil]) hrem
      (fun h0 => absurd rfl h0) hat (fun _ ok => ok) (by simp)
      (by rw [kcommitted_nil]; exact fam.opens s) hrun
  cases hsrc with
  | seed => exact absurd (hB h' tape hw) fun hb => no_accept_at_seed fam hf hb
  | edge hr => exact ⟨s, _, _, x, h', g', hr, hf, hB h' tape hw⟩

end

end ZkLeanVM.Terminal
