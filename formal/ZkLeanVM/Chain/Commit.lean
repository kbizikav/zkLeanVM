module

public import ZkLeanVM.Chain.Node

@[expose] public section

/-!
# The fixed commitment computed

`terminal_chain_sound` is of an adversary whose log opens the fixed root as the fixed
polynomial's leaves (`Terminal.FixedIn`). Here that is what an adversary has who is given the
root of a tree computed over those leaves (`treeDigest`): the tree's hashes are in the log
(`treeDigest_opens`), and stay in it (`may_committed`). So the theorem holds of such an
adversary with no condition on its log (`terminal_chain_committed`).
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Verifier ZkLeanVM.Whir ZkLeanVM.Terminal ZkLeanVM.Fs
open ZkStatement.Rpm

variable {α β : Type}

/-- **The digest of the tree** of height `lh` over the leaves from `off`: a leaf's hash, or the
hash of the two halves' digests (as `Opens` reads a path). -/
def treeDigest (leaf : ℕ → List F) : ℕ → ℕ → HComp (List UInt8)
  | 0, off => queryHash (0 :: (leaf off).flatMap beBytes)
  | lh + 1, off => treeDigest leaf lh off >>= fun a =>
      treeDigest leaf lh (off + 2 ^ lh) >>= fun b => queryHash (1 :: childBytes a ++ childBytes b)

/-- A hash leaves its string and digest in the log. -/
theorem hruns_queryHash {x D : List UInt8} {E E' : HLog} (h : HRuns (queryHash x) E D E') :
    (x, D) ∈ E' := by
  have h' : HRuns (Free.query (HQuery.hash x) fun r => Free.pure r) E D E' := h
  obtain ⟨r, E₁, hs, hk⟩ := (hruns_query _ _ _ _ _).mp h'
  obtain ⟨rfl, rfl⟩ := (hruns_pure _ _ _ _).mp hk
  exact (hstep_facts hs).1

/-- **The log after the tree is computed opens every leaf under its digest.** -/
theorem treeDigest_opens (leaf : ℕ → List F) : ∀ (lh off : ℕ) {E E' : HLog} {D : List UInt8},
    HRuns (treeDigest leaf lh off) E D E' →
    ∀ j < 2 ^ lh, Opens E' (encode240 D) lh j (leaf (off + j))
  | 0, off, E, E', D, h, j, hj => by
    obtain rfl : j = 0 := by simpa using hj
    exact .leaf (hruns_queryHash h)
  | lh + 1, off, E, E', D, h, j, hj => by
    have h' : HRuns (treeDigest leaf lh off >>= fun a => treeDigest leaf lh (off + 2 ^ lh)
        >>= fun b => queryHash (1 :: childBytes a ++ childBytes b)) E D E' := h
    rw [hruns_bind] at h'
    obtain ⟨a, E₁, ha, h'⟩ := h'
    rw [hruns_bind] at h'
    obtain ⟨b, E₂, hb, hq⟩ := h'
    have hm := hruns_queryHash hq
    have h2 : ∀ e ∈ E₂, e ∈ E' := hruns_sub _ hq
    have h1 : ∀ e ∈ E₁, e ∈ E' := fun e he => h2 e (hruns_sub _ hb e he)
    by_cases hlt : j < 2 ^ lh
    · exact .left ((treeDigest_opens leaf lh off ha j hlt).mono h1) hlt (decode240_encode240 a)
        (decode240_encode240 b) hm
    · have hj' : j - 2 ^ lh < 2 ^ lh := by rw [pow_succ] at hj; omega
      have hop := (treeDigest_opens leaf lh (off + 2 ^ lh) hb (j - 2 ^ lh) hj').mono h2
      have e1 : off + 2 ^ lh + (j - 2 ^ lh) = off + j := by omega
      have e2 : j - 2 ^ lh + 2 ^ lh = j := by omega
      rw [e1] at hop
      have := Opens.right hop hj' (decode240_encode240 a) (decode240_encode240 b) hm
      rwa [e2] at this

/-- A recorded computation's run is a run of the computation. -/
theorem hruns_of_record (x : HComp α) : ∀ {log log' : HLog} {E₀ E₁ : HLog} {a : α},
    HRuns ((x.interp hrecord).run log) E₀ (a, log') E₁ → HRuns x E₀ a E₁ := by
  induction x with
  | pure a₀ =>
    intro log log' E₀ E₁ a h
    have h' : HRuns (Free.pure (a₀, log) : HComp (α × HLog)) E₀ (a, log') E₁ := h
    obtain ⟨heq, rfl⟩ := (hruns_pure _ _ _ _).mp h'
    cases heq
    exact (hruns_pure _ _ _ _).mpr ⟨rfl, rfl⟩
  | query q k ih =>
    intro log log' E₀ E₁ a h
    have h' : HRuns (Free.query q fun r => ((k r).interp hrecord).run (hlogAdd q r log)) E₀
        (a, log') E₁ := h
    obtain ⟨r, E', hs, hk⟩ := (hruns_query _ _ _ _ _).mp h'
    exact (hruns_query _ _ _ _ _).mpr ⟨r, E', hs, ih r hk⟩

/-- **What the experiment may return**: the adversary's value, from a run of it, with a log of
that run's hashes. -/
theorem may_kexperiment {A : HComp β} {verify : β → HComp Bool} {o : β × HLog × Bool}
    (h : May (hrun (kexperiment A verify)) o) :
    ∃ E₁, HRuns A [] o.1 E₁ ∧ ∀ e, e ∈ E₁ ↔ e ∈ o.2.1 := by
  have h' : May (Prod.fst <$> ((kexperiment A verify).interp lazyOracle).run []) o := h
  obtain ⟨⟨o', E⟩, hm, rfl⟩ := (may_map _ _ _).mp h'
  have hr : HRuns ((A.interp hrecord).run [] >>= fun p => verify p.1 >>= fun ok =>
      pure (p.1, p.2, ok)) [] o E := hm
  rw [hruns_bind] at hr
  obtain ⟨p, E₁, hadv, hr⟩ := hr
  rw [hruns_bind] at hr
  obtain ⟨ok, E₂, -, hret⟩ := hr
  obtain ⟨rfl, -⟩ := (hruns_pure _ _ _ _).mp hret
  exact ⟨E₁, hruns_of_record A hadv, hruns_record A hadv (by simp)⟩

/-- **An adversary given the tree's root has the leaves in its log.** -/
theorem may_committed (leaf : ℕ → List F) (lh : ℕ) {A : List F → HComp β}
    {verify : β → HComp Bool} {o : β × HLog × Bool}
    (h : May (hrun (kexperiment (treeDigest leaf lh 0 >>= fun D => A (encode240 D)) verify)) o) :
    ∃ root E E₁, HRuns (A root) E o.1 E₁ ∧ ∀ j < 2 ^ lh, Opens o.2.1 root lh j (leaf j) := by
  obtain ⟨E₁, hr, hlog⟩ := may_kexperiment h
  rw [hruns_bind] at hr
  obtain ⟨D, E, hc, hA⟩ := hr
  refine ⟨_, E, E₁, hA, fun j hj => ?_⟩
  have := treeDigest_opens leaf lh 0 hc j hj
  rw [Nat.zero_add] at this
  exact this.mono fun e he => (hlog e).mp (hruns_sub _ hA e he)

theorem pr_mono_may (c : ZkStatement.Rpm.Coins α) {p q : α → Prop}
    (h : ∀ a, May c a → p a → q a) : Pr c p ≤ Pr c q := by
  classical
  rw [pr_eq_ex, pr_eq_ex]
  refine ex_mono_may c fun a ha => ?_
  by_cases hp : p a
  · rw [ite_eq_left hp, ite_eq_left (h a ha hp)]
  · rw [ite_eq_right hp]
    split_ifs <;> norm_num

/-- **The terminal verifier's acceptance gives the chains, the fixed commitment computed.** As
`terminal_chain_sound`, of an adversary given the root of the tree computed over the fixed
polynomial's leaves and returning inputs with that root: the verifier accepts an input that is
the node's for some claims, while what it states is not derived by steps of each of the two step
programs' rules, with probability at most `N (ε + 4N/256^30 + T/256^30)`, the tree's hashes
counted in `Q`. -/
theorem terminal_chain_committed {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig) (profile : Profile)
    (bytecodeLog : ℕ)
    (p : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → MParams cfg ε 3 batchingPowBits)
    {L : ℕ} (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L)
    (hagr : ∀ cfg h, 2 ^ nv cfg 1 ≤ (p cfg h).a 0)
    (hlh : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → lh cfg 0 ≤ 24)
    (hε₁ : ((5 * (L ^ 2 * 2 ^ 30) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : ((26 * (L ^ 3 * tNcons) + L ^ 3 * tNcons + L ^ 3 * 1 : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L ^ 3 * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L ^ 3 * (tValues 2 - 1) + (3 + 26) * L ^ 3 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (QV T : ℕ)
    {N : ℕ} (hN : bytecodeLog + 6 ≤ N) {Q₀ : List EF} (hQ₀ : Q₀.length = 2 ^ N)
    (C : Programs BClaim) (cap : List F) {E : Execution → Prop} {rank : Execution → ℕ}
    (hsize : ∀ (b : {b : TInput // b.Small}) (E₁ E : HLog),
      (∃ spark lift, NodeInput N bytecodeLog cap b.1 spark lift) →
      (∀ e ∈ E₁, e.2.length = 32) → HRuns (tVerify whirConfig profile bytecodeLog b) E₁ true E →
      logSize E ≤ logSize E₁ + QV ∧ b.1.proof.transcript.size ≤ 8 * T)
    (hS : C.Spec) (hI : C.Ideal E rank)
    (hE : ∀ e st, Execution.Valid Poseidon.permute C.node st e → E e)
    (hwf : C.node.WellFormed) (hcode : C.node.code.size = 2 ^ bytecodeLog)
    (hnode : blockAt Q₀ (bytecodeLog + 4) 3 = C.node.bytecode.map EF.ofBase)
    (hlift : ∀ c : BClaim, c.1.length = bytecodeLog + 4 →
      evalMultilinearByEvals (blockAt Q₀ (bytecodeLog + 4) 2) c.1 = c.2 → C.TrueOf C.lift c)
    (hpair : ∀ c : BClaim, c.1.length = bytecodeLog + 5 →
      evalMultilinearByEvals (blockAt Q₀ (bytecodeLog + 5) 0) c.1 = c.2 → C.TrueOf C.pair c)
    (hreg : ∀ (e : Execution) (st : List F) (lift spark : BClaim),
      Execution.Valid Poseidon.permute C.node st e →
      lift.1.length = bytecodeLog + 4 → spark.1.length = bytecodeLog + 5 →
      (∀ i, (hi : i < (nodeRegion lift spark cap st).values.length) →
        e.memory.cell ((nodeRegion lift spark cap st).start + i)
          = (nodeRegion lift spark cap st).values[i]) →
      C.nodeLift e = lift ∧ C.nodePair e = spark)
    {cfg : WhirConfig} (hcfg : whirConfig profile.logInvRate N = some cfg)
    (hlen : Q₀.length = 2 ^ (cfg.factorAt 0 + nv cfg 1))
    (leaf : ℕ → List F)
    (hleaf : ∀ j < 2 ^ lh cfg 0,
      (leaf j).map EF.ofBase = encLeaf (nv cfg 1) (cfg.factorAt 0) Q₀ (domPt (lh cfg 0) j))
    (A : List F → HComp {b : TInput // b.Small})
    (hroot : ∀ root E₀ b E₁, HRuns (A root) E₀ b E₁ → b.1.fixed.root = root)
    (Q : ℕ) (hQ : (treeDigest leaf (lh cfg 0) 0 >>= fun D => A (encode240 D)).QueryCostAtMost
      hashCost Q) :
    Pr (hrun (kexperiment (treeDigest leaf (lh cfg 0) 0 >>= fun D => A (encode240 D))
          (tVerify whirConfig profile bytecodeLog)))
        (fun o => o.2.2 = true ∧ (∃ spark lift, NodeInput N bytecodeLog cap o.1.1 spark lift)
          ∧ ¬ ∀ i, Derivable (C.rule i) (C.maxChildren i) o.1.1.publicInput)
      ≤ ((Q + QV : ℕ) : ℚ) * (kfsDelta ε (Q + QV) + T / 256 ^ 30) := by
  refine le_trans (pr_mono_may _ fun o ho hev => ?_)
    (terminal_chain_sound hε0 hε1 whirConfig profile bytecodeLog p hL hagr hlh hε₁ hε₂ hε₃ hε₄
      QV T hN hQ₀ C cap hsize hS hI hE hwf hcode hnode hlift hpair hreg _ Q hQ)
  obtain ⟨hok, ⟨spark, lift, hin⟩, hno⟩ := hev
  refine ⟨hok, fun cfg' hc' => ?_, ⟨spark, lift, hin⟩, hno⟩
  rw [hin.1, hcfg] at hc'
  obtain rfl := Option.some.inj hc'
  obtain ⟨root, E₀, E₁, hA, hop⟩ := may_committed leaf (lh cfg 0) ho
  rw [hroot root E₀ _ E₁ hA]
  exact ⟨hlen, fun j hj => ⟨leaf j, hop j hj, hleaf j hj⟩⟩

end ZkLeanVM.Chain
