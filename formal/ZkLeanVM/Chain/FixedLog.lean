module

public import ZkLeanVM.Chain.Probability

@[expose] public section

/-!
# Recursion on a recorded log of fixed Poseidon calls

`Protocol.ideal` builds an ideal family from the log of a random
permutation. Here the log is arbitrary: typically the calls a prover made
to fixed Poseidon, newest first. Three local faults of that log replace
`Protocol.Good`.

* `ReaderFault`: a Lift or Step verifier accepts with its calls in a suffix,
  but no committed word of the next shorter suffix decodes to a valid
  execution.
* `ReductionFault`: a reduction checked under a key carries a false input
  to a true output.
* `CollisionFault`: two different records have logged sponge calls with
  the same digest.

Each is a test of the log alone. None compares it with a random
permutation. When none occurs and the calls of the visited executions are
in the log (`CallsLogged`), the decoded executions form an ideal family
(`ideal_of_safe`). The family can start from several roots, for an
application that accepts many terminal proofs against one log
(`coversAll_of_safe`).

The probability of the three faults is the named assumption about fixed
Poseidon (`pr_not_coversAll`). Under a lazily sampled permutation they cost
at most `logError` together (`pr_local_fault`).
-/

namespace ZkLeanVM.Chain.Protocol

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

variable (D : Protocol) (C : Programs BClaim) (E : Edges)

/-- The test decodes a committed word. It does not ask whether a valid
execution exists that no word of the log determines. -/
def ReaderFault : Prop :=
  ∃ cut P x, cut <:+ E ∧ (P = C.lift ∨ ∃ i, P = C.step i) ∧ (D.layer C P).Checked cut P x ∧
    ¬ (cut.tail.length < cut.length ∧
      ∃ e, (D.layer C P).Candidate cut.tail P x e ∧ Execution.Valid Poseidon.permute P x e)

def ReductionFault : Prop :=
  ∃ k ∈ D.keys, ∃ cs out, k.Checked E cs out ∧ trueOf k.table out ∧ ¬ ∀ c ∈ cs, trueOf k.table c

/-- Two different sized records whose logged sponge calls end at the same digest. -/
def CollisionFault : Prop :=
  ∃ t u a b d, InfoHash E t a d ∧ InfoHash E u b d ∧ a ≠ b

def LocalFault : Prop := D.ReaderFault C E ∨ D.ReductionFault E ∨ CollisionFault E

variable {D C E}

theorem Visit.suffix {root cut e} (h : D.Visit C E root cut e) : cut <:+ E := by
  induction h with
  | node => exact List.suffix_refl E
  | child _ _ _ _ _ _ _ ih => exact (List.tail_suffix _).trans ih

theorem next_of_safe (safe : ¬ D.ReaderFault C E) {cut P x} (hs : cut <:+ E)
    (hp : P = C.lift ∨ ∃ i, P = C.step i) (check : (D.layer C P).Checked cut P x) :
    cut.tail.length < cut.length ∧
      ∃ e, (D.layer C P).Candidate cut.tail P x e ∧ Execution.Valid Poseidon.permute P x e :=
  Classical.byContradiction fun bad => safe ⟨cut, P, x, hs, hp, check, bad⟩

theorem inputs_of_safe (safe : ¬ D.ReductionFault E) {k cs out} (hk : k ∈ D.keys)
    (hc : k.Checked E cs out) (ht : trueOf k.table out) : ∀ c ∈ cs, trueOf k.table c :=
  Classical.byContradiction fun bad => safe ⟨k, hk, cs, out, hc, ht, bad⟩

theorem eq_of_safe (safe : ¬ CollisionFault E) {t u a b d}
    (ha : InfoHash E t a d) (hb : InfoHash E u b d) : a = b :=
  Classical.byContradiction fun bad => safe ⟨t, u, a, b, d, ha, hb, bad⟩

/-! ## The ideal permutation meets the assumption -/

theorem reliable_drop {S : Type} {f : Family S} (h : Reliable f E) : ∀ n, Reliable f (E.drop n)
  | 0 => h
  | n + 1 => by rw [← List.tail_drop]; exact (reliable_drop h n).tail

/-- `Good` is a property of a random permutation's log. It rules out the
three faults on every suffix. -/
theorem no_local_fault (good : D.Good E) : ¬ D.LocalFault C E := by
  rintro (⟨cut, P, x, hs, hp, check, bad⟩ | ⟨k, hk, cs, out, hc, ht, hw⟩ |
    ⟨t, u, a, b, d, ha, hb, ne⟩)
  · obtain ⟨n, rfl⟩ : ∃ n, cut = E.drop n := ⟨_, List.suffix_iff_eq_drop.mp hs⟩
    have r : Reliable (D.layer C P).family (E.drop n) := by
      unfold layer
      split
      · exact reliable_drop good.1 n
      · exact reliable_drop good.2.1 n
    exact bad ((D.layer C P).extract_before r.1 r.2 check)
  · exact hw (Reduction.Key.sound (good.2.2 k hk) hc ht)
  · exact ne (InfoHash.inj good.1.1 ha hb).2

variable (D C) in
theorem pr_local_fault {α : Type} (game : Comp α) {N : ℕ} (hN : N < stateCount)
    (hc : game.QueryCostAtMost permutationCallCost N) :
    Pr ((game.interp lazyPermutation).run []) (fun a => D.LocalFault C a.2) ≤ D.logError N :=
  le_trans (Terminal.pr_mono _ fun _ h good => no_local_fault good h) (D.pr_bad_log game hN hc)

/-! ## An ideal family from several roots -/

variable (D C E)

def VisitFrom (roots : Execution → Prop) (cut : Edges) (e : Execution) : Prop :=
  ∃ r, roots r ∧ D.Visit C E r cut e

def seenFrom (roots : Execution → Prop) (e : Execution) : Prop :=
  ∃ cut, D.VisitFrom C E roots cut e

/-- The length of the shortest suffix on which some root reaches the execution. -/
noncomputable def rankFrom (roots : Execution → Prop) (e : Execution) : ℕ :=
  sInf {m | ∃ cut, D.VisitFrom C E roots cut e ∧ cut.length = m}

/-- The calls of each visited execution are in the log: each verifier
call with a true claim at the suffix where the execution was visited, each
reduction under a key, and the sponge calls of each record read. -/
structure CallsLogged (roots : Execution → Prop) : Prop where
  read : ∀ {cut e P x c}, D.VisitFrom C E roots cut e → (P = C.lift ∨ ∃ i, P = C.step i) →
    C.Verified e (C.capOf P) x c → C.TrueOf P c → (D.layer C P).Checked cut P x
  reduce : ∀ {e cs out}, D.seenFrom C E roots e → C.Reduced e cs out →
    ∀ P, (P = C.lift ∨ P = C.pair ∨ ∃ i, P = C.step i) → C.TrueOf P out →
      ∃ k ∈ D.keys, k.table = P ∧ k.Checked E cs out
  step : ∀ {e a}, D.seenFrom C E roots e → C.Reads e a → ∃ tag, InfoHash E tag a (C.hashStep a)
  leaf : ∀ {e a}, D.seenFrom C E roots e → C.ReadsLeaf e a →
    ∃ tag, InfoHash E tag a (C.hashLeaf a)

variable {D C E} {roots : Execution → Prop}

theorem seenFrom_root {r : Execution} (hr : roots r) : D.seenFrom C E roots r :=
  ⟨E, r, hr, .node⟩

/-- No hypothesis bounds the depth. The rank is a conclusion. -/
theorem ideal_of_safe (hT : C.TrueOf = trueOf) (safe : ¬ D.LocalFault C E)
    (log : D.CallsLogged C E roots) : C.Ideal (D.seenFrom C E roots) (D.rankFrom C E roots) where
  layer e he P x c hp hv ht := by
    obtain ⟨cut, ⟨r, hr, visit⟩, hl⟩ :=
      Nat.sInf_mem (s := {m | ∃ cut, D.VisitFrom C E roots cut e ∧ cut.length = m})
        (by obtain ⟨cut, h⟩ := he; exact ⟨_, cut, h, rfl⟩)
    have check := log.read ⟨r, hr, visit⟩ hp hv ht
    obtain ⟨hlt, e', hc, hval⟩ := next_of_safe (fun h => safe (.inl h)) visit.suffix hp check
    have next : D.VisitFrom C E roots cut.tail e' := ⟨r, hr, visit.child hp hv ht check hc hval⟩
    exact ⟨e', ⟨_, next⟩, lt_of_le_of_lt (Nat.sInf_le ⟨_, next, rfl⟩) (hlt.trans_eq hl), hval⟩
  reduced e he cs out h P hp ht := by
    obtain ⟨k, hk, rfl, hc⟩ := log.reduce he h P hp ht
    rw [hT] at ht ⊢
    exact inputs_of_safe (fun h => safe (.inr (.inl h))) hk hc ht
  hashStep_inj _ _ _ _ he he' ha hb hh := by
    obtain ⟨_, h₁⟩ := log.step he ha
    obtain ⟨_, h₂⟩ := log.step he' hb
    exact eq_of_safe (fun h => safe (.inr (.inr h))) h₁ (hh.symm ▸ h₂)
  hashLeaf_inj _ _ _ _ he he' ha hb hh := by
    obtain ⟨_, h₁⟩ := log.leaf he ha
    obtain ⟨_, h₂⟩ := log.leaf he' hb
    exact eq_of_safe (fun h => safe (.inr (.inr h))) h₁ (hh.symm ▸ h₂)

/-! ## What an application assumes -/

/-- The terminal facts about a Node execution for a statement. -/
def NodeFacts {Claim : Type} (C : Programs Claim) (e : Execution) (s : List F) : Prop :=
  Execution.Valid Poseidon.permute C.node s e ∧ C.TrueOf C.lift (C.nodeLift e) ∧
    C.TrueOf C.pair (C.nodePair e)

/-- One ideal family containing a Node execution for every accepted
statement. An application that hashes what the executions read needs a
single family for all of them, since `Ideal` is not closed under unions. -/
def CoversAll {Claim : Type} (C : Programs Claim) (acc : List F → Prop) : Prop :=
  ∃ (E : Execution → Prop) (rank : Execution → ℕ), C.Ideal E rank ∧
    ∀ s, acc s → ∃ e, E e ∧ NodeFacts C e s

theorem coversAll_of_safe (hT : C.TrueOf = trueOf) (safe : ¬ D.LocalFault C E)
    (log : D.CallsLogged C E roots) {acc : List F → Prop}
    (hroots : ∀ s, acc s → ∃ e, roots e ∧ NodeFacts C e s) : CoversAll C acc :=
  ⟨_, _, ideal_of_safe hT safe log, fun s hs =>
    let ⟨e, hr, h⟩ := hroots s hs
    ⟨e, seenFrom_root hr, h⟩⟩

variable (D C) in
/-- **Recursion with named assumptions on fixed Poseidon.** The roots and
the log can be any functions of the outcome. The first term is the
terminal error. The next three are the local faults of the log, and the
last asks that the log hold the calls of the executions it reaches. -/
theorem pr_not_coversAll {α : Type} (hT : C.TrueOf = trueOf) (coins : Coins α)
    (log : α → Edges) (roots : α → Execution → Prop) (acc : α → List F → Prop) :
    Pr coins (fun o => ¬ CoversAll C (acc o)) ≤
      Pr coins (fun o => ¬ ∀ s, acc o s → ∃ e, roots o e ∧ NodeFacts C e s) +
        Pr coins (fun o => D.ReaderFault C (log o)) + Pr coins (fun o => D.ReductionFault (log o)) +
        Pr coins (fun o => CollisionFault (log o)) +
        Pr coins (fun o => ¬ D.CallsLogged C (log o) (roots o)) := by
  refine le_trans (pr_cover _ (q := fun o => (((¬ ∀ s, acc o s → ∃ e, roots o e ∧ NodeFacts C e s) ∨
      D.ReaderFault C (log o)) ∨ D.ReductionFault (log o)) ∨ CollisionFault (log o)) ?_)
    (add_le_add (le_trans (pr_cover _ fun _ h => h) (add_le_add
      (le_trans (pr_cover _ fun _ h => h) (add_le_add
        (pr_cover _ fun _ h => h) le_rfl)) le_rfl)) le_rfl)
  intro o bad
  by_cases hr : ∀ s, acc o s → ∃ e, roots o e ∧ NodeFacts C e s
  · by_cases hl : D.CallsLogged C (log o) (roots o)
    · by_cases hf : D.LocalFault C (log o)
      · rcases hf with h | h | h
        · exact .inl (.inl (.inl (.inr h)))
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
      · exact absurd (coversAll_of_safe hT hf hl hr) bad
    · exact .inr hl
  · exact .inl (.inl (.inl (.inl hr)))

end ZkLeanVM.Chain.Protocol
