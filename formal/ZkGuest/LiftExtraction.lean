module

public import ZkGuest.Parameters
public import ZkLeanVM.Chain.Log
public import ZkLeanVM.Extract.Terminal

@[expose] public section

/-!
# Recovering a Lift from the first two transcript chunks
-/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Fs
open ZkLeanVM.Whir ZkLeanVM.Extract

def liftMultiplicity : ℕ := 12

theorem lift_checks : Plain.checks liftConfig liftAgreement liftMultiplicity = true := by
  decide +kernel

def liftWord (index : IndexData) : List F → Word := fun root =>
  Merkle.wordAtWidth index.get root (2 ^ liftConfig.factorAt 0)

def extractLift (index : IndexData) (p : Program) (x : List F) (chunks : Array F) :
    Option Execution :=
  (plainExecutions Decoder.reference liftConfig liftAgreement liftMultiplicity 17 chunks
    (liftWord index)).find? (verify maxSteps p x)

variable {E : Edges} {p : Program} {x : List F} {proof : Proof} {chunks : Array F}

theorem extractLift_valid {index : IndexData} {e : Execution}
    (found : extractLift index p x chunks = some e) : e.Valid Poseidon.permute p x :=
  ((verify_iff _ _ _ _).mp (List.find?_some found)).2

set_option maxHeartbeats 1200000 in
theorem lift_source (reliable : Reliable liftFamily E) (wf : p.WellFormed)
    (len : p.bytecode.length = 2 ^ 21)
    (run : MayIn E (verifier oraclePermutation (row liftConfig) (some liftProfile) p x proof) true) :
    ∃ e, e.Valid Poseidon.permute p x ∧ Terminal.Committed liftConfig liftAgreement 17
      (proof.transcript.extract 0 16) (wordIn E) e := by
  let _ := supportIn E
  change MonadSupport.mayReturn
    (verifier oraclePermutation (row liftConfig) (some liftProfile) p x proof) true at run
  have plain : (some liftProfile).any (·.zkPiop) = false := rfl
  obtain ⟨e, σ, σ', chain, sp, fresh, hat, off, ret⟩ :=
    verifier_plain (permIn_oracle E) plain run
  by_contra miss
  apply reliable.2
  refine accepts_of_run_on_tape (σ' := σ') (s := (p.bytecode, x)) reliable.1
    (permIn_oracle E) chain sp fresh hat ?_ ?_
  · intro h tape words
    rw [off] at tape
    refine ⟨p, wf, rfl, ?_⟩
    rintro _ ⟨d, r, w, cfg, pol, pre, bounds, hit, mem, rfl⟩ valid
    obtain rfl := row_eq (c := liftConfig) ⟨_, _, hit⟩
    have eq := (words r w (pre.subset (by simp))).1
    obtain ⟨tail, htail⟩ := pre
    simp only [← htail, List.cons_append, List.nil_append, OnTape] at tape
    rw [show d.cells.length = 5 by rfl, show padded 5 = 8 by decide] at tape
    change d.cells = (proof.transcript.extract 0 8).toList.take 5 ∧ 16 ≤ proof.transcript.size ∧
      r = (proof.transcript.extract 8 16).toList ∧ OnTape proof.transcript 16 tail at tape
    have lb : Nat.log2 p.bytecode.length - 4 = 17 := by rw [len]; decide
    rw [lb] at bounds valid
    refine miss ⟨_, valid, d, pol, bounds, ?_, ?_, ?_, rfl⟩
    · simp only [Array.size_extract]; omega
    · simpa only [Array.extract_extract, Nat.zero_add, show min 8 16 = 8 by decide] using tape.1
    · rw [Array.extract_extract, Nat.zero_add, Nat.zero_add, show min 16 16 = 16 by decide,
        ← tape.2.2.1, ← eq]
      exact lift_close mem
  · simpa only [liftFamily, plainFamilyWith, ite_eq_left (sessionOk_of_accepts plain run)] using ret

theorem lift_found {e : Execution} {prior : Edges} {idx : IndexData}
    (good : NoFail prior) (indexed : idx.get = Merkle.first prior.reverse)
    (stable : wordIn E (firstRoot chunks) = wordIn prior (firstRoot chunks))
    (valid : e.Valid Poseidon.permute p x)
    (src : Terminal.Committed liftConfig liftAgreement 17 chunks (wordIn E) e) :
    ∃ out, extractLift idx p x chunks = some out := by
  have seen : Terminal.Committed liftConfig liftAgreement 17 chunks (liftWord idx) e := by
    obtain ⟨d, pol, bound, size, head, close, eq⟩ := src
    refine ⟨d, pol, bound, size, head, ?_, eq⟩
    unfold Close0 liftWord
    rw [indexed, Merkle.plain_table_eq good]
    unfold firstRoot at stable
    rwa [← stable]
  obtain ⟨mem, steps⟩ := plainExecutions_mem Decoder.reference lift_checks seen
  exact Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨e, mem, (verify_iff _ _ _ _).mpr ⟨steps, valid⟩⟩)

/-- A query with the two first roots as its input halves pins both words before
the auxiliary verifier calls. A repeated query makes no change to the log. -/
def Pinned (prior : Edges) (r : List F) (finalLog : Edges) : Prop :=
  ∃ (later : Edges) (mark : Edge), finalLog = (later ++ mark :: prior).dedup ∧
    (r = capX mark ∨ r = rateX mark)

theorem Pinned.stable {prior : Edges} {r : List F} (seen : Pinned prior r E)
    (good : NoFail E) : NoFail prior.dedup ∧ wordIn E r = wordIn prior.dedup r := by
  obtain ⟨later, mark, rfl, h⟩ := seen
  induction later with
  | nil =>
    simp only [List.nil_append, List.dedup_cons] at good ⊢
    split at good <;> rename_i hmem <;> simp only [hmem, ↓reduceIte]
    · exact ⟨good, trivial⟩
    · exact ⟨good.2.2, wordIn_cons good (.inr h)⟩
  | cons e later ih =>
    simp only [List.cons_append, List.dedup_cons e] at good ⊢
    split at good <;> rename_i hmem <;> simp only [hmem, ↓reduceIte]
    · exact ih good
    · have mem : r ∈ allVals (later ++ mark :: prior).dedup := by
        refine mem_allVals.mpr ⟨mark, List.mem_dedup.mpr (by simp), ?_⟩
        rcases h with rfl | rfl
        · exact capX_mem_vals _
        · exact rateX_mem_vals _
      obtain ⟨ok, eq⟩ := ih good.2.2
      exact ⟨ok, (wordIn_cons good (.inl mem)).trans eq⟩

def CheckedLift (p : Program) (x : List F) (chunks : Array F) (log : Edges) : Prop :=
  ∃ proof : Proof, proof.transcript.extract 0 16 = chunks ∧
    MayIn log (verifier oraclePermutation (row liftConfig) (some liftProfile) p x proof) true

theorem lift_complete {prior : Edges} (reliable : Reliable liftFamily E)
    (wf : p.WellFormed) (len : p.bytecode.length = 2 ^ 21)
    (seen : Pinned prior (firstRoot chunks) E) (checked : CheckedLift p x chunks E) :
    ∃ e, extractLift (indexEdges prior.reverse) p x chunks = some e := by
  obtain ⟨proof, rfl, run⟩ := checked
  obtain ⟨e, valid, src⟩ := lift_source reliable wf len run
  obtain ⟨ok, same⟩ := seen.stable reliable.1
  exact lift_found ok (by rw [← indexEdges_dedup, indexEdges_eq]) same valid src

/-- One event covers both children, including shared queries and equal roots.
The bound applies to logs generated by the same lazy permutation as the checks. -/
theorem lift_log_error {α : Type} (game : Comp α) {q : ℕ}
    (small : q < stateCount) (cost : game.QueryCostAtMost permutationCallCost q) :
    Pr ((game.interp lazyPermutation).run []) (fun o =>
      ∃ (prior : Edges) (p : Program) (x : List F) (chunks : Array F), p.WellFormed ∧ p.bytecode.length = 2 ^ 21 ∧
        Pinned prior (firstRoot chunks) o.2 ∧ CheckedLift p x chunks o.2 ∧
        extractLift (indexEdges prior.reverse) p x chunks = none) ≤
      q * fsDelta error q := by
  have bad := pr_not_reliable liftFamily (Equiv.refl _) game small cost
  simp only [relabel_refl] at bad
  refine (Terminal.pr_mono _ ?_).trans bad
  rintro o ⟨prior, p, x, chunks, wf, len, seen, checked, miss⟩ reliable
  obtain ⟨_, found⟩ := lift_complete reliable wf len seen checked
  exact Option.some_ne_none _ (found.symm.trans miss)

end ZkGuest.Reader
