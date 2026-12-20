module

public import LeanVM.Fs.Zk

@[expose] public section

/-!
# Extracting a child from an earlier permutation log

When a verifier absorbs a commitment, the root is already an input to that
permutation. In a log without accidents its word cannot change from then on.
The word used for extraction therefore exists *before* at least the last query,
even if two verifications share most or all of their queries.
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm

variable {E : Edges} {r : List F} {w : Word}

private theorem settle_commit {h : List Ev} {p : VP Bool} {v : View}
    (hr : Ev.commit r w ∈ (settle h p v).1) : Ev.commit r w ∈ h := by
  induction p generalizing h v with
  | sample k ih =>
    rw [settle] at hr
    split at hr
    · exact look_commit (ih _ hr)
    · exact hr
  | peek k ih => rw [settle] at hr; exact look_commit (ih _ hr)
  | read n k ih =>
    cases n with
    | zero => rw [settle] at hr; exact ih _ hr
    | succ _ => exact hr
  | opening root lh i pre k ih =>
    rw [settle] at hr
    split at hr
    · split at hr
      · exact ih _ hr
      · exact hr
    · exact hr
  | consumed k ih => rw [settle] at hr; exact ih hr
  | _ => exact hr

private theorem advance_origin {W : List F → Word} {G : List Ev → VP Bool → Prop}
    {st st' : MState} {chunk : List F} (ha : advance W G st chunk = some st')
    (hr : Ev.commit r w ∈ st'.h) : Ev.commit r w ∈ st.h ∨ (r = chunk ∧ w = W chunk) := by
  unfold advance at ha
  split at ha
  · split at ha
    · cases ha; exact .inl (settle_commit (by rw [‹settle _ _ _ = _›]; exact hr))
    · cases ha
  · split at ha
    · cases ha; exact .inl (settle_commit (by rw [‹settle _ _ _ = _›]; exact hr))
    · split at ha
      · cases ha
        simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hr
        exact .inl (settle_commit (by rw [‹settle _ _ _ = _›]; exact hr))
      · cases ha
  · cases ha
    simp only [List.mem_append, List.mem_singleton, Ev.commit.injEq] at hr
    exact hr.imp_left fun h => settle_commit (by rw [‹settle _ _ _ = _›]; exact h)
  · cases ha

private theorem Role.commit_origin {S : Type} {fam : Family S} {s : S} {e : Edge} {st : MState}
    (he : Role fam E e s st) (hr : Ev.commit r w ∈ st.h) :
    (∃ a ∈ E, r = rateX a) ∧ w = wordIn E r := by
  induction he with
  | seed _ => rw [land_h] at hr; exact absurd hr List.not_mem_nil
  | @step _ a _ _ _ _ _ ha hx hadv ih =>
    rw [land_h] at hr
    rcases advance_origin hadv hr with h | ⟨rfl, rfl⟩
    · exact ih h
    · exact ⟨⟨a, ha, (capX_of_append hx (capOf_length _)).2.symm⟩, rfl⟩

/-- The log is newest first. A commitment in a completed run is already
determined by the strict prefix obtained by removing the newest edge. -/
theorem Role.commit_before {S : Type} {fam : Family S} {s : S} {e : Edge} {st : MState}
    (he : Role fam E e s st) (hE : NoFail E)
    (hr : Ev.commit r w ∈ (settle st.h st.p st.v).1) :
    E.tail.length < E.length ∧ w = wordIn E.tail r := by
  obtain ⟨⟨a, ha, rfl⟩, rfl⟩ := he.commit_origin (settle_commit hr)
  cases E with
  | nil => exact absurd ha List.not_mem_nil
  | cons x E =>
    refine ⟨Nat.lt_succ_self _, wordIn_cons hE ?_⟩
    rcases List.mem_cons.mp ha with rfl | h
    · exact .inr (.inr rfl)
    · exact .inl (mem_allVals.mpr ⟨_, h, rateX_mem_vals _⟩)

/-- Every acceptance in an earlier log is still present in the final log.
One application of the potential bound accounts for every prefix. -/
theorem Accepts.cons {S : Type} {fam : Family S} {a : Edge}
    (h : Accepts fam E) (hE : NoFail (a :: E)) : Accepts fam (a :: E) := by
  obtain ⟨s, e, st, hr, hp, hb⟩ := h
  exact ⟨s, e, st, hr.cons hE, hp, hb⟩

end LeanVM.Fs

namespace LeanVM.Chain

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

/-- A verifier table and its round-by-round bound. The two modes may
use different tables, list decoders, or error parameters. -/
structure Layer where
  configs : WhirConfigs
  profile : Option Profile
  valid : profile.all (·.valid) = true
  near : WhirConfig → Word → List (List EF)
  ε : ℚ
  nonneg : 0 ≤ ε
  root : ∀ s : Session, SessionOk s → Doomed ε (plainB near s) []
    (if profile.any (·.zkPiop) then zkProg configs profile s else plainProg configs profile s)

namespace Layer

variable (D : Layer)

def family : Family Session :=
  if hz : D.profile.any (·.zkPiop) = true then
    zkFamily D.nonneg D.configs D.profile D.near
      (fun s hs _ => by simpa only [hz, ↓reduceIte] using D.root s hs)
  else
    plainFamily D.nonneg D.configs D.profile D.near
      (fun s hs => by simpa only [ite_eq_right hz] using D.root s hs)

theorem family_error : D.family.ε = D.ε := by unfold family; split <;> rfl

private theorem family_bad : D.family.B = plainB D.near := by unfold family; split <;> rfl

/-- All the verifier's permutation calls, including any openings, have
answers in this log. This is stronger than reaching a guest call site. -/
def Checked (E : Edges) (P : Program) (x : List F) : Prop :=
  P.WellFormed ∧ ∃ proof, MayIn E (verifier oraclePermutation D.configs D.profile P x proof) true

/-- The candidate is determined by a committed word in the given log. -/
def Candidate (E : Edges) (P : Program) (x : List F) (e : Execution) : Prop :=
  ∃ r, plainCand D.near (P, x) (wordIn E r) e

private theorem replay {E : Edges} {P : Program} {x : List F} {p : Proof}
    (h : MayIn E (verifier oraclePermutation D.configs D.profile P x p) true) :
    letI := supportIn E
    let s := (P.bytecode, x)
    ∃ e σ σ', Fs.Chain E (D.family.iv s) (D.family.c₀ s) (D.family.steps s) e ∧
      σ.sponge = e.2.toList ∧ σ.rateFresh = true ∧ ReadsAt p.transcript σ ∧
      Ret ((D.family.prog s).run oraclePermutation) σ true σ' := by
  let _ := supportIn E
  change MonadSupport.mayReturn (verifier oraclePermutation D.configs D.profile P x p) true at h
  dsimp only [family]
  split
  · next hz =>
    obtain ⟨e, σ, σ', hs, hsp, hf, hat, hr⟩ := verifier_zk (permIn_oracle E) hz h
    refine ⟨e, σ, σ', hs, hsp, hf, hat, ?_⟩
    simpa only [zkFamily, ite_eq_left (sessionOk_of_accepts_zk hz h)] using hr
  · next hz =>
    have hn := Bool.eq_false_iff.mpr hz
    obtain ⟨e, σ, σ', hs, hsp, hf, hat, _, hr⟩ := verifier_plain (permIn_oracle E) hn h
    refine ⟨e, σ, σ', hs, hsp, hf, hat, ?_⟩
    simpa only [plainFamily, plainFamilyWith, ite_eq_left (sessionOk_of_accepts hn h)] using hr

/-- Extraction decreases the log length strictly. It needs no hypothesis
on the number of layers or a rank supplied by the prover. -/
theorem extract_before {E : Edges} {P : Program} {x : List F}
    (hE : NoFail E) (good : ¬ Accepts D.family E) (h : D.Checked E P x) :
    E.tail.length < E.length ∧
      ∃ e, D.Candidate E.tail P x e ∧ Execution.Valid Poseidon.permute P x e := by
  obtain ⟨hwf, p, h⟩ := h
  let _ := supportIn E
  obtain ⟨e, σ, σ', hch, hs, hf, hat, hrun⟩ := D.replay h
  let s := (P.bytecode, x)
  have hr : Role D.family E e s ((MState.init (D.family.prog s)).land (rateY e)) := .seed hch
  have hreach := hr.reach
  rw [land_h, land_p, land_v _ _ rfl] at hreach
  obtain ⟨a, st, hrole, hend, _⟩ := sim hE (permIn_oracle E) p.transcript (D.family.prog s)
    [] (View.permuted (rateY e)) σ σ' e _ hr (by rw [land_got]; rfl)
    (by rw [land_h, land_p, land_v _ _ rfl]; rfl) hreach hs rfl hf hat (by simp) hrun
  by_contra hn
  refine good ⟨s, a, st, hrole, hend, ?_⟩
  rw [family_bad]
  refine ⟨P, hwf, rfl, ?_⟩
  intro r w hw child hc hv
  obtain ⟨hlt, rfl⟩ := hrole.commit_before hE hw
  exact hn ⟨hlt, child, ⟨r, hc⟩, hv⟩

end Layer
end LeanVM.Chain
