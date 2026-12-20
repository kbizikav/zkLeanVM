module

public import LeanVM.Fs.Tree
public import LeanVMStatement.Verifier.Execution

@[expose] public section

/-!
# The seed of a session

A session is what the verifier reads of a statement: the bytecode and the public input. Before
it reads the proof the verifier hashes the bytecode, compresses the hash with a domain separator
and with the profile, starts its sponge from the result and absorbs the modes and the public
input. In the log this is a chain (`seedIv`, `seedC`, `seedSteps`), and the chains of two sessions,
each followed by sponge steps, are equal only if the sessions are (`seed_sep`): a proof's
challenges are bound to its statement.
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier

/-- A statement as the verifier reads it: the bytecode and the public input. -/
abbrev Session : Type := List F × List F

/-- The chunks absorbed once the sponge starts, in order: the modes, then the public input. -/
def seedObs (profile : Option Profile) (publicInput : List F) : List (List F) :=
  ((if profile.any (·.zkWhir) then [zkWhirModeObservation] else []) ++
    if profile.any (·.zkPiop) then [zkPiopModeObservation] else []) ++ [publicInput]

/-- The capacity the bytecode's hash starts from: the number of its elements. Where that is zero
in the field, which the verifier rejects, one. -/
def seedIv (s : Session) : List F :=
  if leafIv (chunks8 s.1) = zeros then natToF 1 :: List.replicate 7 0 else leafIv (chunks8 s.1)

/-- The bytecode's first chunk. -/
def seedC (s : Session) : List F := (chunks8 s.1).headD []

/-- **The seed's steps**, the last first: the chunks absorbed after the first; the first, on the
right of the capacity the sponge starts from; the profile; the domain separator, on the right of
the bytecode's hash; the bytecode's chunks after the first. -/
def seedSteps (profile : Option Profile) (s : Session) : List Step :=
  (seedObs profile s.2).tail.reverse.map absStep ++
    (⟨.dig, true, (seedObs profile s.2).headD []⟩ ::
      ((profile.toList.map fun p => (⟨.dig, true, p.encoding⟩ : Step)) ++
        (⟨.rateY, true, snarkDomainSep⟩ :: (chunks8 s.1).tail.reverse.map absStep)))

theorem seedIv_form (s : Session) : IVform (seedIv s) := by
  unfold seedIv
  split
  · exact ⟨natToF 1, rfl⟩
  · exact leafIv_form _

theorem seedIv_ne (s : Session) : seedIv s ≠ zeros := by
  unfold seedIv
  split
  · decide
  · next h => exact h

theorem seedSteps_left (profile : Option Profile) (s : Session) :
    ∀ st ∈ seedSteps profile s, st.left = true := by
  intro st hst
  simp only [seedSteps, List.mem_append, List.mem_cons, List.mem_map] at hst
  rcases hst with ⟨c, -, rfl⟩ | rfl | ⟨p, -, rfl⟩ | rfl | ⟨c, -, rfl⟩ <;> rfl

/-! ## Separation -/

/-- Two lists split at their first element with a property split alike. -/
theorem append_cons_inj_of_first {α : Type} (p : α → Prop) {A A' B B' : List α} {a a' : α}
    (hA : ∀ x ∈ A, ¬ p x) (hA' : ∀ x ∈ A', ¬ p x) (ha : p a) (ha' : p a')
    (h : A ++ a :: B = A' ++ a' :: B') : A = A' ∧ a = a' ∧ B = B' := by
  induction A generalizing A' with
  | nil =>
    cases A' with
    | nil => simpa using h
    | cons y A' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [h.1] at ha
      exact absurd ha (hA' y List.mem_cons_self)
  | cons x A ih =>
    cases A' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [← h.1] at ha'
      exact absurd ha' (hA x List.mem_cons_self)
    | cons y A' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := ih (fun z hz => hA z (List.mem_cons_of_mem _ hz))
        (fun z hz => hA' z (List.mem_cons_of_mem _ hz)) h.2
      exact ⟨by rw [h.1, h1], h2, h3⟩

theorem eq_of_head_tail {l l' : List (List F)} (hl : l ≠ []) (hl' : l' ≠ [])
    (hh : l.headD [] = l'.headD []) (ht : l.tail = l'.tail) : l = l' := by
  cases l <;> cases l' <;> simp_all

theorem flatten_eq_of_head_tail {l l' : List (List F)} (hh : l.headD [] = l'.headD [])
    (ht : l.tail = l'.tail) : l.flatten = l'.flatten := by
  cases l <;> cases l' <;> simp_all

theorem seedObs_ne_nil (profile : Option Profile) (publicInput : List F) :
    seedObs profile publicInput ≠ [] := by
  simp [seedObs]

theorem seedObs_length (profile : Option Profile) (a b : List F) :
    (seedObs profile a).length = (seedObs profile b).length := by
  simp [seedObs]

theorem seedObs_inj {profile : Option Profile} {a b : List F}
    (h : seedObs profile a = seedObs profile b) : a = b := by
  unfold seedObs at h
  simpa using List.append_cancel_left h

/-- **The seeds are separated**: a seed followed by sponge steps is another session's, followed
by sponge steps, only if the sessions are equal. -/
theorem seed_sep (profile : Option Profile) (s s' : Session) (l l' : List (List F))
    (hc : seedC s = seedC s')
    (h : l.map absStep ++ seedSteps profile s = l'.map absStep ++ seedSteps profile s') :
    s = s' := by
  unfold seedSteps at h
  rw [← List.append_assoc, ← List.append_assoc] at h
  have hcap : ∀ (l o : List (List F)), ∀ x ∈ l.map absStep ++ o.map absStep,
      ¬ x.sel ≠ Sel.capY := by
    intro l o x hx
    rcases List.mem_append.mp hx with hx | hx <;>
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      simp [absStep]
  obtain ⟨h1, h2, h3⟩ := append_cons_inj_of_first (fun st : Step => st.sel ≠ Sel.capY)
    (hcap _ _) (hcap _ _) (by simp) (by simp) h
  -- the chunks absorbed
  have h1' := (List.append_inj' h1 (by
    simp only [List.length_map, List.length_reverse, List.length_tail]
    rw [seedObs_length profile s.2 s'.2])).2
  have htail : (seedObs profile s.2).tail = (seedObs profile s'.2).tail :=
    List.reverse_injective (List.map_injective_iff.mpr absStep_injective h1')
  have hhead : (seedObs profile s.2).headD [] = (seedObs profile s'.2).headD [] := by
    simpa using h2
  have hpi : s.2 = s'.2 := seedObs_inj
    (eq_of_head_tail (seedObs_ne_nil _ _) (seedObs_ne_nil _ _) hhead htail)
  -- the bytecode
  have h3' := List.append_cancel_left h3
  simp only [List.cons.injEq, true_and] at h3'
  have hbt : (chunks8 s.1).tail = (chunks8 s'.1).tail :=
    List.reverse_injective (List.map_injective_iff.mpr absStep_injective h3')
  have hbc : s.1 = s'.1 :=
    (chunks8_flatten s.1).symm.trans ((flatten_eq_of_head_tail hc hbt).trans (chunks8_flatten s'.1))
  exact Prod.ext hbc hpi

end LeanVM.Fs
