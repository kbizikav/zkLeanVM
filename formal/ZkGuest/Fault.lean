module

public import ZkGuest.ReaderEvidence
public import ZkGuest.Descent
public import ZkLeanVM.Chain.Drift

@[expose] public section

/-!
# A finite log for a single obstruction

The records and reductions here refer to the actual executions selected
by an obstruction, including alternative valid children of a true call.
The enclosing computation need not have recorded all such children.
-/

namespace ZkGuest.Recursion

open ZkStatement ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain

/-- A violation in the log, together with its origin in the guest. -/
inductive Fault (root : Execution) (E : Edges) : Prop
  | reader {e p x c} : Reached root e → programs.Verified e (programs.capOf p) x c →
      programs.TrueOf p c → Reader.liftLayer.Checked E p x →
      ¬ ValidExecution Poseidon.permute p x → Fault root E
  | reduction {e fs cap cs out k} : Reached root e → ReductionSite e fs cap cs out →
      k ∈ audit.keys → cap.modifyHead (· + 1) = List.ofFn k.iv → k.Checked E cs out →
      trueOf k.table out → (¬ ∀ c ∈ cs, trueOf k.table c) → Fault root E
  | collision {a b t u d} : RecordAt root t a → RecordAt root u b →
      InfoHash E t a d → InfoHash E u b d → a ≠ b → Fault root E
  | cycle {i a H} : Minimal audit (Child root i) StepInfo.claim a a H →
      E.Sublist H → ¬ audit.Ordered E → Fault root E

variable {root : Execution} {E : Edges} {i : Fin 2} {a b : StepInfo BClaim}

def Checks (E : Edges) : Prop :=
  Reader.liftLayer.Checks audit.keys E ∧ Reduction.Timely E

theorem Fault.breach (h : Fault root E) : audit.Breach E := by
  cases h with
  | reader _ _ _ hc bad => exact .reader (.inl rfl) hc bad
  | reduction _ _ hk _ hc ht hw => exact .reduction hk hc ht hw
  | collision _ _ ha hb ne => exact .collision ha hb ne
  | cycle _ _ bad => exact .order bad

theorem Fault.breaks (h : Fault root E) : ¬ Checks E := by
  rintro ⟨⟨reader, reductions⟩, timely⟩
  cases h with
  | reader _ _ _ hc bad =>
    obtain ⟨_, e, _, hv⟩ := Reader.liftLayer.extract_before reader.1 reader.2 hc
    exact bad ⟨e, hv⟩
  | reduction _ _ hk _ hc ht hw => exact hw (Reduction.Key.sound (reductions _ hk) hc ht)
  | collision _ _ ha hb ne => exact ne (InfoHash.inj reader.1 ha hb).2
  | cycle _ _ bad => exact bad ⟨timely, fun k hk => (reductions k hk).1⟩

theorem Collision.evidence (h : Collision root) : Evidence 34 (Fault root) := by
  obtain ⟨t, a, u, b, ra, rb, eq, ne⟩ := h
  refine (ra.evidence.both rb.evidence).map le_rfl ?_
  rintro H ⟨ha, hb⟩
  exact .collision ra rb ha (eq.symm ▸ hb) ne

theorem Child.evidence (h : Child root i a b) : Evidence reductionCalls
    (fun E => Link audit (Child root i) StepInfo.claim E a b) := by
  refine Evidence.map (a := fun E => audit.Depends E a.claim b.claim) ?_ le_rfl
    (fun _ d => ⟨h, d⟩)
  obtain ⟨e, _, v, rfl, cap, _, _, t, mem, rfl, _⟩ := h
  have run := (step_calls i v).2.2.2.2.2
  have site : ReductionSite .. := .step run (List.ne_nil_of_mem mem)
  obtain ⟨hk, hi⟩ := step_key i
  let k := key (programs.step i) (Node.halfCap i) 21
  have ev := reduction_evidence (k := k) site (by rw [cap, capOf_step]; exact hi) rfl (.inl rfl)
  exact ev.map le_rfl fun _ hc =>
    ⟨_, audit_key hk (table_mem (.inr (.inr ⟨i, rfl⟩))), rfl, _, hc,
      List.mem_flatMap.mpr ⟨t, mem, by simp⟩⟩

def Located (q : ℕ) (root : Execution) : Prop :=
  ∃ E, Fixed E ∧ E.Nodup ∧ E.length ≤ q ∧ Fault root E

private theorem locate {q : ℕ} (ev : Evidence q (Fault root)) : Located q root := ev.display

/-- The three retained calls are a certificate, not the cost of finding
the cycle. Selecting the certificate is included in the concrete drift. -/
theorem cycle_witness (path : Relation.TransGen (Child root i) a a) : Located 3 root := by
  obtain ⟨H, h, L, sub, le, order⟩ :=
    descent (D := audit) (claim := StepInfo.claim) path rfl Child.evidence
  exact ⟨L, fun e m => h.1.1 e (sub.subset m), sub.nodup h.1.2.1, le, .cycle h sub order⟩

/-- The only remaining reader exception is at the root itself. -/
theorem Obstruction.isolate {q : ℕ} (hq : liftCalls ≤ q)
    (node : RunsProgram root Node.program) (h : Obstruction root) :
    Located q root ∨ MissingLift root := by
  by_cases coll : Collision root
  · exact .inl (locate (coll.evidence.map ((show 34 ≤ liftCalls by decide +kernel).trans hq)
      (fun _ h => h)))
  cases h with
  | reader r hp call ht bad =>
    rcases reader_evidence (r.inherits node coll) r hp call ht bad with ev | gap
    · refine .inl (locate (ev.map hq ?_))
      intro E hc
      exact .reader r call ht hc bad
    · exact .inr gap
  | @reduction e p _ _ _ _ r hp s ht hw _ =>
    obtain ⟨k, hk, hi, hn, size⟩ := site_key s (r.inherits node coll)
    have ev := reduction_evidence (k := {k with table := p}) s hi hn size
    exact .inl (locate (ev.map ((show reductionCalls ≤ liftCalls by decide +kernel).trans hq)
      (fun _ hc => .reduction r s (audit_key hk (table_mem hp)) hi hc ht hw)))
  | stepHash r r' ha hb eq ne =>
    exact (coll ⟨_, _, _, _, ⟨_, r, .inl ⟨rfl, ha⟩⟩, ⟨_, r', .inl ⟨rfl, hb⟩⟩, eq, ne⟩).elim
  | leafHash r r' ha hb eq ne =>
    exact (coll ⟨_, _, _, _, ⟨_, r, .inr ⟨rfl, ha⟩⟩, ⟨_, r', .inr ⟨rfl, hb⟩⟩, eq, ne⟩).elim
  | cycle path =>
    obtain ⟨L, fixed, distinct, le, fault⟩ := cycle_witness path
    exact .inl ⟨L, fixed, distinct, le.trans ((show 3 ≤ liftCalls by decide +kernel).trans hq),
      fault⟩

end ZkGuest.Recursion
