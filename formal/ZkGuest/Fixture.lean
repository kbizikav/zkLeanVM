module

public import ZkGuest.Programs

@[expose] public section

/-!
# Scope of the two sample rules

Only the length of the statement matters for these two rules. This
regression check depends on the two instructions at the rule entry,
including their salts, and on the suffix semantics of `StatedAt`.
-/

namespace ZkGuest.Fixture

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM.Chain ZkLeanVM.Guest
open ZkLeanVM.Terminal ZkLeanVM.Fs

/-- The sample rule checks a single salt and returns to the caller. Its suffix
can end immediately, so the rule predicate alone puts no constraint on the output. -/
private def fixtureFrame (salt : F) (s : List F) : Memory :=
  ⟨2 ^ 16, fun i =>
    if i ≥ 24 then s.getD (i - 24) 0
    else match i with
      | 0 => 131071
      | 3 => 8
      | 4 => 24
      | 5 => salt
      | _ => 0⟩

private theorem statement_cells (salt : F) (s : List F) (hs : s.length = 8) :
    cells (fixtureFrame salt s) 24 8 = s := by
  have region : ∀ i, (hi : i < s.length) → (fixtureFrame salt s).cell (24 + i) = s[i] := by
    intro i hi
    simp [fixtureFrame, List.getD_eq_getElem?_getD, hi]
  have hc := cells_of_region (fixtureFrame salt s) region 0 8 (by omega) (by decide)
  rw [List.drop_zero, List.take_of_length_le (by omega)] at hc
  exact hc

private theorem rule_at (p : Program) (salt : F) (s : List F) (hs : s.length = 8)
    (ending : p.endingPc = 131071)
    (check : p.code[40895]? = some
      (.computation .add (.constant 0) (.memoryAfterFp 5) (.constant salt)))
    (ret : p.code[40896]? = some
      (.jump (.constant 1) (.memoryAfterFp 0) (.memoryAfterFp 1))) :
    ∃ e, StatedAt Poseidon.permute p 40895 2 e [] s := by
  let m := fixtureFrame salt s
  refine ⟨⟨m, 0, 2⟩, 0, 0, ?_, rfl, ?_, ?_, statement_cells salt s hs⟩
  · obtain ⟨hc, ec⟩ := Array.getElem?_eq_some_iff.mp check
    obtain ⟨hr, er⟩ := Array.getElem?_eq_some_iff.mp ret
    refine ⟨2, rfl, ⟨131071, 0⟩, ?_, by rw [ending]; rfl⟩
    change ZkStatement.run Poseidon.permute p m 2 ⟨40895, 0⟩ = some ⟨131071, 0⟩
    simp only [ZkStatement.run, show (40895 : F).val = 40895 from rfl, hc, ↓reduceDIte, ec]
    have step1 : step Poseidon.permute m ⟨40895, 0⟩
        (.computation .add (.constant 0) (.memoryAfterFp 5) (.constant salt))
        = some ⟨40896, 0⟩ := by
      have hread : m.read 5 = some salt := rfl
      simp [step, MemOrConstant.value, MemOrFpOrConstant.value, Operation.apply, hread]
      rfl
    simp only [step1, Option.bind_some, show (40896 : F).val = 40896 from rfl, hr, ↓reduceDIte, er]
    rfl
  · intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  · intro i _ hi
    interval_cases i <;> rfl

private theorem rule (s : List F) (hs : s.length = 8) (i : Fin 2) :
    programs.rule i [] s := by
  fin_cases i
  · exact rule_at Step0.program 1 s hs Step0.endingPc_eq
      (by simp only [guest_code]) (by simp only [guest_code])
  · exact rule_at Step1.program 2 s hs Step1.endingPc_eq
      (by simp only [guest_code]) (by simp only [guest_code])

private theorem stated_length {p : Program} {e : Execution} {cs : List (List F)} {s : List F}
    (h : StatedAt Poseidon.permute p 40895 2 e cs s) : s.length = 8 := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact length_cells _ _ _

theorem derivable_iff (i : Fin 2) (s : List F) :
    Derivable (programs.rule i) (programs.maxChildren i) s ↔ s.length = 8 := by
  constructor
  · rintro ⟨_, _, h⟩
    fin_cases i
    · obtain ⟨e, hr⟩ := h
      exact stated_length (p := Step0.program) hr
    · obtain ⟨e, hr⟩ := h
      exact stated_length (p := Step1.program) hr
  · exact fun hs => .step (children := []) (Nat.zero_le _) (by simp) (rule s hs i)

/-- The event is empty already by the input length check. No extraction,
program commitment, hash budget or ideal family is required. -/
theorem pr_not_derived (profile : Profile) (A : HComp {b : TInput // b.Small}) :
    Pr (hrun (kexperiment A (tVerify nodeTable profile 17)))
      (fun o => o.2.2 = true ∧ ¬ ∀ i,
        Derivable (programs.rule i) (programs.maxChildren i) o.1.1.publicInput) = 0 := by
  apply le_antisymm
  · refine le_trans (pr_le_of_hpotential (fun _ => 0) (fun _ => le_rfl) rfl 0 0 le_rfl
      (by intros; rw [ex_const, add_zero]) _ _ ?_) (by simp)
    intro o E h bad
    unfold kexperiment at h
    obtain ⟨⟨b, log⟩, E₁, ha, hv⟩ := (hruns_bind _ _ _ _ _).mp h
    obtain ⟨ok, E₂, ht, hr⟩ := (hruns_bind _ _ _ _ _).mp hv
    obtain ⟨rfl, rfl⟩ := (hruns_pure _ _ _ _).mp hr
    obtain ⟨hok, hd⟩ := bad
    simp only at hok hd ht
    subst ok
    have len := (terminal_size nodeTable profile 17 nodeCW (fun _ _ _ h => by
      obtain ⟨e, he, rfl⟩ := nodeTable_mem h
      exact of_decide_eq_true (List.all_eq_true.mp nodeEntries_cost e he))
      b (hruns_digest _ ha (by simp)) ht).2.2
    exact False.elim (hd fun i => (derivable_iff i _).mpr len)
  · rw [pr_eq_ex]
    exact ex_nonneg _ fun _ => by split <;> norm_num

end ZkGuest.Fixture
