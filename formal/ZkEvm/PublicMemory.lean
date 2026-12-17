module

public import ZkEvm.Coefficients

@[expose] public section

/-! The range checks for the five words are hoisted above the stores and the matching loop. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


private theorem five_fit {pos len : Word} (le : Evm.bool (decide (Evm.bool (decide (len < pos)) = 0)) ≠ 0)
    (last : Evm.bool (decide (Evm.bool (decide (Evm.bool (decide (len - pos < 5#256)) = 0)) = 0)) = 0) : pos.toNat + 5 ≤ len.toNat := by
  simp only [bool_ne_zero, bool_eq_zero, decide_eq_true_iff, decide_eq_false_iff_not,
    not_not] at le last
  rw [BitVec.lt_def] at le
  rw [BitVec.lt_def, BitVec.toNat_sub, show (5#256 : Word).toNat = 5 by rfl] at last
  omega

set_option maxHeartbeats 600000 in
theorem fun_appendExtension_spec (henv : env.self.funs = funs) {encoded pos value : Word}
    {ws : List Word} {Q : List Word → Machine → Prop} (hA : Arr m encoded ws)
    (h : ∀ e : EF, value = packed e → pos.toNat + 5 ≤ ws.length → ∀ m',
      Arr m' encoded (ws.take pos.toNat ++ (e.toList.map fun x => BitVec.ofNat 256 x.val) ++
        ws.drop (pos.toNat + 5)) →
      (∀ i, ¬(encoded.toNat + 32 + 32 * pos.toNat ≤ i ∧
        i < encoded.toNat + 32 + 32 * (pos.toNat + 5)) → m'.byte i = m.byte i) →
      Q [pos + 5#256] m') :
    SCall R env fun_appendExtension [encoded, pos, value] m Q := by
  refine SCall.intro ?_
  simp only [fun_appendExtension, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  refine fun_validatePacked_spec fun hval => ?_
  obtain ⟨e, rfl⟩ := validW_packed hval
  yul_run using henv
  all_goals yul_vars
  all_goals subst_vars
  all_goals try exact absurd (by assumption : Evm.bool (decide ((0 : Word) = 0)) = 0) (by decide)
  rename_i le check _ _ _ _ _
  have fit : pos.toNat + 5 ≤ ws.length := by
    rw [← hA.1]
    exact five_fit le check
  obtain ⟨arr, kept⟩ := hA.store5 (pos := pos) (packed e >>> 224)
    (packed e >>> 192 &&& 4294967295#256) (packed e >>> 160 &&& 4294967295#256)
    (packed e >>> 128 &&& 4294967295#256) (packed e >>> 96 &&& 4294967295#256) fit
  obtain ⟨e0, e1, e2, e3, e4⟩ := lanes_packed e
  rw [e0, e1, e2, e3, e4] at arr kept ⊢
  exact h e rfl fit _ arr kept

theorem fun_appendExtension_37076_spec {encoded pos : Word}
    {ws : List Word} {Q : List Word → Machine → Prop} (hA : Arr m encoded ws)
    (h : pos.toNat + 5 ≤ ws.length → ∀ m',
      Arr m' encoded (ws.take pos.toNat ++ List.replicate 5 0 ++ ws.drop (pos.toNat + 5)) →
      (∀ i, ¬(encoded.toNat + 32 + 32 * pos.toNat ≤ i ∧
        i < encoded.toNat + 32 + 32 * (pos.toNat + 5)) → m'.byte i = m.byte i) →
      Q [pos + 5#256] m') :
    SCall R env fun_appendExtension_37076 [encoded, pos] m Q := by
  refine SCall.intro ?_
  simp only [fun_appendExtension_37076, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  all_goals try exact absurd (by assumption : Evm.bool (decide ((0 : Word) = 0)) = 0) (by decide)
  rename_i le check _ _ _ _ _
  have fit : pos.toNat + 5 ≤ ws.length := by
    rw [← hA.1]
    exact five_fit le check
  obtain ⟨arr, kept⟩ := hA.store5 (pos := pos) 0#256 0#256 0#256 0#256 0#256 fit
  exact h fit _ arr kept

theorem fun_matchPublicMemoryExtension_spec {pm pos value : Word}
    {ws : List Word} {Q : List Word → Machine → Prop} (hA : Arr m pm ws)
    (h : pos.toNat + 5 ≤ ws.length →
      (∀ k, k < 5 → ws.getD (pos.toNat + k) 0 =
        value >>> (224 - 32 * k) &&& 4294967295#256) → Q [pos + 5#256] m) :
    SCall R env fun_matchPublicMemoryExtension [pm, pos, value] m Q := by
  refine SCall.intro ?_
  simp only [fun_matchPublicMemoryExtension, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  all_goals try exact absurd (by assumption : Evm.bool (decide ((0 : Word) = 0)) = 0) (by decide)
  rename_i le check
  have fit : pos.toNat + 5 ≤ ws.length := by
    rw [← hA.1]
    exact five_fit le check
  obtain ⟨hlen, hfit, hel⟩ := hA
  generalize Evm.bool (decide (Evm.bool (decide (m.load pm - pos < 5#256)) = 0)) = W5
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (i : ℕ) (x7 : Word),
    l = [pm, pos + BitVec.ofNat 256 i, value, 0, m.load pm, W5, BitVec.ofNat 256 i, x7] ∧
    i ≤ 5 ∧ (∀ k, k < i → ws.getD (pos.toNat + k) 0 =
      value >>> (224 - 32 * k) &&& 4294967295#256) ∧ m1 = m) ?_ ?_
  · exact ⟨0, 0, by rw [BitVec.add_zero], Nat.zero_le _,
      fun k hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  rintro l m1 ⟨i, x7, rfl, hi, hmatch, rfl⟩
  yul_run
  all_goals yul_vars
  · rename_i wo hx ho
    subst ho
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (5#256 : Word).toNat = 5 from rfl] at hx
    have hie : i = 5 := by omega
    subst hie
    exact h fit hmatch
  · rename_i w7 w1 wi hlt h7 h1 _ heq hwi
    subst w7 w1
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (5#256 : Word).toNat = 5 from rfl] at hlt
    rw [← BitVec.ofNat_add] at hwi
    subst hwi
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not]
      at heq
    have ts : (224#256 - BitVec.ofNat 256 i <<< 5 : Word).toNat = 224 - 32 * i := by
      interval_cases i <;> rfl
    have tp : (pos + BitVec.ofNat 256 i).toNat = pos.toNat + i := toNat_addLit (by omega)
    have ea : pm + (pos + BitVec.ofNat 256 i) <<< 5 + 32#256 =
        pm + BitVec.ofNat 256 (pos.toNat + i) <<< 5 + 32#256 := by
      rw [← tp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ea, hel (pos.toNat + i) (by omega), ts] at heq
    have e1 : pos + BitVec.ofNat 256 i + 1#256 = pos + BitVec.ofNat 256 (i + 1) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [e1]
    refine fun _ => ⟨i + 1, pos + BitVec.ofNat 256 i, rfl,
      by omega, fun k hk => ?_, trivial⟩
    by_cases e : k = i
    · subst e
      exact heq
    · exact hmatch k (by omega)

end ZkEvm
