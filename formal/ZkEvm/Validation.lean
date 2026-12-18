module

public import ZkEvm.Dense

@[expose] public section

/-! Shape checks for statement arrays, including the default allocation at each lookup. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

theorem Stat.kept {m' : Machine} {p : Word} {d : StD} (st : Stat m p d)
    (hf : free m ≤ free m') (fit : free m' < 2 ^ 64)
    (hk : ∀ i, i < free m → ¬ (64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) : Stat m' p d := by
  obtain ⟨a, b, c, s, v, e, ⟨pa, pb⟩, hp, hs, hv⟩ := st
  have e32 := toNat_addLit (a := p) (k := 32) (by omega)
  have e64 := toNat_addLit (a := p) (k := 64) (by omega)
  have e96 := toNat_addLit (a := p) (k := 96) (by omega)
  have e128 := toNat_addLit (a := p) (k := 128) (by omega)
  have same : ∀ q : Word, p.toNat ≤ q.toNat → q.toNat + 32 ≤ p.toNat + 160 →
      m'.load q = m.load q := fun _ _ _ => load_kept fun i h1 h2 => hk i (by omega) (by omega)
  refine ⟨(same _ (by omega) (by omega)).trans a, (same _ (by omega) (by omega)).trans b,
    arr_kept c hp.1 hp.2 hk, ?_, ?_, (same _ (by omega) (by omega)).trans e, ⟨pa, by omega⟩,
    ⟨hp.1, hp.2.trans hf⟩, ?_, ?_⟩
  all_goals rw [same _ (by omega) (by omega)]
  · exact arr_kept s hs.1 hs.2 hk
  · exact arr_kept v hv.1 hv.2 hk
  · exact ⟨hs.1, hs.2.trans hf⟩
  · exact ⟨hv.1, hv.2.trans hf⟩

/-- Reading a statement in this Yul version also allocates an unused default object. -/
theorem fun_statementAt_spec (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {p : Word} {ps : List Word} {i : ℕ} (hi : i < ps.length)
    (hp : 96 ≤ p.toNat ∧ p.toNat + 32 + 32 * ps.length ≤ free m) (arr : Arr m p ps)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', free m' = free m + 160 → free m' < 2 ^ 64 →
      (∀ j, j < free m → ¬ (64 ≤ j ∧ j < 96) → m'.byte j = m.byte j) →
      Q [ps.getD i 0] m') :
    SCall R env fun_statementAt [p, BitVec.ofNat 256 i] m Q := by
  refine SCall.intro ?_
  simp only [fun_statementAt, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  refine allocate_Statement_spec henv hf fun m' _ _ _ _ _ hfr fit kept => ?_
  rw [one_one]
  yul_run
  yul_vars
  rename_i x _ hx
  subst hx
  rw [(arr_kept arr hp.1 hp.2 kept).2.2 i hi]
  exact h _ hfr fit kept

/-- A flag that is zero. -/
theorem zero_eq_bool {b : Bool} : (0 : Word) = Evm.bool b ↔ b = false := by
  rw [eq_comm]
  exact bool_eq_zero

/-- What `validInitialStatements` asks of a statement. -/
def StD.Valid (d : StD) (nv : Word) : Prop :=
  d.n = nv ∧ d.pts.length ≤ nv.toNat ∧ d.vals ≠ [] ∧
    d.sels.length = d.vals.length ∧ nv.toNat - d.pts.length < 256 ∧
    ∀ s ∈ d.sels, s.toNat < 2 ^ (nv.toNat - d.pts.length)

set_option maxHeartbeats 2000000 in
/-- `validInitialStatements`: it gives a nonzero word only if there is a statement and each has
the given number of variables, a point no longer than that, a value, as many selectors as values,
and selectors that fit the variables its point leaves. -/
theorem fun_validInitialStatements_spec (henv : env.self.funs = funs) {sts nv : Word}
    (hf : 128 ≤ free m) (fit : free m < 2 ^ 64)
    {ps : List Word} {ds : List StD} {Q : List Word → Machine → Prop}
    (hA : Arr m sts ps) (hS : List.Forall₂ (Stat m) ps ds)
    (hs : 96 ≤ sts.toNat ∧ sts.toNat + 32 + 32 * ps.length ≤ free m)
    (h : ∀ b m', (b ≠ 0 → ds ≠ [] ∧ (∀ d ∈ ds, d.Valid nv) ∧
      free m' = free m + 160 * ps.length ∧ free m' < 2 ^ 64 ∧
      (∀ i, i < free m → ¬ (64 ≤ i ∧ i < 96) → m'.byte i = m.byte i)) → Q [b] m') :
    SCall R env fun_validInitialStatements [sts, nv] m Q := by
  have hlen := hS.length_eq
  have h0 : ∀ {m'}, Q [0#256] m' := fun {_} => h 0 _ fun hn => absurd rfl hn
  refine SCall.intro ?_
  simp only [fun_validInitialStatements, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  all_goals yul_vars
  · subst_vars
    exact h0
  rename_i w3 h3 _ hne
  subst h3
  rw [bool_eq_zero, decide_eq_false_iff_not] at hne
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (k : ℕ) (x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Word),
    l = [sts, nv, 0, BitVec.ofNat 256 k, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] ∧
    k ≤ ps.length ∧ (∀ d ∈ ds.take k, d.Valid nv) ∧ free m' = free m + 160 * k ∧
    free m' < 2 ^ 64 ∧ (∀ i, i < free m → ¬ (64 ≤ i ∧ i < 96) → m'.byte i = m.byte i)) ?_ ?_
  · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, rfl, Nat.zero_le _, fun d hd => by simp at hd,
      rfl, fit, fun _ _ _ => rfl⟩
  rintro l m₀ ⟨k, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, rfl, hk, hv, hfr, top, held⟩
  have arr := arr_kept hA hs.1 hs.2 held
  have hl := arr.1
  yul_run using henv
  all_goals yul_vars
  · rename_i hc _ _
    exact absurd hc (by decide)
  · rename_i w hw _ hbr
    subst hw
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not,
      BitVec.lt_def, hl, ofNat_toNat_lt (by omega)] at hbr
    have hke : k = ps.length := by omega
    subst hke
    refine h _ _ fun _ => ⟨fun hd => hne (BitVec.eq_of_toNat_eq ?_), ?_, hfr, top, held⟩
    · rw [hA.1, hlen, hd]
      rfl
    · rw [hlen, List.take_length] at hv
      exact hv
  rename_i _ hlt
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def, hl, ofNat_toNat_lt (by omega)] at hlt
  have hkd : k < ds.length := by omega
  obtain ⟨d, hd⟩ : ∃ d, ds[k] = d := ⟨_, rfl⟩
  have hSt : Stat m (ps.getD k 0) d := by
    rw [← hd, List.getD_eq_getElem _ _ hlt]
    exact hS.get hlt hkd
  have htk : ds.take (k + 1) = ds.take k ++ [d] := by
    rw [← hd]
    exact List.take_succ_eq_append_getElem hkd
  clear hd
  refine fun_statementAt_spec henv (by omega) hlt (by omega) arr fun m1 inc bound kept => ?_
  have next : free m1 = free m + 160 * (k + 1) := by omega
  have rest : ∀ i, i < free m → ¬ (64 ≤ i ∧ i < 96) → m1.byte i = m.byte i :=
    fun i hi hn => (kept i (by omega) hn).trans (held i hi hn)
  obtain ⟨s1, s2, s3, s4, s5, _, _, _, _, _⟩ := hSt.kept (by omega) bound rest
  rw [one_one]
  intro w4 h4
  subst h4
  yul_run using henv
  all_goals yul_vars
  all_goals subst_vars
  any_goals (with_reducible exact h0)
  all_goals rename_i x2 x1 x0 a0 hlt256 _
  all_goals simp only [bool_eq_zero, bool_ne_zero, zero_eq_bool, decide_eq_true_iff,
    decide_eq_false_iff_not, not_not, not_true_eq_false] at x2 x1 x0 a0
  all_goals try first
    | (with_reducible exact absurd x0 a0)
    | (with_reducible exact absurd x1 x0)
    | (with_reducible exact absurd x1 x2)
  rw [s2] at x1 ⊢
  have hpl := s3.1
  have hsl := s4.1
  have hvl := s5.1
  have f1 : d.n = nv := by rw [← s1]; exact x2
  have f2 : d.pts.length ≤ nv.toNat := by
    rw [BitVec.lt_def, hpl] at x1
    omega
  have f3 : d.vals ≠ [] := fun hd => x0 (BitVec.eq_of_toNat_eq (by rw [hvl, hd]; rfl))
  have f4 : d.sels.length = d.vals.length := by rw [← hsl, ← hvl, a0]
  rw [s2] at hlt256
  generalize eq : nv - m1.load d.pP = w10 at hlt256 ⊢
  have t10 : w10.toNat = nv.toNat - d.pts.length := by
    rw [← eq, BitVec.toNat_sub, hpl]
    have := nv.isLt
    omega
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def, show (256#256 : Word).toNat = 256 from rfl] at hlt256
  have hN : (1#256 <<< w10.toNat : Word).toNat = 2 ^ (nv.toNat - d.pts.length) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
      Nat.one_mul, t10]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  generalize Evm.bool (decide (m1.load (ps.getD k 0) = nv)) = y5
  generalize Evm.bool (decide (nv < m1.load d.pP)) = y6
  generalize Evm.bool (decide (m1.load (m1.load (ps.getD k 0 + 96#256)) = 0)) = y7
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ j : ℕ,
    l = [sts, nv, 0, BitVec.ofNat 256 k, ps.getD k 0, y5, y6, y7, 0,
      m1.load (m1.load (ps.getD k 0 + 64#256)), w10, 1#256 <<< w10.toNat,
      m1.load (ps.getD k 0 + 64#256), BitVec.ofNat 256 j, m1.load (m1.load (ps.getD k 0 + 64#256))] ∧
    j ≤ d.sels.length ∧ (∀ s ∈ d.sels.take j, s.toNat < 2 ^ (nv.toNat - d.pts.length)) ∧
    m' = m1) ?_ ?_
  · exact ⟨0, rfl, Nat.zero_le _, fun s hs => by simp at hs, rfl⟩
  rintro l m2 ⟨j, rfl, hj, hsv, rfl⟩
  have hsb := s4.2.1
  yul_run
  all_goals yul_vars
  · rename_i wk hbr hwk
    subst hwk
    rw [← BitVec.ofNat_add]
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hsl, ofNat_toNat_lt (by omega)] at hbr
    have hje : j = d.sels.length := by omega
    subst hje
    rw [List.take_length] at hsv
    refine fun _ => ⟨k + 1, _, _, _, _, _, _, _, _, _, _, _, rfl, by omega,
      fun d' hd' => ?_, next, bound, rest⟩
    rw [htk, List.mem_append, List.mem_singleton] at hd'
    rcases hd' with hd' | rfl
    · exact hv d' hd'
    · exact ⟨f1, f2, f3, f4, by omega, hsv⟩
  · rename_i w hw _ _ _
    subst hw
    exact h0
  · rename_i wj hlt2 _ hok hwj
    subst hwj
    rw [← BitVec.ofNat_add]
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hsl, ofNat_toNat_lt (by omega)] at hlt2
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def, hN, s4.2.2 j hlt2, List.getD_eq_getElem _ _ hlt2] at hok
    refine fun _ => ⟨j + 1, rfl, by omega, fun s hs => ?_, trivial⟩
    rw [List.take_succ_eq_append_getElem hlt2, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact hsv s hs
    · exact hok

end ZkEvm
