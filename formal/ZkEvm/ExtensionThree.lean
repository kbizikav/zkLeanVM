module

public import ZkEvm.ExtensionLoop

@[expose] public section

/-!
# The specialization reading three extension elements

The optimized function decodes the first two elements in a loop, then checks
the third element together with the preceding pair and one word of padding.
The count, copy length, and destination bounds are constants in this version.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

structure ExtensionThreeFrame (l : List Word) (m : Machine) (st off ending : Word) : Prop where
  length : 23 ≤ l.length
  stateAt : l.getD 0 0 = st
  arrayAt : l.getD 3 0 = m.load 64#256
  ptrAt : l.getD 4 0 = st + 32#256
  endAt : l.getD 6 0 = ending
  pairEndAt : l.getD 8 0 = m.load 64#256 + 96#256
  initialAt : l.getD 10 0 = extSource m st off

macro "extension_three_frame " hf:ident : tactic => `(tactic| (
  obtain ⟨hl, hst, harray, hptr, hend, hlast, hsrc⟩ := $hf
  constructor <;> simp (disch := first | decide | omega) only
    [getD_set_ne, List.length_set, hst, harray, hptr, hend, hlast, hsrc]
    <;> assumption))

variable {R : Array UInt8 → Prop} {env : Env} {m m' : Machine} {st off len ending : Word}
  {s : KState} {l : List Word} {Q : Flow → List Word → Machine → Prop}

def pairThreeCode := (fun_readExtension_84890.body.drop 14).take 1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem pairThreeCode_spec (henv : env.self.funs = funs)
    (hp : ExtensionPlan env.calldata m st off len 3#256 ending s)
    (hf : ExtensionThreeFrame l m st off ending)
    (hsrc : l.getD 9 0 = extSource m st off) (hdst : l.getD 12 0 = m.load 64#256 + 32#256)
    (h0 : ExtensionProgress env.calldata m m' st off 3#256 s 0 (l.getD 11 0))
    (h : ∀ l' m1, ExtensionThreeFrame l' m st off ending →
      (l'.getD 9 0).toNat = (extSource m st off).toNat + 40 →
      (l'.getD 12 0).toNat = (m.load 64#256).toNat + 96 →
      ExtensionProgress env.calldata m m1 st off 3#256 s 2 (l'.getD 11 0) →
      Q .next l' m1) : SExecs R env pairThreeCode l m' Q := by
  have hthree : (3#256 : Word).toNat = 3 := rfl
  have hb := hp.arrayBound
  have hc := hp.endBound
  have hend : (m.load 64#256 + 96#256).toNat = (m.load 64#256).toNat + 96 :=
    toNat_addLit (by omega)
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m1 =>
    ExtensionThreeFrame l' m st off ending ∧ ∃ k : Nat,
      k ≤ 2 ∧ k % 2 = 0 ∧
      (l'.getD 9 0).toNat = (extSource m st off).toNat + 20 * k ∧
      (l'.getD 12 0).toNat = (m.load 64#256).toNat + 32 + 32 * k ∧
      ExtensionProgress env.calldata m m1 st off 3#256 s k (l'.getD 11 0)) ?_ ?_
  · refine ⟨hf, 0, Nat.zero_le _, rfl, ?_, ?_, h0⟩
    · rw [hsrc]; rfl
    · rw [hdst, toNat_addLit (by omega)]
  rintro p m1 ⟨hf', k, hk, hk2, hs, hd, he⟩
  have hl := hf'.length
  yul_run using henv
  · rename_i hz
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hd, hf'.pairEndAt, hend] at hz
    have heq : k = 2 := by omega
    subst k
    exact h _ _ hf' hs (by omega) he
  · rename_i hlt
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hd, hf'.pairEndAt, hend] at hlt
    refine usr_decode_spec ?_
    yul_run using henv
    refine usr_decode_spec ?_
    yul_run
    yul_locals
    subst_vars
    refine fun _ => ⟨?_, k + 2, by omega, by omega, ?_, ?_, he.storePair hp (by omega) hs hd⟩
    · extension_three_frame hf'
    · rw [toNat_addLit (by omega)]; omega
    · rw [toNat_addLit (by omega)]; omega

def thirdReadCode := (fun_readExtension_84890.body.drop 15).take 6

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem thirdReadCode_spec (henv : env.self.funs = funs)
    (hp : ExtensionPlan env.calldata m st off len 3#256 ending s)
    (hf : ExtensionThreeFrame l m st off ending)
    (hs : (l.getD 9 0).toNat = (extSource m st off).toNat + 40)
    (hd : (l.getD 12 0).toNat = (m.load 64#256).toNat + 96)
    (he : ExtensionProgress env.calldata m m' st off 3#256 s 2 (l.getD 11 0))
    (h : ∀ l' m1, ExtensionThreeFrame l' m st off ending →
      ExtensionAccepted env.calldata m m1 st off 3#256 s →
      Q .next l' m1) : SExecs R env thirdReadCode l m' Q := by
  have hl := hf.length
  have hc : (extSource m st off).toNat + 64 < 2 ^ 256 := hp.endBound
  have hcur : (l.getD 9 0 + 20#256).toNat = (extSource m st off).toNat + 60 := by
    rw [toNat_addLit (by omega)]
    omega
  have hbytes : (l.getD 10 0 - l.getD 9 0 + 44#256).toNat = 4 := by
    rw [hf.initialAt, BitVec.toNat_add, BitVec.toNat_sub, hs, show (44#256).toNat = 44 from rfl]
    omega
  have he' := he.store hp (by decide) hs (dst := l.getD 12 0) (by omega)
  yul_run using henv
  refine usr_decode_spec ?_
  yul_run
  all_goals try reject_extensions henv
  all_goals
    yul_locals
    subst_vars
  case refine_1.refine_2 =>
    rename_i _ hb
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not] at hb
    obtain ⟨hv, hpad⟩ := BitVec.or_eq_zero_iff.mp hb
    refine h _ _ (by extension_three_frame hf) ⟨_, he', hv, ?_⟩
    exact extPadding.valid (n := 3#256) hcur hbytes hpad
  · have hz : l.getD 10 0 - l.getD 9 0 + 44#256 = 0 := by assumption
    rw [hz] at hbytes
    contradiction

def threeAbsorbCode := fun_readExtension_84890.body.drop 21

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem threeAbsorbCode_spec {Q : List Word → Machine → Prop} (henv : env.self.funs = funs)
    (hp : ExtensionPlan env.calldata m st off len 3#256 ending s)
    (hf : ExtensionThreeFrame l m st off ending)
    (ha : ExtensionAccepted env.calldata m m' st off 3#256 s)
    (h : ExtensionPost env.calldata m st off len 3#256 s Q) :
    SExecs R env threeAbsorbCode l m' (fun _ l' m'' => Q [l'.getD 3 0] m'') := by
  have hl := hf.length
  obtain ⟨flags, he, hv, hpad⟩ := ha
  have hptr := he.loadState hp
  yul_run using henv
  all_goals
    yul_locals
  case' refine_2.refine_1 => rename_i h18 _ _ _ _ _ h19 _ h20 h21 had _ h22 _ _
  case' refine_2.refine_2 => rename_i h18 _ _ _ _ _ h19 _ h20 h21 had _ h22 _ hcap tcp _ _
  all_goals
    rw [hf.stateAt, hptr] at h18
    subst h22
    subst h21
    subst h20
    subst h19
    subst h18
    have hadd := toNat_add_of_noOverflow had
  case refine_2.refine_1 =>
    refine fun_ensureCapacity_b_spec (he.chal.chal.setLeft 0#256).1 fun m2 hG => ?_
    yul_run
    yul_locals
    rename_i _ h22 tcp _ _
    subst h22
    rw [hf.arrayAt, hf.ptrAt, hf.endAt, hf.initialAt]
    obtain ⟨hK, hS⟩ := absorb_bytes (n := 60#256)
      (readBytes env.calldata (extSource m st off).toNat 60) he.chal
      (readBytes_length _ _ _) hadd hG tcp
    exact he.finish hp hv hpad (extFinal_absorbed (by decide) hK) hS h
  · rw [hf.arrayAt, hf.ptrAt, hf.endAt, hf.initialAt]
    obtain ⟨hK, hS⟩ := absorb_bytes (n := 60#256)
      (readBytes env.calldata (extSource m st off).toNat 60) he.chal
      (readBytes_length _ _ _) hadd (fun _ => Grown.refl (he.chal.chal.setLeft 0#256).1 hcap) tcp
    exact he.finish hp hv hpad (extFinal_absorbed (by decide) hK) hS h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- The deployed specialization implements the same `readEFs` postcondition
for three values, including the four zero padding bytes. -/
theorem fun_readExtension_84890_spec (henv : env.self.funs = funs)
    (hcd : env.calldata.size < 2 ^ 256)
    {st off len : Word} {s : KState} {Q : List Word → Machine → Prop}
    (ht : TRel env.calldata m st off len s)
    (h : ∀ m' es s', runK (readEFs 3) s = some (es, s') → es.length = 3 →
      TRel env.calldata m' st off len s' → TStep m m' st →
      Arr m' (m.load 64#256) (es.map packed) →
      Held m' (m.load st) (free m) (free m + 32 + 32 * 3) → Q [m.load 64#256] m') :
    SCall R env fun_readExtension_84890 [st, off, len] m Q := by
  refine SCall.intro ?_
  simp only [fun_readExtension_84890, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  have had : Evm.bool (decide (m.load (st + 32#256) + 64#256 < m.load (st + 32#256))) = 0 :=
    by with_reducible assumption
  have hle : Evm.bool (decide (len < m.load (st + 32#256) + 64#256)) = 0 :=
    by with_reducible assumption
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at hle
  have hb := tooFar32 (p := m.load 64#256) (by with_reducible assumption)
  have hp : ExtensionPlan env.calldata m st off len 3#256 (m.load (st + 32#256) + 64#256) s :=
    ⟨ht, hcd, hb, by decide, toNat_add_of_noOverflow had, hle⟩
  refine SExecs.append (a := pairThreeCode) (b := fun_readExtension_84890.body.drop 15) ?_
  refine pairThreeCode_spec henv hp ⟨Nat.le_refl 23, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ?_ ?_
  · refine ExtensionProgress.init hp ?_
    change (m.load 64#256 + 128#256).toNat = (m.load 64#256).toNat + 32 + 32 * 3
    rw [toNat_addLit (by omega)]
  intro l' m1 hf hs hd he
  rw [andThen_next]
  refine SExecs.append (a := thirdReadCode) (b := threeAbsorbCode) ?_
  refine thirdReadCode_spec henv hp hf hs hd he ?_
  intro l'' m2 hf' ha
  rw [andThen_next]
  exact threeAbsorbCode_spec henv hp hf' ha h

end ZkEvm
