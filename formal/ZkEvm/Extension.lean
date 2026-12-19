module

public import ZkEvm.ExtensionThree
public import ZkEvm.ObservationBytes

@[expose] public section

/-!
# The optimized Yul reader for extension elements

The proof checks both elements of each pair and the optional final element,
then uses the combined lane and padding check. Only the unpadded bytes enter
the transcript. The calldata copy also enforces a bound on the count, so the
specification imposes no size restriction on the requested array.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m m' : Machine}
  {st off len n ending : Word} {s : KState} {l : List Word} {Q : List Word → Machine → Prop}

def extensionAbsorbCode := fun_readExtension_b.body.drop 28

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem extensionAbsorbCode_spec (henv : env.self.funs = funs)
    (h5 : (n * 5#256).toNat = 5 * n.toNat)
    (hp : n.toNat ≤ 2 ^ 32 → ExtensionPlan env.calldata m st off len n ending s)
    (hf : ExtensionFrame l m st off n ending)
    (ha : n.toNat ≤ 2 ^ 32 → ExtensionAccepted env.calldata m m' st off n s)
    (h : ExtensionPost env.calldata m st off len n s Q) :
    SExecs R env extensionAbsorbCode l m' (fun _ l' m'' => Q [l'.getD 4 0] m'') := by
  have hl := hf.length
  refine SExecs.ite (SEval1.pure1 (fun _ => rfl) (SEval1.var ?_))
  refine ⟨fun hnz => ?_, fun hz => ?_⟩
  · rw [hf.emptyAt, bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hnz
    refine SExecs.append (a := (yesAt fun_readExtension_b.body 28).take 3)
      (b := observeCalldataCode) ?_
    generalize hc : observeCalldataCode = ss
    yul_run
    yul_locals
    subst_vars
    rename_i hmul
    rw [hf.totalAt, hf.countAt] at hmul
    have h20 := extensionBytes h5 hmul
    by_cases hn : n.toNat ≤ 2 ^ 32
    · obtain ⟨flags, he, hv, hpad⟩ := ha hn
      have hptr := he.loadState (hp hn)
      refine observeCalldataCode_spec henv (src := extSource m st off) (n := n * 20#256)
        (by simp only [List.length_set]; exact hl)
        (by yul_locals; rw [hf.stateAt, hptr])
        (by yul_locals; exact hf.initialAt)
        (by yul_locals; exact congrArg (· * 20#256) hf.countAt) he.chal ?_
      intro l' m'' hkept hK hS
      rw [andThen_next]
      yul_run
      rw [hkept 7 (by decide), hkept 12 (by decide), hkept 4 (by decide)]
      yul_locals
      rw [hf.ptrAt, hf.endAt, hf.arrayAt]
      exact he.finish (hp hn) hv hpad (extFinal_absorbed hnz hK) hS h
    · refine observeCalldata_large henv ?_
      yul_locals
      rw [hf.countAt, h20]
      omega
  · rw [hf.emptyAt, bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
    have hn : n.toNat ≤ 2 ^ 32 := by rw [hz]; decide
    obtain ⟨flags, he, hv, hpad⟩ := ha hn
    yul_run
    rw [hf.ptrAt, hf.endAt, hf.arrayAt]
    refine he.finish (hp hn) hv hpad ?_ (Step.refl _ _) h
    rw [extFinal, ite_eq_left hz]
    exact he.chal

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- The full Yul function reads `n` extension elements, checks each coefficient
and the padding, allocates the packed array and implements `readEFs`. -/
theorem fun_readExtension_b_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st off len n : Word} {s : KState} {Q : List Word → Machine → Prop}
    (ht : TRel env.calldata m st off len s)
    (h : ∀ m' es s', runK (readEFs n.toNat) s = some (es, s') → es.length = n.toNat →
      TRel env.calldata m' st off len s' → TStep m m' st →
      Arr m' (m.load 64#256) (es.map packed) →
      Held m' (m.load st) (free m) (free m + 32 + 32 * n.toNat) → Q [m.load 64#256] m') :
    SCall R env fun_readExtension_b [st, off, len, n] m Q := by
  refine SCall.intro ?_
  simp only [fun_readExtension_b, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  rename_i hmul _ _ _
  have h5 := extensionCount hmul
  refine checked_add_spec fun hadd => ?_
  yul_run
  yul_vars
  subst_vars
  rename_i _ _ hle hheader
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at hle
  have hp : n.toNat ≤ 2 ^ 32 →
      ExtensionPlan env.calldata m st off len n (m.load (st + 32#256) + extSpan n) s := by
    intro hn
    refine ⟨ht, hcd, tooFar32 hheader, hn, ?_, hle⟩
    rw [← extSpan_size hn]
    exact hadd
  refine SExecs.append (a := pairReadCode) (b := fun_readExtension_b.body.drop 23) ?_
  refine pairReadCode_spec henv hp
    ⟨Nat.le_refl 31, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ?_ ?_
  · intro hn
    have hb := (hp hn).arrayBound
    have hv : (m.load 64#256 + n <<< 5).toNat = (m.load 64#256).toNat + 32 * n.toNat := by
      rw [BitVec.toNat_add, arrayDataBytes_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ExtensionProgress.init (hp hn) ?_
    rw [toNat_addLit (by omega), hv, free]
    omega
  intro l' m1 hf hi
  rw [andThen_next]
  refine SExecs.append (a := oddReadCode) (b := fun_readExtension_b.body.drop 24) ?_
  refine oddReadCode_spec henv hp hf hi ?_
  intro l'' m2 hf' hi'
  rw [andThen_next]
  refine SExecs.append (a := extensionValidationCode) (b := extensionAbsorbCode) ?_
  refine extensionValidationCode_spec henv hp hf' hi' ?_
  intro l''' hf'' ha
  rw [andThen_next]
  exact extensionAbsorbCode_spec henv h5 hp hf'' ha h

end ZkEvm
