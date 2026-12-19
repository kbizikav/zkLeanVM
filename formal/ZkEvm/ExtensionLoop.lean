module

public import ZkEvm.ExtensionChecks
public import ZkEvm.ExtensionResult

@[expose] public section

/-!
# Decoding pairs and the odd tail

Only a successful nonempty copy proves the bound on the count. The loop keeps
the original count and source unconditionally, and proves the decoded-array
invariant under that bound. The reader discharges this condition after the loop.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

structure ExtensionFrame (l : List Word) (m : Machine) (st off n ending : Word) : Prop where
  length : 31 ≤ l.length
  stateAt : l.getD 0 0 = st
  offAt : l.getD 1 0 = off
  countAt : l.getD 3 0 = n
  arrayAt : l.getD 4 0 = m.load 64#256
  totalAt : l.getD 5 0 = n * 5#256
  emptyAt : l.getD 6 0 = Evm.bool (decide (n = 0))
  ptrAt : l.getD 7 0 = st + 32#256
  endAt : l.getD 12 0 = ending
  initialAt : l.getD 16 0 = extSource m st off
  pairEndAt : l.getD 19 0 = m.load 64#256 + (n <<< 5 &&& ~~~63#256) + 32#256

macro "extension_frame " hf:ident : tactic => `(tactic| (
  obtain ⟨hl, hst, hoff, hn, harray, htotal, hempty, hptr, hend, hsrc, hlast⟩ := $hf
  constructor <;> simp (disch := first | decide | omega) only
    [getD_set_ne, List.length_set, hst, hoff, hn, harray, htotal, hempty, hptr, hend, hsrc, hlast]
    <;> assumption))

variable {R : Array UInt8 → Prop} {env : Env} {m m' : Machine} {st off len n ending : Word}
  {s : KState} {l : List Word} {Q : Flow → List Word → Machine → Prop}

def pairReadCode := (fun_readExtension_b.body.drop 22).take 1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem pairReadCode_spec (henv : env.self.funs = funs)
    (hp : n.toNat ≤ 2 ^ 32 → ExtensionPlan env.calldata m st off len n ending s)
    (hf : ExtensionFrame l m st off n ending)
    (hsrc : l.getD 15 0 = extSource m st off) (hdst : l.getD 18 0 = m.load 64#256 + 32#256)
    (h0 : n.toNat ≤ 2 ^ 32 →
      ExtensionProgress env.calldata m m' st off n s 0 (l.getD 17 0))
    (h : ∀ l' m1, ExtensionFrame l' m st off n ending →
      (n.toNat ≤ 2 ^ 32 →
        (l'.getD 15 0).toNat = (extSource m st off).toNat + 20 * (n.toNat / 2 * 2) ∧
        (l'.getD 18 0).toNat = (m.load 64#256).toNat + 32 + 32 * (n.toNat / 2 * 2) ∧
        ExtensionProgress env.calldata m m1 st off n s (n.toNat / 2 * 2) (l'.getD 17 0)) →
      Q .next l' m1) : SExecs R env pairReadCode l m' Q := by
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m1 =>
    ExtensionFrame l' m st off n ending ∧ (n.toNat ≤ 2 ^ 32 → ∃ k : Nat,
      k ≤ n.toNat / 2 * 2 ∧ k % 2 = 0 ∧
      (l'.getD 15 0).toNat = (extSource m st off).toNat + 20 * k ∧
      (l'.getD 18 0).toNat = (m.load 64#256).toNat + 32 + 32 * k ∧
      ExtensionProgress env.calldata m m1 st off n s k (l'.getD 17 0))) ?_ ?_
  · refine ⟨hf, fun hn => ⟨0, Nat.zero_le _, rfl, ?_, ?_, h0 hn⟩⟩
    · rw [hsrc]; rfl
    · have hb := (hp hn).arrayBound
      rw [hdst, toNat_addLit (by omega)]
  rintro p m1 ⟨hf', hi⟩
  have hl := hf'.length
  yul_run using henv
  · rename_i hz
    refine h _ _ hf' fun hn => ?_
    obtain ⟨k, hk, hk2, hs, hd, he⟩ := hi hn
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hd, hf'.pairEndAt,
      (hp hn).pairEnd] at hz
    have heq : k = n.toNat / 2 * 2 := by omega
    subst k
    exact ⟨hs, hd, he⟩
  · refine usr_decode_spec ?_
    yul_run using henv
    refine usr_decode_spec ?_
    yul_run
    yul_locals
    subst_vars
    refine fun _ => ⟨?_, fun hn => ?_⟩
    · extension_frame hf'
    have hlt : Evm.bool (decide (p.getD 18 0 < p.getD 19 0)) ≠ 0 := by with_reducible assumption
    obtain ⟨k, hk, hk2, hs, hd, he⟩ := hi hn
    have plan := hp hn
    have hb := plan.arrayBound
    have hc := plan.endBound
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hd, hf'.pairEndAt, plan.pairEnd] at hlt
    refine ⟨k + 2, by omega, by omega, ?_, ?_, he.storePair plan (by omega) hs hd⟩
    · rw [toNat_addLit (by omega)]; omega
    · rw [toNat_addLit (by omega)]; omega

def oddReadCode := (fun_readExtension_b.body.drop 23).take 1

set_option maxRecDepth 4000 in
theorem oddReadCode_spec (henv : env.self.funs = funs)
    (hp : n.toNat ≤ 2 ^ 32 → ExtensionPlan env.calldata m st off len n ending s)
    (hf : ExtensionFrame l m st off n ending)
    (hi : n.toNat ≤ 2 ^ 32 →
      (l.getD 15 0).toNat = (extSource m st off).toNat + 20 * (n.toNat / 2 * 2) ∧
      (l.getD 18 0).toNat = (m.load 64#256).toNat + 32 + 32 * (n.toNat / 2 * 2) ∧
      ExtensionProgress env.calldata m m' st off n s (n.toNat / 2 * 2) (l.getD 17 0))
    (h : ∀ l' m1, ExtensionFrame l' m st off n ending →
      (n.toNat ≤ 2 ^ 32 →
        (l'.getD 15 0).toNat = (extSource m st off).toNat + 20 * n.toNat ∧
        ExtensionProgress env.calldata m m1 st off n s n.toNat (l'.getD 17 0)) →
      Q .next l' m1) : SExecs R env oddReadCode l m' Q := by
  have hl := hf.length
  have hodd : (l.getD 3 0 &&& 1#256).toNat = n.toNat % 2 := by
    rw [hf.countAt, BitVec.toNat_and, show (1#256).toNat = 1 from rfl, Nat.and_one_is_mod]
  yul_run using henv
  · rename_i hnz
    have hpar : n.toNat % 2 ≠ 0 := fun e => hnz (BitVec.eq_of_toNat_eq (hodd.trans e))
    refine usr_decode_spec ?_
    yul_run
    yul_locals
    subst_vars
    refine h _ _ ?_ fun hn => ?_
    · extension_frame hf
    yul_locals
    obtain ⟨hs, hd, he⟩ := hi hn
    have hb := (hp hn).endBound
    refine ⟨?_, ?_⟩
    · rw [toNat_addLit (by omega)]; omega
    have hstore := he.store (hp hn) (by omega) hs hd
    rw [show n.toNat / 2 * 2 + 1 = n.toNat by omega] at hstore
    exact hstore
  · rename_i hz
    rw [hz, show (0 : Word).toNat = 0 from rfl] at hodd
    refine h _ _ hf fun hn => ?_
    obtain ⟨hs, _, he⟩ := hi hn
    rw [show n.toNat / 2 * 2 = n.toNat by omega] at hs he
    exact ⟨hs, he⟩

def ExtensionAccepted (cd : Array UInt8) (m m' : Machine) (st off n : Word) (s : KState) : Prop :=
  ∃ flags, ExtensionProgress cd m m' st off n s n.toNat flags ∧ signBits flags = 0 ∧
    extPadding cd (extSource m st off).toNat n.toNat

theorem ExtensionPlan.padBytes {cd : Array UInt8} {cur : Word}
    (hp : ExtensionPlan cd m st off len n ending s)
    (hc : cur.toNat = (extSource m st off).toNat + 20 * n.toNat) :
    (off + ending - cur).toNat = 4 * ((5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat) := by
  have ha := hp.advanced
  have he := hp.endBound
  have hs := hp.source
  have hadd : (off + ending).toNat = off.toNat + ending.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  omega

def extensionValidationCode := (fun_readExtension_b.body.drop 24).take 4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem extensionValidationCode_spec (henv : env.self.funs = funs)
    (hp : n.toNat ≤ 2 ^ 32 → ExtensionPlan env.calldata m st off len n ending s)
    (hf : ExtensionFrame l m st off n ending)
    (hi : n.toNat ≤ 2 ^ 32 →
      (l.getD 15 0).toNat = (extSource m st off).toNat + 20 * n.toNat ∧
      ExtensionProgress env.calldata m m' st off n s n.toNat (l.getD 17 0))
    (h : ∀ l', ExtensionFrame l' m st off n ending →
      (n.toNat ≤ 2 ^ 32 → ExtensionAccepted env.calldata m m' st off n s) →
      Q .next l' m') : SExecs R env extensionValidationCode l m' Q := by
  have hl := hf.length
  yul_run
  all_goals try reject_extensions henv
  all_goals
    yul_locals
    subst_vars
  case' refine_1.refine_2 => rename_i hz hb
  case' refine_2.refine_2 => rename_i hb hz
  all_goals
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not] at hb
    refine h _ (by extension_frame hf) fun hn => ?_
    obtain ⟨hc, he⟩ := hi hn
    have hbytes := (hp hn).padBytes hc
    rw [← hf.offAt, ← hf.endAt] at hbytes
  case refine_1.refine_2 =>
    obtain ⟨hv, hpad⟩ := BitVec.or_eq_zero_iff.mp hb
    exact ⟨_, he, hv, extPadding.valid hc hbytes hpad⟩
  · exact ⟨_, he, hb, extPadding.none hbytes hz⟩

end ZkEvm
