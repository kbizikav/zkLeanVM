module

public import ZkEvm.ObservationArray
public import ZkEvm.Util

@[expose] public section

/-!
# Absorbing field elements

The digest reader checks all eight lanes before appending one word. The dynamic
array reader appends full words followed by a masked partial word. A nonempty
observation invalidates any remaining digest bytes, while an empty one returns
before changing the challenger.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The Lean verifier's `absorb` of elements, one at least. -/
theorem runK_absorb {xs : List F} (h : xs ≠ []) (s : KState) :
    runK (absorb xs) s =
      some ((), { s with input := s.input ++ xs.flatMap leBytes, remaining := 0 }) := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => rfl

set_option maxHeartbeats 500000 in
theorem appendDigest_spec (henv : env.self.funs = funs) {ch d acc bad last : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hr : KRel m ch s)
    (finish : ∀ m', KRel m' ch { s with
        input := s.input ++ bytesOfWord (bswapLanes acc), remaining := 0 } →
      Step m m' ch → Q [] m') :
    SExecs R env (fun_observeBases8.body.drop 7)
      [ch, d, acc, bad, 256#256, last, acc >>> 8, acc <<< 8, 0, 0, 0, 0, 0, 0, 0] m
      (fun _ _ m' => Q [] m') := by
  yul_append8 henv hr (bswapLanes acc) finish

theorem digestOffset {j : Nat} :
    BitVec.ofNat 256 j <<< 5 = BitVec.ofNat 256 (32 * j) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 256 j * BitVec.ofNat 256 32 = _
  rw [Nat.mul_comm, BitVec.ofNat_mul]

/-- Every word of the digest is checked and read before any write. -/
theorem fun_observeBases8_spec (henv : env.self.funs = funs) {ch d : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hr : KRel m ch s)
    (h : ∀ m' (xs : List F), xs.length = 8 →
      (∀ j, j < 8 → m.load (d + BitVec.ofNat 256 j <<< 5) = BitVec.ofNat 256 (xs.getD j 0).val) →
      KRel m' ch { s with input := s.input ++ xs.flatMap leBytes, remaining := 0 } →
      Step m m' ch → Q [] m') :
    SCall R env fun_observeBases8 [ch, d] m Q := by
  refine SCall.intro ?_
  simp only [fun_observeBases8, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append, List.map_nil]
  refine SExecs.append (a := fun_observeBases8.body.take 7)
    (b := fun_observeBases8.body.drop 7) ?_
  yul_run
  yul_vars
  subst_vars
  generalize hsuffix : fun_observeBases8.body.drop 7 = ss
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => m' = m ∧ ∃ j acc bad last,
      l = [ch, d, acc, bad, BitVec.ofNat 256 (32 * j), last, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      j ≤ 8 ∧ Collected m d 0#256 j acc bad)
    ⟨rfl, 0, _, _, _, rfl, by decide, Collected.empty _ _ _⟩ ?_
  rintro l m' ⟨rfl, j, acc, bad, last, rfl, hj, hc⟩
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  all_goals
    have h256 : (256#256 : Word).toNat = 256 := rfl
    have h32 := toNat_ofNat_small (show 32 * j ≤ 2 ^ 32 from by omega)
  · rename_i hz hb
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, h32, h256] at hz
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not] at hb
    have hj8 : j = 8 := by omega
    subst j
    obtain ⟨-, xs, hx, hv, he⟩ := hc.valid hb
    refine appendDigest_spec (Q := Q) henv hr fun m'' hK hS => ?_
    rw [word_eq_ofNat hv, observedWord_full hx] at hK
    refine h _ xs hx (fun k hk => ?_) hK hS
    rw [digestOffset]
    exact he k hk
  · rename_i hlt _
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, h32, h256] at hlt
    refine fun _ => ⟨trivial, j + 1, _, _, m'.load (d + BitVec.ofNat 256 (32 * j)), ?_, by omega, hc.push (by omega) rfl⟩
    rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    rfl

/-- `observe`: the elements of an array in memory, each in range, absorbed; none for an empty
array. -/
theorem fun_observe_spec (henv : env.self.funs = funs) {st arr : Word} {s : KState}
    {ws : List Word} {Q : List Word → Machine → Prop}
    (hr : KRel m (m.load st) s)
    (ha : Arr m arr ws) (hah : Held m (m.load st) arr.toNat (arr.toNat + 32 + 32 * ws.length))
    (h : ∀ m' (xs : List F), ws = xs.map (fun x => BitVec.ofNat 256 x.val) → ∀ s',
      runK (absorb xs) s = some ((), s') → KRel m' (m.load st) s' → Step m m' (m.load st) →
      Q [] m') :
    SCall R env fun_observe [st, arr] m Q := by
  refine SCall.intro ?_
  simp only [fun_observe, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  all_goals yul_vars
  all_goals subst_vars
  · rename_i hz
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    have hws : ws = [] := List.length_eq_zero_iff.mp (by rw [← ha.1, hz]; rfl)
    subst hws
    exact h m [] rfl s rfl hr (Step.refl _ _)
  all_goals
    have hlen := hr.chal.len
    have htop := hr.chal.top
    have hab := ha.2.1
    have h4 : (m.load arr <<< 2).toNat = 4 * ws.length := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ha.1]; omega
    have hs : (m.load (m.load st + 32#256) + m.load arr <<< 2).toNat =
        s.input.length + 4 * ws.length := by
      rw [BitVec.toNat_add, h4, hlen, Nat.mod_eq_of_lt (by omega)]
  · rename_i hoverflow
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hs, hlen] at hoverflow
    omega
  · rename_i hn _ _ _
    rw [bool_eq_zero, decide_eq_false_iff_not] at hn
    refine checked_add_spec fun _ => ?_
    yul_run using henv
    yul_vars
    subst_vars
    refine fun_ensureCapacity_wide_spec hr.chal fun m0 hG => ?_
    have hg := hG (by rw [hs]; omega)
    have hp := ObservationPlan.grow hr ha hah hg hs
    refine observeAfterGrowth_spec (st := st) (Q := Q) henv hp ha.1 hlen hs ?_
    intro m' xs he hK hS
    have hne : xs ≠ [] := by
      intro hz
      apply hn
      apply BitVec.eq_of_toNat_eq
      rw [ha.1, he, hz]
      rfl
    exact h _ xs he _ (runK_absorb hne s) hK (hg.step.trans hS)

/-- A singleton observation absorbs exactly four bytes, with no padding. -/
theorem fun_observe_singleton_spec (henv : env.self.funs = funs) {st arr value : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hr : KRel m (m.load st) s)
    (ha : Arr m arr [value]) (hh : Held m (m.load st) arr.toNat (arr.toNat + 64))
    (h : ∀ m' (x : F), value = BitVec.ofNat 256 x.val →
      KRel m' (m.load st) { s with input := s.input ++ leBytes x, remaining := 0 } →
      Step m m' (m.load st) → Q [] m') :
    SCall R env fun_observe [st, arr] m Q := by
  refine fun_observe_spec henv hr ha (by simpa only [List.length_singleton, Nat.mul_one,
    Nat.add_assoc] using hh) fun m' xs he t hd hK hS => ?_
  rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp only [List.map_nil, List.map_cons, List.cons.injEq,
    List.cons_ne_nil, reduceCtorEq, and_false, and_true] at he
  rw [runK_absorb (List.cons_ne_nil _ _)] at hd
  simp only [Option.some.injEq, Prod.mk.injEq, true_and, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hd
  subst t
  exact h m' x he hK hS

end ZkEvm
