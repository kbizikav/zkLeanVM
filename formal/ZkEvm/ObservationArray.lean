module

public import ZkEvm.ObservationMemory

@[expose] public section

/-!
# The two array observation loops

The unrolled loop reads full groups of eight, and the scalar loop reads the
remainder. The range flag is tested once after both loops. Each loop therefore
carries the input and memory correspondence conditional on a zero flag.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

structure ObservationFrame (l : List Word) (ch count size : Word) : Prop where
  length : 29 ≤ l.length
  countAt : l.getD 2 0 = count
  chAt : l.getD 3 0 = ch
  lenAt : l.getD 5 0 = ch + 32#256
  sizeAt : l.getD 11 0 = size
  shifted : l.getD 15 0 = count <<< 5

variable {R : Array UInt8 → Prop} {env : Env} {m0 m : Machine} {l : List Word}
  {Q : Flow → List Word → Machine → Prop} {ch arr count size : Word}
  {ws : List Word} {s : KState}

theorem countFull {n : Word} (hn : n.toNat < 2 ^ 64) :
    (n <<< 5 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639680#256).toNat =
      32 * (n.toNat / 8 * 8) := by
  rw [BitVec.toNat_and, arrayDataBytes_toNat hn,
    show (115792089237316195423570985008687907853269984665640564039457584007913129639680#256).toNat =
      2 ^ 256 - 256 by decide, and_split 8,
    show (2 ^ 256 - 256) % 2 ^ 8 = 0 from rfl, Nat.and_zero,
    show (2 ^ 256 - 256) / 2 ^ 8 = 2 ^ 248 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem countRemainder {n : Word} (hn : n.toNat < 2 ^ 64) :
    (n <<< 5 &&& 224#256).toNat = 32 * (n.toNat % 8) := by
  rw [BitVec.toNat_and, arrayDataBytes_toNat hn, show (224#256 : Word).toNat = 224 from rfl, and_split 5,
    show 224 % 2 ^ 5 = 0 from rfl, Nat.and_zero, show 224 / 2 ^ 5 = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem lowThree (n : Word) : (n &&& 7#256).toNat = n.toNat % 8 := by
  rw [BitVec.toNat_and, show (7#256 : Word).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The remaining slots refer to checked values produced before the loops. -/
macro "observation_frame " hf:ident : tactic => `(tactic| (
  obtain ⟨hl, hc, hch, hlen, hsize, hshift⟩ := $hf
  constructor <;>
    simp (disch := first | decide | omega) only
      [getD_set_self, getD_set_ne, List.length_set, hc, hch, hlen, hsize, hshift] <;> assumption))

def observeFullCode := (fun_observe.body.drop 16).take 1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem observeFullCode_spec (henv : env.self.funs = funs) (hp : ObservationPlan m0 ch arr s ws)
    (hf : ObservationFrame l ch count size)
    (hsrc : (l.getD 13 0).toNat = arr.toNat + 32)
    (hdst : (l.getD 14 0).toNat = observationStart m0 ch s)
    (hend : (l.getD 16 0).toNat = arr.toNat + 32 + 32 * (ws.length / 8 * 8))
    (h : ∀ l' m', ObservationFrame l' ch count size →
      (l'.getD 13 0).toNat = arr.toNat + 32 + 32 * (ws.length / 8 * 8) →
      (l'.getD 14 0).toNat = observationStart m0 ch s + 4 * (ws.length / 8 * 8) →
      (l'.getD 7 0 = 0 → Observed m0 m' ch s ws (ws.length / 8 * 8)) → Q .next l' m') :
    SExecs R env observeFullCode l m0 Q := by
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m' => ∃ k : Nat,
      ObservationFrame l' ch count size ∧ k ≤ ws.length / 8 * 8 ∧ k % 8 = 0 ∧
      (l'.getD 13 0).toNat = arr.toNat + 32 + 32 * k ∧
      (l'.getD 14 0).toNat = observationStart m0 ch s + 4 * k ∧
      (l'.getD 16 0).toNat = arr.toNat + 32 + 32 * (ws.length / 8 * 8) ∧
      (l'.getD 7 0 = 0 → Observed m0 m' ch s ws k))
    ⟨0, hf, Nat.zero_le _, rfl, hsrc, hdst, hend, fun _ => Observed.empty hp.rel _⟩ ?_
  rintro l' m' ⟨k, hf', hk, hk8, hsrc', hdst', hend', ho⟩
  have hl := hf'.length
  yul_run using henv
  · rename_i hz
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hend', hsrc'] at hz
    have heq : k = ws.length / 8 * 8 := by omega
    subst k
    exact h _ _ hf' hsrc' hdst' ho
  · yul_locals
    refine usr_bswapLanes_spec ?_
    yul_run
    yul_locals
    subst_vars
    have hlt : Evm.bool (decide (l'.getD 13 0 < l'.getD 16 0)) ≠ 0 := by with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hsrc', hend'] at hlt
    have ht : tooFar (l'.getD 14 0) 32 = false := by with_reducible assumption
    have hbound := hp.array.2.1
    have htop := tooFar32 ht
    refine fun _ => ⟨k + 8, ?_, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · observation_frame hf'
    · rw [toNat_addLit (by omega)]; omega
    · rw [toNat_addLit (by omega)]; omega
    · exact hend'
    · exact Observed.full hp (by omega) hsrc' hdst' ht ho


def observePartialCode := yesAt fun_observe.body 17

set_option maxRecDepth 4000 in
set_option maxHeartbeats 700000 in
theorem observePartialCode_spec (henv : env.self.funs = funs) (hp : ObservationPlan m0 ch arr s ws)
    (hf : ObservationFrame l ch count size) (hcount : count.toNat = ws.length)
    (hsrc : (l.getD 13 0).toNat = arr.toNat + 32 + 32 * (ws.length / 8 * 8))
    (hdst : (l.getD 14 0).toNat = observationStart m0 ch s + 4 * (ws.length / 8 * 8))
    (ho : l.getD 7 0 = 0 → Observed m0 m ch s ws (ws.length / 8 * 8))
    (h : ∀ l' m', ObservationFrame l' ch count size →
      (l'.getD 7 0 = 0 → Observed m0 m' ch s ws ws.length) → Q .next l' m') :
    SExecs R env observePartialCode l m Q := by
  have hl := hf.length
  have hab := hp.array.2.1
  have hbits : (l.getD 15 0 &&& 224#256).toNat = 32 * (ws.length % 8) := by
    rw [hf.shifted, countRemainder (by omega), hcount]
  yul_run
  yul_locals
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun p m' => m' = m ∧ ∃ i : Nat,
      ObservationFrame p ch count size ∧ i ≤ ws.length % 8 ∧
      p.getD 13 0 = l.getD 13 0 + BitVec.ofNat 256 (32 * i) ∧
      p.getD 14 0 = l.getD 14 0 ∧
      (p.getD 26 0).toNat = 32 * (ws.length % 8) ∧
      (p.getD 27 0).toNat = (l.getD 13 0).toNat + 32 * (ws.length % 8) ∧
      Collected m (l.getD 13 0) (l.getD 7 0) i (p.getD 25 0) (p.getD 7 0))
    ?_ ?_
  · refine ⟨rfl, 0, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
    · observation_frame hf
    all_goals yul_locals
    · rw [show BitVec.ofNat 256 (32 * 0) = 0#256 from rfl, BitVec.add_zero]
    · exact hbits
    · rw [BitVec.toNat_add, hbits, Nat.mod_eq_of_lt (by omega)]
    · exact Collected.empty _ _ _
  rintro p m' ⟨rfl, i, hf', hi, hptr, hdst', hbits', hend, hc⟩
  have hl' := hf'.length
  have hp' : (p.getD 13 0).toNat = (l.getD 13 0).toNat + 32 * i := by
    rw [hptr, toNat_addLit (by omega)]
  yul_run using henv
  · refine usr_bswapLanes_spec ?_
    yul_run
    rename_i hz _ ht
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hp', hend] at hz
    have heq : i = ws.length % 8 := by omega
    subst i
    have hd : (p.getD 14 0).toNat = observationStart m0 ch s + 4 * (ws.length / 8 * 8) := by
      rw [hdst', hdst]
    exact h _ _ hf' (Observed.tail hp (by omega) hsrc hd ht ho hc (by omega) hbits')
  · yul_locals
    subst_vars
    rename_i hlt _
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hp', hend] at hlt
    refine fun _ => ⟨trivial, i + 1, ?_, by omega, ?_, hdst', hbits', hend, ?_⟩
    · observation_frame hf'
    · rw [hptr, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
    · exact hc.push (w := m'.load (p.getD 13 0)) (by omega) (by rw [hptr])

/-- Store the length and reset the digest cursor only after the range check. -/
theorem observeCommit_spec (hp : ObservationPlan m0 ch arr s ws)
    (hf : ObservationFrame l ch count size) (hs : size.toNat = s.input.length + 4 * ws.length)
    (ho : l.getD 7 0 = 0 → Observed m0 m ch s ws ws.length)
    {Q : List Word → Machine → Prop}
    (h : ∀ m' (xs : List F), ws = xs.map fieldWord →
      KRel m' ch { s with input := s.input ++ xs.flatMap leBytes, remaining := 0 } →
      Step m0 m' ch → Q [] m') :
    SExecs R env (fun_observe.body.drop 18) l m (fun _ _ m' => Q [] m') := by
  yul_run
  rename_i hb _ _
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not] at hb
  rw [hf.chAt, hf.lenAt, hf.sizeAt]
  obtain ⟨xs, he, hK, hS⟩ := (ho hb).finish hp hs
  exact h _ _ he hK hS

theorem observeRemainder_spec (henv : env.self.funs = funs) (hp : ObservationPlan m0 ch arr s ws)
    (hf : ObservationFrame l ch count size) (hcount : count.toNat = ws.length)
    (hs : size.toNat = s.input.length + 4 * ws.length)
    (hsrc : (l.getD 13 0).toNat = arr.toNat + 32 + 32 * (ws.length / 8 * 8))
    (hdst : (l.getD 14 0).toNat = observationStart m0 ch s + 4 * (ws.length / 8 * 8))
    (ho : l.getD 7 0 = 0 → Observed m0 m ch s ws (ws.length / 8 * 8))
    {Q : List Word → Machine → Prop}
    (h : ∀ m' (xs : List F), ws = xs.map fieldWord →
      KRel m' ch { s with input := s.input ++ xs.flatMap leBytes, remaining := 0 } →
      Step m0 m' ch → Q [] m') :
    SExecs R env (fun_observe.body.drop 17) l m (fun _ _ m' => Q [] m') := by
  refine SExecs.ite (SEval1.pure2 (fun _ _ => rfl) (SEval1.lit (SEval1.var ?_)))
  refine ⟨fun _ => ?_, fun hz => ?_⟩
  · refine observePartialCode_spec henv hp hf hcount hsrc hdst ho fun _ _ hf' ho' => ?_
    rw [andThen_next]
    exact observeCommit_spec hp hf' hs ho' h
  · have he := congrArg BitVec.toNat hz
    rw [hf.countAt, lowThree, hcount] at he
    change ws.length % 8 = 0 at he
    rw [show ws.length / 8 * 8 = ws.length by omega] at ho
    refine SExecs.nil ?_
    rw [andThen_next]
    exact observeCommit_spec hp hf hs ho h

theorem observeAfterGrowth_spec (henv : env.self.funs = funs) (hp : ObservationPlan m0 ch arr s ws)
    {st len : Word} (hcount : count.toNat = ws.length) (hlen : len.toNat = s.input.length)
    (hs : size.toNat = s.input.length + 4 * ws.length)
    {Q : List Word → Machine → Prop}
    (h : ∀ m' (xs : List F), ws = xs.map fieldWord →
      KRel m' ch { s with input := s.input ++ xs.flatMap leBytes, remaining := 0 } →
      Step m0 m' ch → Q [] m') :
    SExecs R env (fun_observe.body.drop 11)
      [st, arr, count, ch, count <<< 2, ch + 32#256, len, 0#256, 0, 0, 0, size, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] m0 (fun _ _ m' => Q [] m') := by
  yul_run
  yul_vars
  subst_vars
  have hab := hp.array.2.1
  have htop := hp.rel.chal.top
  refine SExecs.append (a := observeFullCode) (b := fun_observe.body.drop 17) ?_
  refine observeFullCode_spec (size := size) (count := count) henv hp
    ⟨Nat.le_refl 29, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_ ?_ ?_
  · exact toNat_addLit (by omega)
  · change (m0.load ch + len + 32#256).toNat = _
    have he : (m0.load ch + len).toNat = (m0.load ch).toNat + s.input.length := by
      rw [BitVec.toNat_add, hlen, Nat.mod_eq_of_lt (by omega)]
    rw [toNat_addLit (by omega), he, observationStart]
    omega
  · change (arr + (count <<< 5 &&&
      115792089237316195423570985008687907853269984665640564039457584007913129639680#256) +
      32#256).toNat = _
    generalize hmask : count <<< 5 &&&
      115792089237316195423570985008687907853269984665640564039457584007913129639680#256 = mask
    have he := countFull (n := count) (by omega)
    rw [hmask, hcount] at he
    have ha : (arr + mask).toNat = arr.toNat + mask.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [toNat_addLit (by omega), ha]
    omega
  · intro l' m' hf hsrc hdst ho
    rw [andThen_next]
    exact observeRemainder_spec henv hp hf hcount hs hsrc hdst ho h

end ZkEvm
