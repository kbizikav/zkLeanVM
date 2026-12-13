module

public import ZkEvm.Challenger
public import ZkLeanVM.Terminal.Transcript

@[expose] public section

/-!
# The contracts' draws are the Lean verifier's

`KRel` reads the Lean terminal verifier's transcript state (`Terminal.KState`: the bytes
absorbed, the digest being read, the number of its bytes left) off the memory, and the contracts'
draws are then that verifier's, run with Keccak-256 (`runK`): `sampleUint32` is `drawU32`
(`sampleUint32_run`), `sampleBitsUnchecked` its low bits (`fun_sampleBitsUnchecked_spec`), and
`sampleBase` is `drawBaseFuel` (`fun_sampleBase_spec`).

The contract draws an element until it has one; the Lean verifier gives up after `2^20` draws
that are none. So what is proved of `sampleBase` is the Lean draw with some fuel, not with that
one: the contract's loop is bounded by its gas, which the model here does not have.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

/-- The transcript's hash. -/
def khash : List UInt8 → Id (List UInt8) := fun bytes => pure (keccak256 bytes)

/-- A computation of the Lean verifier run from a state: its value and the state it leaves, or
a rejection. -/
def runK {α : Type} (x : KM Id α) (s : KState) : Option (α × KState) := (x.run s).run

theorem runK_pure {α : Type} (a : α) (s : KState) : runK (pure a) s = some (a, s) := rfl

theorem runK_bind {α β : Type} (x : KM Id α) (f : α → KM Id β) (s : KState) :
    runK (x >>= f) s = (runK x s).bind fun p => runK (f p.1) p.2 := by
  show (Id.run (OptionT.run ((x >>= f).run s))) = _
  rw [StateT.run_bind, OptionT.run_bind]
  simp only [runK, Option.elimM, Id.run]
  cases (x.run s).run <;> rfl

theorem runK_map {α β : Type} (f : α → β) (x : KM Id α) (s : KState) :
    runK (f <$> x) s = (runK x s).map fun p => (f p.1, p.2) := by
  rw [← bind_pure_comp, runK_bind]
  cases runK x s <;> rfl

theorem runK_drawByte (s : KState) :
    runK (drawByte khash) s = some (if s.remaining = 0 then
      ((keccak256 s.input).getD 31 0,
        { s with input := keccak256 s.input, output := keccak256 s.input, remaining := 31 })
      else (s.output.getD (s.remaining - 1) 0, { s with remaining := s.remaining - 1 })) := by
  by_cases h : s.remaining = 0
  · rw [ite_eq_left h]
    simp [drawByte, h, runK, khash]
    rfl
  · rw [ite_eq_right h]
    simp [drawByte, h, runK, khash]
    rfl

/-- Four bytes of a digest as a number, those before the `r`th, the last the least
significant. -/
def u32At (bs : List UInt8) (r : Nat) : Nat :=
  (bs.getD (r - 1) 0).toNat + 256 * (bs.getD (r - 2) 0).toNat +
    65536 * (bs.getD (r - 3) 0).toNat + 16777216 * (bs.getD (r - 4) 0).toNat

theorem runK_drawU32_new {s : KState} (h : s.remaining = 0) :
    runK (drawU32 khash) s = some (u32At (keccak256 s.input) 32,
      { s with input := keccak256 s.input, output := keccak256 s.input, remaining := 28 }) := by
  simp [drawU32, runK_bind, runK_map, runK_drawByte, h, u32At]

theorem runK_drawU32_keep {s : KState} (h : 4 ≤ s.remaining) :
    runK (drawU32 khash) s = some (u32At s.output s.remaining,
      { s with remaining := s.remaining - 4 }) := by
  have h1 : s.remaining ≠ 0 := by omega
  have h2 : s.remaining - 1 ≠ 0 := by omega
  have h3 : s.remaining - 2 ≠ 0 := by omega
  have h4 : s.remaining - 3 ≠ 0 := by omega
  simp [drawU32, runK_bind, runK_map, runK_drawByte, Nat.sub_sub, h1, h2, h3, h4, u32At]

theorem wordOfBytes_toNat {bs : List UInt8} (hl : bs.length = 32) :
    (wordOfBytes bs).toNat = bs.foldl (fun acc b => 256 * acc + b.toNat) 0 := by
  have h1 := (fold_digits bs).1
  rw [hl] at h1
  rw [wordOfBytes, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_eq h1 (by norm_num))

/-- The bytes the contract reads off the digest are those the Lean verifier draws. -/
theorem drawW_bytes {bs : List UInt8} (hl : bs.length = 32) {r : Nat} (h0 : 4 ≤ r)
    (h4 : r % 4 = 0) (h32 : r ≤ 32) :
    (drawW (wordOfBytes bs) (BitVec.ofNat 256 r)).toNat = u32At bs r := by
  have hr : (BitVec.ofNat 256 r).toNat = r := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hne : BitVec.ofNat 256 r ≠ 0 := fun h => by
    have := congrArg BitVec.toNat h
    rw [hr] at this
    change r = 0 at this
    omega
  have hs := shift_left hne (by rw [hr]; exact h4) (by rw [hr]; exact h32)
  rw [hr] at hs
  obtain ⟨-, hd⟩ := fold_digits bs
  have hD : ∀ k, k < 4 → (wordOfBytes bs).toNat / 2 ^ ((32 - r) * 8) / 256 ^ k % 256 =
      (bs.getD (r - (k + 1)) 0).toNat := by
    intro k hk
    have hi : r - (k + 1) < bs.length := by omega
    rw [wordOfBytes_toNat hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, ← hd _ hi, Nat.div_div_eq_div_mul,
      show (2 : ℕ) ^ ((32 - r) * 8) = 256 ^ (32 - r) by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.mul_comm], ← pow_add]
    congr 3
    omega
  have d0 := hD 0 (by omega)
  have d1 := hD 1 (by omega)
  have d2 := hD 2 (by omega)
  have d3 := hD 3 (by omega)
  simp only [pow_zero, Nat.div_one, zero_add, pow_one, Nat.reduceAdd, Nat.reducePow] at d0 d1 d2 d3
  rw [drawW, toNat_and32, BitVec.toNat_ushiftRight, hs, Nat.shiftRight_eq_div_pow, u32At,
    ← d0, ← d1, ← d2, ← d3]
  omega

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

theorem u32At_lt (bs : List UInt8) (r : Nat) : u32At bs r < 2 ^ 32 := by
  have h1 := (bs.getD (r - 1) 0).toNat_lt
  have h2 := (bs.getD (r - 2) 0).toNat_lt
  have h3 := (bs.getD (r - 3) 0).toNat_lt
  have h4 := (bs.getD (r - 4) 0).toNat_lt
  rw [u32At]
  omega

/-- The Lean verifier's transcript state, in the memory at `st`: the bytes absorbed, the digest
being read, and the number of its bytes left, a multiple of four. -/
structure KRel (m : Machine) (st : Word) (s : KState) : Prop where
  chal : Chal m st s.input (wordOfBytes s.output) (BitVec.ofNat 256 s.remaining)
  rem4 : s.remaining % 4 = 0
  rem32 : s.remaining ≤ 32
  out32 : s.remaining ≠ 0 → s.output.length = 32

theorem ofNat_sub4 {r : Nat} (h4 : 4 ≤ r) (h32 : r ≤ 32) :
    BitVec.ofNat 256 r - 4#256 = BitVec.ofNat 256 (r - 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem word_eq_ofNat {w : Word} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 256 n :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt w.isLt])

/-- `sampleUint32` is the Lean verifier's `drawU32`. -/
theorem sampleUint32_run (henv : env.self.funs = funs) {self : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hr : KRel m self s)
    (h : ∀ m' v s', runK (drawU32 khash) s = some (v, s') → v < 2 ^ 32 → KRel m' self s' →
      Step m m' self → Q [BitVec.ofNat 256 v] m') :
    SCall R env fun_sampleUint32 [self] m Q := by
  have h4 := hr.rem4
  have h32 := hr.rem32
  refine fun_sampleUint32_spec henv hr.chal (fun h0 m' hD => ?_) (fun h0 m' hD => ?_)
  · have hne : s.remaining ≠ 0 := fun hz => h0 (by rw [hz]; rfl)
    have h4' : 4 ≤ s.remaining := by omega
    have e := drawW_bytes (hr.out32 hne) h4' h4 h32
    rw [word_eq_ofNat e]
    have hD' := hD.chal
    rw [ofNat_sub4 h4' h32] at hD'
    exact h m' _ _ (runK_drawU32_keep h4') (u32At_lt _ _)
      ⟨hD', by show (s.remaining - 4) % 4 = 0; omega, by show s.remaining - 4 ≤ 32; omega,
        fun _ => hr.out32 hne⟩ hD.step
  · have hz : s.remaining = 0 := by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have e := drawW_bytes (keccak256_length s.input) (r := 32) (by decide) (by decide) (by decide)
    rw [word_eq_ofNat e]
    exact h m' _ _ (runK_drawU32_new hz) (u32At_lt _ _)
      ⟨hD.chal, by show (28 : ℕ) % 4 = 0; decide, by show (28 : ℕ) ≤ 32; decide,
        fun _ => keccak256_length _⟩ hD.step

/-- The low bits of a draw, as the contract masks them. -/
theorem bits_mask {v : Nat} (hv : v < 2 ^ 32) (bits : Word) :
    BitVec.ofNat 256 v &&& (1#256 <<< bits.toNat + ~~~0#256) &&& 4294967295#256 =
      BitVec.ofNat 256 (v % 2 ^ bits.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hv' : v < 2 ^ 256 := lt_trans hv (by norm_num)
  have hle := Nat.mod_le v (2 ^ bits.toNat)
  rw [toNat_and32, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : v % 2 ^ bits.toNat < 2 ^ 256)]
  by_cases hb' : bits.toNat < 256
  · have hM : (1#256 <<< bits.toNat + ~~~0#256).toNat = 2 ^ bits.toNat - 1 := by
      have h1 := Nat.one_le_two_pow (n := bits.toNat)
      have h2 : 2 ^ bits.toNat < 2 ^ 256 := Nat.pow_lt_pow_right (by norm_num) hb'
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (1#256 : Word).toNat = 1 from rfl, one_mul, Nat.mod_eq_of_lt h2,
        show (~~~0#256 : Word).toNat = 2 ^ 256 - 1 from rfl]
      omega
    rw [hM, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · have hM : (1#256 <<< bits.toNat + ~~~0#256).toNat = 2 ^ 256 - 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (1#256 : Word).toNat = 1 from rfl, one_mul,
        Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega))]
      rfl
    have h2 : 2 ^ 256 ≤ 2 ^ bits.toNat := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hM, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv', Nat.mod_eq_of_lt hv,
      Nat.mod_eq_of_lt (by omega)]

/-- `sampleBitsUnchecked`: nothing drawn for no bits, else the low bits of a draw. -/
theorem fun_sampleBitsUnchecked_spec (henv : env.self.funs = funs) {self bits : Word}
    {s : KState} {Q : List Word → Machine → Prop} (hr : KRel m self s)
    (h0 : bits = 0 → Q [0#256] m)
    (h : bits ≠ 0 → ∀ m' v s', runK (drawU32 khash) s = some (v, s') → KRel m' self s' →
      Step m m' self → Q [BitVec.ofNat 256 (v % 2 ^ bits.toNat)] m') :
    SCall R env fun_sampleBitsUnchecked [self, bits] m Q := by
  refine SCall.intro ?_
  simp only [fun_sampleBitsUnchecked, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  · yul_vars
    subst_vars
    have hz : Evm.bool (decide (bits = 0)) ≠ 0 := by with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    exact h0 hz
  · yul_vars
    subst_vars
    have hz : Evm.bool (decide (bits = 0)) = 0 := by with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    refine sampleUint32_run henv hr fun m' v s' hrun hv hr' hst => ?_
    intro w hw
    yul_run
    yul_vars
    subst_vars
    rw [bits_mask hv]
    exact h hz m' v s' hrun hr' hst

theorem runK_drawBaseFuel_succ (fuel : Nat) (s : KState) :
    runK (drawBaseFuel khash (fuel + 1)) s = (runK (drawU32 khash) s).bind fun p =>
      if p.1 % 2 ^ 31 < P then some (natToF (p.1 % 2 ^ 31), p.2)
      else runK (drawBaseFuel khash fuel) p.2 := by
  rw [drawBaseFuel, runK_bind]
  congr 1
  funext p
  by_cases hp : p.1 % 2 ^ 31 < P
  · simp only [hp, ↓reduceIte]; rfl
  · simp only [hp, ↓reduceIte]

theorem and31 {v : Nat} (hv : v < 2 ^ 32) :
    BitVec.ofNat 256 v &&& 2147483647#256 = BitVec.ofNat 256 (v % 2 ^ 31) := by
  apply BitVec.eq_of_toNat_eq
  have hle := Nat.mod_le v (2 ^ 31)
  rw [BitVec.toNat_and, show (2147483647#256 : Word).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : v < 2 ^ 256), Nat.mod_eq_of_lt (by omega : v % 2 ^ 31 < 2 ^ 256)]

/-- `sampleBase`: draws until 31 bits of one are an element. The Lean verifier's draw, with as
much fuel as the draws that were none and one more. -/
theorem fun_sampleBase_spec (henv : env.self.funs = funs) {self : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hr : KRel m self s)
    (h : ∀ m' fuel x s', runK (drawBaseFuel khash fuel) s = some (x, s') → KRel m' self s' →
      Step m m' self → Q [BitVec.ofNat 256 x.val] m') :
    SCall R env fun_sampleBase [self] m Q := by
  refine SCall.intro ?_
  simp only [fun_sampleBase, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ s1 x1 x2, l = [self, x1, x2] ∧ KRel m1 self s1 ∧
      Step m m1 self ∧ ∀ fuel x s', runK (drawBaseFuel khash fuel) s1 = some (x, s') →
        ∃ fuel', runK (drawBaseFuel khash fuel') s = some (x, s'))
    ⟨s, _, _, rfl, hr, Step.refl _ _, fun fuel x s' h => ⟨fuel, h⟩⟩ ?_
  rintro l m1 ⟨s1, x1, x2, rfl, hr1, hst1, hI⟩
  yul_run using henv
  yul_vars
  refine sampleUint32_run henv hr1 fun m' v s2 hrun hv hr2 hst2 => ?_
  intro w hw
  yul_run
  · yul_vars
    subst_vars
    have hlt : Evm.bool (decide (BitVec.ofNat 256 v &&& 2147483647#256 < 2130706433#256)) ≠ 0 := by
      with_reducible assumption
    have hm := Nat.mod_lt v (by norm_num : 0 < 2 ^ 31)
    rw [and31 hv, bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : v % 2 ^ 31 < 2 ^ 256)] at hlt
    have hlt' : v % 2 ^ 31 < P := hlt
    have hrun1 : runK (drawBaseFuel khash 1) s1 = some (natToF (v % 2 ^ 31), s2) := by
      rw [runK_drawBaseFuel_succ, hrun]
      exact ite_eq_left hlt'
    obtain ⟨fuel', hf⟩ := hI 1 _ _ hrun1
    have hq := h m' fuel' _ s2 hf hr2 (hst1.trans hst2)
    rw [show (natToF (v % 2 ^ 31)).val = v % 2 ^ 31 from Nat.mod_eq_of_lt hlt'] at hq
    rw [and31 hv]
    exact hq
  · yul_vars
    subst_vars
    have hge : Evm.bool (decide (BitVec.ofNat 256 v &&& 2147483647#256 < 2130706433#256)) = 0 := by
      with_reducible assumption
    have hm := Nat.mod_lt v (by norm_num : 0 < 2 ^ 31)
    rw [and31 hv, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : v % 2 ^ 31 < 2 ^ 256)] at hge
    have hge' : ¬v % 2 ^ 31 < P := hge
    intro _
    refine ⟨s2, _, _, rfl, hr2, hst1.trans hst2, fun fuel x s' hf => hI (fuel + 1) x s' ?_⟩
    rw [runK_drawBaseFuel_succ, hrun]
    exact (ite_eq_right hge').trans hf

end ZkEvm
