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
`observeBase` absorbs an element's four bytes, the least significant first, as the Lean
verifier's `absorb` does (`fun_observeBase_spec`).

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

/-- A draw from a digest with bytes left is the Lean verifier's. -/
theorem krel_keep {self : Word} {s : KState} {m' : Machine} (hr : KRel m self s)
    (h0 : BitVec.ofNat 256 s.remaining ≠ 0)
    (hD : Drawn m m' self s.input (wordOfBytes s.output) (BitVec.ofNat 256 s.remaining - 4#256)) :
    ∃ v s', runK (drawU32 khash) s = some (v, s') ∧ v < 2 ^ 32 ∧ KRel m' self s' ∧
      Step m m' self ∧
      drawW (wordOfBytes s.output) (BitVec.ofNat 256 s.remaining) = BitVec.ofNat 256 v := by
  have h4 := hr.rem4
  have h32 := hr.rem32
  have hne : s.remaining ≠ 0 := fun hz => h0 (by rw [hz]; rfl)
  have h4' : 4 ≤ s.remaining := by omega
  have e := drawW_bytes (hr.out32 hne) h4' h4 h32
  have hD' := hD.chal
  rw [ofNat_sub4 h4' h32] at hD'
  exact ⟨_, _, runK_drawU32_keep h4', u32At_lt _ _,
    ⟨hD', by show (s.remaining - 4) % 4 = 0; omega, by show s.remaining - 4 ≤ 32; omega,
      fun _ => hr.out32 hne⟩, hD.step, word_eq_ofNat e⟩

/-- A draw from a new digest is the Lean verifier's. -/
theorem krel_new {self : Word} {s : KState} {m' : Machine} (hr : KRel m self s)
    (h0 : BitVec.ofNat 256 s.remaining = 0)
    (hD : Drawn m m' self (keccak256 s.input) (wordOfBytes (keccak256 s.input)) 28#256) :
    ∃ v s', runK (drawU32 khash) s = some (v, s') ∧ v < 2 ^ 32 ∧ KRel m' self s' ∧
      Step m m' self ∧
      drawW (wordOfBytes (keccak256 s.input)) 32#256 = BitVec.ofNat 256 v := by
  have h32 := hr.rem32
  have hz : s.remaining = 0 := by
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have e := drawW_bytes (keccak256_length s.input) (r := 32) (by decide) (by decide) (by decide)
  exact ⟨_, _, runK_drawU32_new hz, u32At_lt _ _,
    ⟨hD.chal, by show (28 : ℕ) % 4 = 0; decide, by show (28 : ℕ) ≤ 32; decide,
      fun _ => keccak256_length _⟩, hD.step, word_eq_ofNat e⟩

/-- `sampleUint32` is the Lean verifier's `drawU32`. -/
theorem sampleUint32_run (henv : env.self.funs = funs) {self : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hr : KRel m self s)
    (h : ∀ m' v s', runK (drawU32 khash) s = some (v, s') → v < 2 ^ 32 → KRel m' self s' →
      Step m m' self → Q [BitVec.ofNat 256 v] m') :
    SCall R env fun_sampleUint32 [self] m Q := by
  refine fun_sampleUint32_spec henv hr.chal (fun h0 m' hD => ?_) (fun h0 m' hD => ?_)
  · obtain ⟨v, s', k1, k2, k3, k4, k5⟩ := krel_keep hr h0 hD
    rw [k5]
    exact h m' v s' k1 k2 k3 k4
  · obtain ⟨v, s', k1, k2, k3, k4, k5⟩ := krel_new hr h0 hD
    rw [k5]
    exact h m' v s' k1 k2 k3 k4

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

/-- `sampleBase`, compiled with the draw of four bytes inlined. -/
theorem fun_sampleBase_b_spec (henv : env.self.funs = funs) {self : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hr : KRel m self s)
    (h : ∀ m' fuel x s', runK (drawBaseFuel khash fuel) s = some (x, s') → KRel m' self s' →
      Step m m' self → Q [BitVec.ofNat 256 x.val] m') :
    SCall R env fun_sampleBase_b [self] m Q := by
  refine SCall.intro ?_
  simp only [fun_sampleBase_b, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (s1 : KState) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Word),
      l = [self, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] ∧ KRel m1 self s1 ∧
      Step m m1 self ∧ ∀ fuel x s', runK (drawBaseFuel khash fuel) s1 = some (x, s') →
        ∃ fuel', runK (drawBaseFuel khash fuel') s = some (x, s'))
    ⟨s, _, _, _, _, _, _, _, _, _, _, _, rfl, hr, Step.refl _ _, fun fuel x s' h => ⟨fuel, h⟩⟩ ?_
  rintro l m1 ⟨s1, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, rfl, hr1, hst1, hI⟩
  have fin : ∀ (m' : Machine) (v : ℕ) (s2 : KState), runK (drawU32 khash) s1 = some (v, s2) →
      v < 2 ^ 32 → KRel m' self s2 → Step m1 m' self →
      (Evm.bool (decide (BitVec.ofNat 256 v &&& 2147483647#256 < 2130706433#256)) ≠ 0 →
        Q [BitVec.ofNat 256 v &&& 2147483647#256] m') ∧
      (Evm.bool (decide (BitVec.ofNat 256 v &&& 2147483647#256 < 2130706433#256)) = 0 →
        ∃ s1', KRel m' self s1' ∧ Step m m' self ∧
          ∀ fuel x s', runK (drawBaseFuel khash fuel) s1' = some (x, s') →
            ∃ fuel', runK (drawBaseFuel khash fuel') s = some (x, s')) := by
    intro m' v s2 hrun hv hr2 hst2
    have hm := Nat.mod_lt v (by norm_num : 0 < 2 ^ 31)
    rw [and31 hv, bool_ne_zero, bool_eq_zero, decide_eq_true_iff, decide_eq_false_iff_not,
      BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v % 2 ^ 31 < 2 ^ 256)]
    refine ⟨fun hlt => ?_, fun hge => ⟨s2, hr2, hst1.trans hst2, fun fuel x s' hf =>
      hI (fuel + 1) x s' ?_⟩⟩
    · have hlt' : v % 2 ^ 31 < P := hlt
      have hrun1 : runK (drawBaseFuel khash 1) s1 = some (natToF (v % 2 ^ 31), s2) := by
        rw [runK_drawBaseFuel_succ, hrun]
        exact ite_eq_left hlt'
      obtain ⟨fuel', hf⟩ := hI 1 _ _ hrun1
      have hq := h m' fuel' _ s2 hf hr2 (hst1.trans hst2)
      rw [show (natToF (v % 2 ^ 31)).val = v % 2 ^ 31 from Nat.mod_eq_of_lt hlt'] at hq
      exact hq
    · have hge' : ¬v % 2 ^ 31 < P := hge
      rw [runK_drawBaseFuel_succ, hrun]
      exact (ite_eq_right hge').trans hf
  yul_run using henv
  · yul_vars
    subst_vars
    refine finalize_allocation_spec fun _ hB => ?_
    yul_run using henv
    all_goals yul_vars
    all_goals subst_vars
    · rename_i hcond
      have hz : Evm.bool (decide (m1.load (self + 96#256) = 0)) ≠ 0 := by with_reducible assumption
      have t1 : tooFar (m1.load 64#256 + 32#256) 32 = false := by with_reducible assumption
      rw [bool_ne_zero, decide_eq_true_iff, hr1.chal.left] at hz
      generalize readBytes env.calldata _ _ = zs at hcond ⊢
      obtain ⟨hD, hv⟩ := branch_alloc zs hr1.chal hB t1
      obtain ⟨v, s2, k1, k2, k3, k4, k5⟩ := krel_new hr1 hz hD
      rw [hv, k5] at hcond ⊢
      exact (fin _ v s2 k1 k2 k3 k4).1 hcond
    · rename_i hcond
      have hz : Evm.bool (decide (m1.load (self + 96#256) = 0)) ≠ 0 := by with_reducible assumption
      have t1 : tooFar (m1.load 64#256 + 32#256) 32 = false := by with_reducible assumption
      rw [bool_ne_zero, decide_eq_true_iff, hr1.chal.left] at hz
      generalize readBytes env.calldata _ _ = zs at hcond ⊢
      obtain ⟨hD, hv⟩ := branch_alloc zs hr1.chal hB t1
      obtain ⟨v, s2, k1, k2, k3, k4, k5⟩ := krel_new hr1 hz hD
      rw [hv, k5] at hcond ⊢
      intro _
      obtain ⟨s1', a, b, c⟩ := (fin _ v s2 k1 k2 k3 k4).2 hcond
      exact ⟨s1', _, _, _, _, _, _, _, _, _, _, _, rfl, a, b, c⟩
  all_goals yul_vars
  all_goals subst_vars
  · rename_i hcond
    have hz : Evm.bool (decide (m1.load (self + 96#256) = 0)) ≠ 0 := by with_reducible assumption
    have hc32 : Evm.bool (decide (m1.load (m1.load self) < 32#256)) = 0 := by
      with_reducible assumption
    have t1 : tooFar (m1.load self + 32#256) 32 = false := by with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff, hr1.chal.left] at hz
    rw [bool_eq_zero, decide_eq_false_iff_not] at hc32
    obtain ⟨hD, hv⟩ := branch_flush hr1.chal hc32 t1
    obtain ⟨v, s2, k1, k2, k3, k4, k5⟩ := krel_new hr1 hz hD
    rw [hv, k5] at hcond ⊢
    exact (fin _ v s2 k1 k2 k3 k4).1 hcond
  · rename_i hcond
    have hz : Evm.bool (decide (m1.load (self + 96#256) = 0)) ≠ 0 := by with_reducible assumption
    have hc32 : Evm.bool (decide (m1.load (m1.load self) < 32#256)) = 0 := by
      with_reducible assumption
    have t1 : tooFar (m1.load self + 32#256) 32 = false := by with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff, hr1.chal.left] at hz
    rw [bool_eq_zero, decide_eq_false_iff_not] at hc32
    obtain ⟨hD, hv⟩ := branch_flush hr1.chal hc32 t1
    obtain ⟨v, s2, k1, k2, k3, k4, k5⟩ := krel_new hr1 hz hD
    rw [hv, k5] at hcond ⊢
    intro _
    obtain ⟨s1', a, b, c⟩ := (fin _ v s2 k1 k2 k3 k4).2 hcond
    exact ⟨s1', _, _, _, _, _, _, _, _, _, _, _, rfl, a, b, c⟩
  · rename_i hcond
    have hz : Evm.bool (decide (m1.load (self + 96#256) = 0)) = 0 := by with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, hr1.chal.left] at hz
    obtain ⟨hD, hv⟩ := branch_keep hr1.chal
    obtain ⟨v, s2, k1, k2, k3, k4, k5⟩ := krel_keep hr1 hz hD
    rw [hv, k5] at hcond ⊢
    exact (fin _ v s2 k1 k2 k3 k4).1 hcond
  · rename_i hcond
    have hz : Evm.bool (decide (m1.load (self + 96#256) = 0)) = 0 := by with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, hr1.chal.left] at hz
    obtain ⟨hD, hv⟩ := branch_keep hr1.chal
    obtain ⟨v, s2, k1, k2, k3, k4, k5⟩ := krel_keep hr1 hz hD
    rw [hv, k5] at hcond ⊢
    intro _
    obtain ⟨s1', a, b, c⟩ := (fin _ v s2 k1 k2 k3 k4).2 hcond
    exact ⟨s1', _, _, _, _, _, _, _, _, _, _, _, rfl, a, b, c⟩

/-! ## Absorbing -/

theorem readBytes_add (a : Array UInt8) (p n1 n2 : Nat) :
    readBytes a p (n1 + n2) = readBytes a p n1 ++ readBytes a (p + n1) n2 := by
  simp only [readBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.add_assoc]

theorem readBytes_take (a : Array UInt8) (p : Nat) {k n : Nat} (h : k ≤ n) :
    (readBytes a p n).take k = readBytes a p k := by
  rw [readBytes, ← List.map_take, List.take_range, Nat.min_eq_left h]
  rfl

/-- A 32-bit number's bytes, the least significant first, as the top of a word. -/
theorem bswap_nat {n : ℕ} (h : n < 2 ^ 32) :
    ((((n <<< 24) % 2 ^ 256 &&& 4278190080) ||| ((n <<< 8) % 2 ^ 256 &&& 16711680)) |||
      (n >>> 8 &&& 65280)) ||| (n >>> 24 &&& 255) =
      2 ^ 24 * (n % 256) + 2 ^ 16 * (n / 256 % 256) + 2 ^ 8 * (n / 65536 % 256) +
        n / 16777216 % 256 := by
  have e1 : (n <<< 24) % 2 ^ 256 &&& 4278190080 = 2 ^ 24 * (n % 256) := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), and_split 24,
      show 4278190080 % 2 ^ 24 = 0 from by norm_num, show 4278190080 / 2 ^ 24 = 2 ^ 8 - 1 from by norm_num,
      Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_div_cancel _ (by norm_num)]
    omega
  have e2 : (n <<< 8) % 2 ^ 256 &&& 16711680 = 2 ^ 16 * (n / 256 % 256) := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), and_split 16,
      show 16711680 % 2 ^ 16 = 0 from by norm_num, show 16711680 / 2 ^ 16 = 2 ^ 8 - 1 from by norm_num,
      Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have e3 : n >>> 8 &&& 65280 = 2 ^ 8 * (n / 65536 % 256) := by
    rw [Nat.shiftRight_eq_div_pow, and_split 8,
      show 65280 % 2 ^ 8 = 0 from by norm_num, show 65280 / 2 ^ 8 = 2 ^ 8 - 1 from by norm_num,
      Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have e4 : n >>> 24 &&& 255 = n / 16777216 % 256 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [e1, e2, e3, e4, or_disj 24 _ _ (by omega),
    show 2 ^ 24 * (n % 256) + 2 ^ 16 * (n / 256 % 256) = 2 ^ 16 * (2 ^ 8 * (n % 256) + n / 256 % 256) by omega,
    or_disj 16 _ _ (by omega),
    show 2 ^ 16 * (2 ^ 8 * (n % 256) + n / 256 % 256) + 2 ^ 8 * (n / 65536 % 256) =
      2 ^ 8 * (2 ^ 16 * (n % 256) + 2 ^ 8 * (n / 256 % 256) + n / 65536 % 256) by omega,
    or_disj 8 _ _ (by omega)]

/-- A base element's four bytes, the least significant first, at the top of a word: what the
contract stores to absorb it. -/
def leWord (v : Word) : Word :=
  ((((v <<< 24 &&& 4278190080#256) ||| (v <<< 8 &&& 16711680#256)) |||
    (v >>> 8 &&& 65280#256)) ||| (v >>> 24 &&& 255#256)) <<< 224

theorem leWord_toNat {v : Word} (h : v.toNat < 2 ^ 32) :
    (leWord v).toNat = (2 ^ 24 * (v.toNat % 256) + 2 ^ 16 * (v.toNat / 256 % 256) +
      2 ^ 8 * (v.toNat / 65536 % 256) + v.toNat / 16777216 % 256) * 2 ^ 224 := by
  rw [leWord, BitVec.toNat_shiftLeft, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or,
    BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight,
    show (4278190080#256 : Word).toNat = 4278190080 from rfl,
    show (16711680#256 : Word).toNat = 16711680 from rfl,
    show (65280#256 : Word).toNat = 65280 from rfl, show (255#256 : Word).toNat = 255 from rfl,
    bswap_nat h, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem digits4 {b0 b1 b2 b3 : ℕ} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) :
    (2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3) / 2 ^ 24 % 256 = b0 ∧
    (2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3) / 2 ^ 16 % 256 = b1 ∧
    (2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3) / 2 ^ 8 % 256 = b2 ∧
    (2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3) / 2 ^ 0 % 256 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3 =
      2 ^ 24 * b0 + (2 ^ 16 * b1 + 2 ^ 8 * b2 + b3) by omega, Nat.mul_add_div (by norm_num),
      Nat.div_eq_of_lt (by omega), add_zero]
    exact Nat.mod_eq_of_lt h0
  · rw [show 2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3 =
      2 ^ 16 * (256 * b0 + b1) + (2 ^ 8 * b2 + b3) by omega, Nat.mul_add_div (by norm_num),
      Nat.div_eq_of_lt (by omega), add_zero, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt h1
  · rw [show 2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3 =
      2 ^ 8 * (256 * (256 * b0 + b1) + b2) + b3 by omega, Nat.mul_add_div (by norm_num),
      Nat.div_eq_of_lt (by omega), add_zero, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt h2
  · rw [pow_zero, Nat.div_one, show 2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3 =
      256 * (256 * (256 * b0 + b1) + b2) + b3 by omega, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt h3

/-- The first four bytes of that word are the element's, as the Lean verifier absorbs them. -/
theorem leWord_bytes (x : F) :
    (bytesOfWord (leWord (BitVec.ofNat 256 x.val))).take 4 = leBytes x := by
  have hx : x.val < 2 ^ 32 := lt_trans x.isLt (by decide)
  have hv : (BitVec.ofNat 256 x.val).toNat = x.val := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hW := leWord_toNat (v := BitVec.ofNat 256 x.val) (by rw [hv]; exact hx)
  rw [hv] at hW
  show _ = (List.range 4).map fun k => UInt8.ofNat (x.val / 256 ^ k % 256)
  apply List.ext_getElem
  · rw [List.length_take, bytesOfWord_length, List.length_map, List.length_range]
    rfl
  · intro i h1 h2
    rw [List.length_map, List.length_range] at h2
    have e := getD_bytesOfWord (leWord (BitVec.ofNat 256 x.val)) i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [bytesOfWord_length]; omega),
      Option.getD_some] at e
    rw [List.getElem_take, e, List.getElem_map, List.getElem_range, hW]
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    obtain ⟨d0, d1, d2, d3⟩ := digits4 (b0 := x.val % 256) (b1 := x.val / 256 % 256)
      (b2 := x.val / 65536 % 256) (b3 := x.val / 16777216 % 256) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl
    · rw [show 8 * (31 - 0) = 24 + 224 from rfl, pow_add,
        Nat.mul_div_mul_right _ _ (by positivity)]
      omega
    · rw [show 8 * (31 - 1) = 16 + 224 from rfl, pow_add,
        Nat.mul_div_mul_right _ _ (by positivity)]
      omega
    · rw [show 8 * (31 - 2) = 8 + 224 from rfl, pow_add,
        Nat.mul_div_mul_right _ _ (by positivity)]
      omega
    · rw [show 8 * (31 - 3) = 0 + 224 from rfl, pow_add,
        Nat.mul_div_mul_right _ _ (by positivity)]
      omega

/-- A word stored past the bytes absorbed, `k` of its bytes taken as absorbed: the buffer holds
the whole word, and what is left of the digest is dropped. -/
theorem append_word {m : Machine} {self b len : Word} {input : List UInt8} {out idx : Word}
    (W : Word) {k : Nat} (hk : k ≤ 32) (hc : Chal m self input out idx) (hb : m.load self = b)
    (hlen : len.toNat = input.length) (hcap : input.length + 32 ≤ (m.load b).toNat)
    (htop : b.toNat + 64 + input.length ≤ 2 ^ 32) :
    Chal (((m.store (b + len + 32#256) W).store (self + 32#256) (len + BitVec.ofNat 256 k)).store
      (self + 96#256) 0#256) self (input ++ (bytesOfWord W).take k) out 0#256 ∧
    Step m (((m.store (b + len + 32#256) W).store (self + 32#256)
      (len + BitVec.ofNat 256 k)).store (self + 96#256) 0#256) self := by
  subst hb
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have c64 := c64
  have a32 : (self + 32#256).toNat = self.toNat + 32 := toNat_addLit (by omega)
  have a64 : (self + 64#256).toNat = self.toNat + 64 := toNat_addLit (by omega)
  have a96 : (self + 96#256).toNat = self.toNat + 96 := toNat_addLit (by omega)
  have e1 : (m.load self + len).toNat = (m.load self).toNat + input.length := by
    rw [BitVec.toNat_add, hlen]; exact Nat.mod_eq_of_lt (by omega)
  have ad : (m.load self + len + 32#256).toNat = (m.load self).toNat + input.length + 32 := by
    rw [toNat_addLit (by omega), e1]
  have lenk : (len + BitVec.ofNat 256 k).toNat = input.length + k := by
    rw [toNat_addLit (by omega), hlen]
  have hb2 : 128 ≤ (m.load self).toNat ∧
      (m.load self).toNat + 32 + (m.load (m.load self)).toNat ≤ free m ∧
      ((m.load self).toNat + 32 + (m.load (m.load self)).toNat ≤ self.toNat ∨
        self.toNat + 128 ≤ (m.load self).toNat) := by
    rcases hc.buf with h | h
    · exact absurd h.2 (by omega)
    · exact h
  have hl : (input ++ (bytesOfWord W).take k).length = input.length + k := by
    rw [List.length_append, List.length_take, bytesOfWord_length, Nat.min_eq_left hk]
  generalize hm' : ((m.store (m.load self + len + 32#256) W).store (self + 32#256)
    (len + BitVec.ofNat 256 k)).store (self + 96#256) 0#256 = m'
  have kept : ∀ i, ¬((m.load self).toNat + input.length + 32 ≤ i ∧
      i < (m.load self).toNat + input.length + 64) →
      ¬(self.toNat + 32 ≤ i ∧ i < self.toNat + 64) →
      ¬(self.toNat + 96 ≤ i ∧ i < self.toNat + 128) → m'.byte i = m.byte i := by
    intro i h1 h2 h3
    rw [← hm', Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]
  have e0 : m'.load self = m.load self :=
    load_kept fun i h1 h2 => kept i (by omega) (by omega) (by omega)
  have e2 : m'.load (m.load self) = m.load (m.load self) :=
    load_kept fun i h1 h2 => kept i (by omega) (by omega) (by omega)
  have ef : free m' = free m := by
    show (m'.load 64#256).toNat = (m.load 64#256).toNat
    rw [load_kept fun i h1 h2 => kept i (by omega) (by omega) (by omega)]
  refine ⟨⟨hlo, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨by omega, ?_, ?_⟩⟩
  · rw [← hm', Machine.load_store_ne _ _ (by omega), Machine.load_store, lenk, hl]
  · rw [load_kept (m := m) (q := self + 64#256) fun i h1 h2 =>
      kept i (by omega) (by omega) (by omega)]
    exact hc.block
  · rw [← hm', Machine.load_store]
  · rw [e0, e2, hl]; omega
  · rw [e0, hl, readBytes_add]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · exact (Machine.read_congr fun i hi => kept _ (by omega) (by omega) (by omega)).trans
        hc.bytes
    · rw [← readBytes_take _ _ hk, ← Machine.read_store m (m.load self + len + 32#256) W, ad,
        ← hm']
      refine congrArg (List.take k) (Machine.read_congr fun i hi => ?_)
      rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
      exact congrArg (Machine.byte _) (by omega)
  · rw [e0, hl]; omega
  · rw [e0, e2, ef]; exact Or.inr hb2
  · intro i hi hs hf hb
    exact kept i (fun h => hb ⟨by omega, by omega⟩) (by omega) (by omega)
  · exact fun i hi => moved_of_kept (fun j hj => kept j (by omega) (by omega) (by omega)) i hi
      |> Or.inl

/-- `observeBase` absorbs an element's four bytes: the Lean verifier's `absorb` of it. -/
theorem fun_observeBase_spec (henv : env.self.funs = funs) {self value : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hr : KRel m self s)
    (h : ∀ m' (x : F), value = BitVec.ofNat 256 x.val →
      KRel m' self { s with input := s.input ++ leBytes x, remaining := 0 } → Step m m' self →
      Q [] m') :
    SCall R env fun_observeBase [self, value] m Q := by
  have hlen := hr.chal.len
  have htop := hr.chal.top
  have l32 : (m.load (self + 32#256) + 32#256).toNat = s.input.length + 32 := by
    rw [toNat_addLit (by omega), hlen]
  refine SCall.intro ?_
  simp only [fun_observeBase, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  have hlt : Evm.bool (decide (Evm.bool (decide (value < 2130706433#256)) = 0)) = 0 := by
    with_reducible assumption
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hlt
  refine fun_ensureCapacity_spec hr.chal fun m1 hG => ?_
  have hG' := hG (by rw [l32]; omega)
  have hcap := hG'.cap
  have htop1 := hG'.chal.top
  rw [l32] at hcap
  yul_run
  yul_vars
  subst_vars
  have t1 : tooFar (m1.load self + m.load (self + 32#256) + 32#256) 32 = false := by
    with_reducible assumption
  have ad : (m1.load self + m.load (self + 32#256) + 32#256).toNat =
      (m1.load self).toNat + s.input.length + 32 := by
    have e1 : (m1.load self + m.load (self + 32#256)).toNat =
        (m1.load self).toNat + s.input.length := by
      rw [BitVec.toNat_add, hlen]; exact Nat.mod_eq_of_lt (by omega)
    rw [toNat_addLit (by omega), e1]
  have t1' := tooFar32 t1
  obtain ⟨hC, hS⟩ := append_word (leWord value) (k := 4) (by decide) hG'.chal rfl hlen hcap
    (by omega)
  have hv : value = BitVec.ofNat 256 value.toNat := word_eq_ofNat rfl
  have hb : (bytesOfWord (leWord value)).take 4 = leBytes (⟨value.toNat, hlt⟩ : F) := by
    have := leWord_bytes (⟨value.toNat, hlt⟩ : F)
    rwa [show BitVec.ofNat 256 (⟨value.toNat, hlt⟩ : F).val = value from hv.symm] at this
  rw [hb] at hC
  exact h _ ⟨value.toNat, hlt⟩ hv ⟨hC, rfl, Nat.zero_le _, fun h0 => absurd rfl h0⟩
    (hG'.step.trans hS)

end ZkEvm
