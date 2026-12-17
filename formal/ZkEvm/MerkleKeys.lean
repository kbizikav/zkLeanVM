module

public import ZkEvm.Merkle

@[expose] public section

/-!
# Inserting Merkle query keys

Each key has the query number in its low sixteen bits. For the lookup theorem we need that
binary insertion keeps every key and introduces no other key. The search need only produce
an aligned slot in the old prefix, even when shifting overlapping ranges with `mcopy`.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

/-- An index and where it stood, in one word: what the contracts sort. -/
def keyOf (v : Word) (t : ℕ) : Word := v <<< 16 ||| BitVec.ofNat 256 t

/-- The key as a number. -/
theorem keyOf_toNat {v : Word} {t : ℕ} (hv : v.toNat < 2 ^ 240) (ht : t < 65536) :
    (keyOf v t).toNat = 2 ^ 16 * v.toNat + t := by
  rw [keyOf, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : t < 2 ^ 16), Nat.shiftLeft_eq]
  omega

/-- The index of a key. -/
theorem keyOf_shr {v : Word} {t : ℕ} (hv : v.toNat < 2 ^ 240) (ht : t < 65536) :
    keyOf v t >>> 16 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, keyOf_toNat hv ht]
  omega

/-- Where a key's index stood, as an offset into `rows`. -/
theorem keyOf_low {v : Word} {t : ℕ} (hv : v.toNat < 2 ^ 240) (ht : t < 65536) :
    keyOf v t <<< 5 &&& 2097120#256 = BitVec.ofNat 256 t <<< 5 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, keyOf_toNat hv ht,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    show 2097120 % 2 ^ 256 = 2097120 from rfl, and_split 5,
    show 2097120 % 2 ^ 5 = 0 from rfl, Nat.and_zero,
    show 2097120 / 2 ^ 5 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Keys of different places differ. -/
theorem keyOf_inj {v v' : Word} {t t' : ℕ} (hv : v.toNat < 2 ^ 240) (ht : t < 65536)
    (hv' : v'.toNat < 2 ^ 240) (ht' : t' < 65536) (h : keyOf v t = keyOf v' t') : t = t' := by
  have := congrArg BitVec.toNat h
  rw [keyOf_toNat hv ht, keyOf_toNat hv' ht'] at this
  omega

/-- A flag kept through a check. -/
theorem and_bool {a : Word} {b : Bool} (h : a &&& Evm.bool b ≠ 0) : a ≠ 0 ∧ b = true := by
  cases b
  · exact absurd (show a &&& 0#256 = 0 from BitVec.and_zero) h
  · exact ⟨fun ha => h (by rw [ha]; exact BitVec.zero_and), rfl⟩

/-- The address of entry `k` in an array of stride `s`, starting at the data. -/
def slotAt (p : Word) (s k : ℕ) : Word := p + BitVec.ofNat 256 (s * k)

theorem slotAt_succ (p : Word) (s k : ℕ) :
    slotAt p s k + BitVec.ofNat 256 s = slotAt p s (k + 1) := by
  rw [slotAt, slotAt, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

theorem slotAt_toNat {p : Word} {s k : ℕ} (h : p.toNat + s * k < 2 ^ 256) :
    (slotAt p s k).toNat = p.toNat + s * k :=
  toNat_addLit h

theorem slotAt_shl (p : Word) (lg i : ℕ) :
    p + BitVec.ofNat 256 i <<< lg = slotAt p (2 ^ lg) i := by
  have hp : BitVec.twoPow 256 lg = BitVec.ofNat 256 (2 ^ lg) :=
    BitVec.eq_of_toNat_eq (BitVec.toNat_twoPow _ _)
  rw [slotAt, BitVec.shiftLeft_eq_mul_twoPow, hp, Nat.mul_comm, BitVec.ofNat_mul]

theorem slotAt_shl_word (p i : Word) (lg : ℕ) :
    p + i <<< lg = slotAt p (2 ^ lg) i.toNat := by
  rw [← slotAt_shl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The range check is consumed after both passes. Even before that, the high 240 bits
of a key decode to the low 240 bits of the input index. -/
def index240 (v : Word) : Word := v <<< 16 >>> 16

theorem index240_lt (v : Word) : (index240 v).toNat < 2 ^ 240 := by
  have := (v <<< 16).isLt
  rw [index240, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem index240_eq {v : Word} (h : v.toNat < 2 ^ 240) : index240 v = v := by
  apply BitVec.eq_of_toNat_eq
  rw [index240, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  omega

theorem keyOf_index240 (v : Word) (i : ℕ) : keyOf (index240 v) i = keyOf v i := by
  suffices h : index240 v <<< 16 = v <<< 16 by rw [keyOf, keyOf, h]
  apply BitVec.eq_of_toNat_eq
  rw [index240, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

/-- Each key comes from a query, and every query has a key. -/
structure Keys (m : Machine) (base : Word) (n : ℕ) (a : ℕ → Word) : Prop where
  fromQuery : ∀ k, k < n → ∃ t, t < n ∧ m.load (slotAt base 32 k) = keyOf (a t) t
  hasKey : ∀ t, t < n → ∃ k, k < n ∧ m.load (slotAt base 32 k) = keyOf (a t) t

private theorem keyOffset {base : Word} {lo hi : ℕ} (h : base.toNat + 32 * hi < 2 ^ 256)
    (hl : lo ≤ hi) :
    (slotAt base 32 hi - slotAt base 32 lo).toNat = 32 * (hi - lo) := by
  rw [BitVec.toNat_sub, slotAt_toNat h, slotAt_toNat (by omega)]
  omega

private theorem keyMid {base : Word} {lo hi : ℕ} (h : base.toNat + 32 * hi < 2 ^ 256)
    (hl : lo ≤ hi) :
    slotAt base 32 lo + ((slotAt base 32 hi - slotAt base 32 lo) >>> 1 &&&
      57896044618658097711785492504343953926634992332820282019728792003956564819936#256) =
      slotAt base 32 (lo + (hi - lo) / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, slotAt_toNat (by omega), slotAt_toNat (by omega), BitVec.toNat_and,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, keyOffset h hl,
    show (57896044618658097711785492504343953926634992332820282019728792003956564819936#256 :
      Word).toNat = 2 ^ 255 - 2 ^ 5 from rfl,
    and_split 5, show (2 ^ 255 - 2 ^ 5) % 2 ^ 5 = 0 from by decide, Nat.and_zero,
    show (2 ^ 255 - 2 ^ 5) / 2 ^ 5 = 2 ^ 250 - 1 from by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

private def putKey (m : Machine) (base key : Word) (i s : ℕ) : Machine :=
  (m.write (slotAt base 32 s + 32#256).toNat
    (readBytes m.memory (slotAt base 32 s).toNat
      (slotAt base 32 i - slotAt base 32 s).toNat)).store (slotAt base 32 s) key

private theorem putKey_read {base : Word} {i s t : ℕ}
    (m : Machine) (key : Word) (hb : base.toNat + 32 * (i + 1) < 2 ^ 256)
    (hs : s ≤ i) (ht : t ≤ i) :
    (putKey m base key i s).load (slotAt base 32 t) =
      if t < s then m.load (slotAt base 32 t) else
      if t = s then key else m.load (slotAt base 32 (t - 1)) := by
  have ns : (slotAt base 32 s).toNat = base.toNat + 32 * s := slotAt_toNat (by omega)
  have ns' : (slotAt base 32 s + 32#256).toNat = base.toNat + 32 * s + 32 := by
    rw [toNat_addLit (by omega), ns]
  have nt : (slotAt base 32 t).toNat = base.toNat + 32 * t := slotAt_toNat (by omega)
  unfold putKey
  by_cases h1 : t < s
  · rw [ite_eq_left h1, Machine.load_store_ne _ _ (by omega), Machine.load_write_ne _ _ (by omega)]
  by_cases h2 : t = s
  · rw [ite_eq_right h1, ite_eq_left h2, h2, Machine.load_store]
  rw [ite_eq_right h1, ite_eq_right h2, Machine.load_store_ne _ _ (by omega),
    keyOffset (by omega) hs]
  refine Machine.load_congr fun j hj => ?_
  rw [Machine.byte_write, ns, ns', nt, readBytes_length, ite_eq_left (by omega), getD_readBytes,
    ite_eq_left (by omega), slotAt_toNat (by omega)]
  exact congrArg (byteAt m.memory) (by omega)

private theorem putKey_keys {m : Machine} {base : Word} {i s : ℕ} {a : ℕ → Word}
    (hb : base.toNat + 32 * (i + 1) < 2 ^ 256) (hs : s ≤ i) (h : Keys m base i a) :
    Keys (putKey m base (keyOf (a i) i) i s) base (i + 1) a := by
  constructor
  · intro t ht
    rw [putKey_read _ _ hb hs (by omega)]
    split
    · obtain ⟨t', ht', e⟩ := h.fromQuery t (by omega)
      exact ⟨t', by omega, e⟩
    split
    · exact ⟨i, by omega, rfl⟩
    · obtain ⟨t', ht', e⟩ := h.fromQuery (t - 1) (by omega)
      exact ⟨t', by omega, e⟩
  · intro t ht
    by_cases hti : t = i
    · refine ⟨s, by omega, ?_⟩
      rw [putKey_read _ _ hb hs hs, ite_eq_right (by omega), ite_eq_left rfl, hti]
    obtain ⟨k, hk, e⟩ := h.hasKey t (by omega)
    by_cases hks : k < s
    · refine ⟨k, by omega, ?_⟩
      rw [putKey_read _ _ hb hs (by omega), ite_eq_left hks, e]
    · refine ⟨k + 1, by omega, ?_⟩
      rw [putKey_read _ _ hb hs (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.add_sub_cancel, e]

private theorem putKey_frame {base : Word} {i s : ℕ} (m : Machine) (key : Word)
    (hb : base.toNat + 32 * (i + 1) < 2 ^ 256) (hs : s ≤ i) :
    ∀ b, (b < base.toNat ∨ base.toNat + 32 * (i + 1) ≤ b) →
      (putKey m base key i s).byte b = m.byte b := by
  intro b h
  have ns : (slotAt base 32 s).toNat = base.toNat + 32 * s := slotAt_toNat (by omega)
  have ns' : (slotAt base 32 s + 32#256).toNat = base.toNat + 32 * s + 32 := by
    rw [toNat_addLit (by omega), ns]
  rw [putKey, Machine.byte_store_ne _ _ (by omega),
    Machine.byte_write_ne _ _ (by rw [readBytes_length, keyOffset (by omega) hs]; omega)]

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

set_option maxHeartbeats 1200000 in
/-- `sortKeys` reads its first word unconditionally. On empty input the extra store is still
at the free pointer and cannot change any earlier byte. -/
theorem usr_sortKeys_spec {base source count limit : Word} {Q : List Word → Machine → Prop}
    (hsrc : source.toNat + 32 * count.toNat ≤ base.toNat)
    (hcount : count.toNat < 65536)
    (h : ∀ m' inR, base.toNat + 32 ≤ 2 ^ 32 →
      Keys m' base count.toNat (fun t => index240 (m.load (slotAt source 32 t))) →
      (inR ≠ 0#256 → ∀ t, t < count.toNat → m.load (slotAt source 32 t) < limit) →
      (∀ b, (b < base.toNat ∨ base.toNat + 32 * max count.toNat 1 ≤ b) → m'.byte b = m.byte b) →
      Q [inR] m') :
    SCall R env usr_sortKeys [base, source, count, limit] m Q := by
  refine SCall.intro ?_
  simp only [usr_sortKeys, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  have hb := tooFar32 (p := base) (by assumption)
  have hbase : base.toNat + 32 * count.toNat < 2 ^ 256 := by omega
  let a := fun t => index240 (m.load (slotAt source 32 t))
  have ek : (m.store base (m.load source <<< 16)).load (slotAt base 32 0) = keyOf (a 0) 0 := by
    unfold a
    rw [keyOf_index240]
    simp [keyOf, slotAt, Machine.load_store]
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (i : ℕ) (inR v w7 w8 w9 w10 w11 w12 w13 : Word),
      l = [base, source, count, limit, inR, v, BitVec.ofNat 256 i, w7, w8, w9, w10, w11, w12,
        w13] ∧ 0 < i ∧ i ≤ max count.toNat 1 ∧ Keys m' base i a ∧
      (inR ≠ 0#256 → ∀ t, t < i → m.load (slotAt source 32 t) < limit) ∧
      (∀ b, (b < base.toNat ∨ base.toNat + 32 * i ≤ b) → m'.byte b = m.byte b))
    ⟨1, _, _, _, _, _, _, _, _, _, rfl, by decide, by omega, ⟨?_, ?_⟩, ?_, ?_⟩ ?_
  · intro t ht
    exact ⟨0, by decide, by rw [show t = 0 from by omega]; exact ek⟩
  · intro t ht
    exact ⟨0, by decide, by rw [show t = 0 from by omega]; exact ek⟩
  · intro hl t ht
    rw [show t = 0 from by omega, slotAt, Nat.mul_zero, BitVec.add_zero]
    exact decide_eq_true_iff.mp (bool_ne_zero.mp hl)
  · intro b hb
    exact Machine.byte_store_ne _ _ (by omega)
  rintro l m' ⟨i, inR, v, w7, w8, w9, w10, w11, w12, w13, rfl, hi, hic, hkeys, hin, hfr⟩
  have ni : (BitVec.ofNat 256 i).toNat = i := by
    have := count.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  yul_run
  · yul_vars
    rename_i hone
    exact absurd hone (by decide)
  · yul_vars
    rename_i hone hdone
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ni]
      at hdone
    have he : i = max count.toNat 1 := by omega
    rw [he] at hfr
    refine h m' inR hb ?_ (fun hn t ht => hin hn t (by omega)) hfr
    by_cases hc : count.toNat = 0
    · rw [hc]
      exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · rwa [show count.toNat = i from by omega]
  yul_vars
  subst_vars
  rename_i base hgo _ _
  rw [bool_bool_zero, decide_eq_true_iff, BitVec.lt_def, ni] at hgo
  have hval : m'.load (source + BitVec.ofNat 256 i <<< 5) = m.load (slotAt source 32 i) := by
    rw [slotAt_shl]
    have e : (slotAt source 32 i).toNat = source.toNat + 32 * i := slotAt_toNat (by omega)
    change m'.load (slotAt source 32 i) = _
    exact Machine.load_congr fun b hb => hfr _ (Or.inl (by omega))
  have hkey : m.load (slotAt source 32 i) <<< 16 ||| BitVec.ofNat 256 i = keyOf (a i) i :=
    (keyOf_index240 _ _).symm
  rw [hval, hkey, show base + BitVec.ofNat 256 i <<< 5 = slotAt base 32 i from slotAt_shl base 5 i]
  let inR' := inR &&& Evm.bool (decide (m.load (slotAt source 32 i) < limit))
  have hok : inR' ≠ 0#256 → ∀ t, t < i + 1 → m.load (slotAt source 32 t) < limit := by
    intro hn t ht
    obtain ⟨h1, h2⟩ := and_bool hn
    by_cases hti : t = i
    · rw [hti]
      exact decide_eq_true_iff.mp h2
    · exact hin h1 t (by omega)
  refine SExecs.loop ?_
  refine STurns.inv (fun l m'' => ∃ (lo hi : ℕ) (x y : Word),
    l = [base, source, count, limit, inR', m.load (slotAt source 32 i), BitVec.ofNat 256 i,
      BitVec.ofNat 256 i <<< 5, keyOf (a i) i, slotAt base 32 i, slotAt base 32 lo, slotAt base 32 hi,
      x, y] ∧ lo ≤ hi ∧ hi ≤ i ∧ m'' = m')
    ⟨0, i, w12, w13, by simp [inR', slotAt], Nat.zero_le _, Nat.le_refl _, rfl⟩ ?_
  rintro l m'' ⟨lo, hi, x, y, rfl, hlo, hhi, hm⟩
  subst m''
  have nl : (slotAt base 32 lo).toNat = base.toNat + 32 * lo := slotAt_toNat (by omega)
  have nh : (slotAt base 32 hi).toNat = base.toNat + 32 * hi := slotAt_toNat (by omega)
  yul_run
  · yul_vars
    rename_i vi _ _ _ _ hvi
    subst vi
    rw [← BitVec.ofNat_add]
    have hs : lo ≤ i := by omega
    have hb : base.toNat + 32 * (i + 1) < 2 ^ 256 := by omega
    refine fun _ => ⟨i + 1, _, _, _, _, _, _, _, _, _, rfl, by omega, by omega,
      putKey_keys hb hs hkeys, hok, fun b h => ?_⟩
    exact (putKey_frame m' _ hb hs b h).trans (hfr b (by omega))
  · yul_vars
    rename_i mid cmp up _ hmid _ _ _ hup
    subst up mid
    rw [keyMid (by omega) hlo]
    exact fun _ => ⟨lo, lo + (hi - lo) / 2, _, cmp, rfl, by omega, by omega, trivial⟩
  yul_vars
  rename_i mid cmp low hlt hmid _ _ _ hlow
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, nl, nh] at hlt
  subst low mid
  rw [keyMid (by omega) hlo, slotAt_succ]
  exact fun _ => ⟨lo + (hi - lo) / 2 + 1, hi, _, cmp, rfl, by omega, hhi, trivial⟩

end ZkEvm
