module

public import ZkEvm.Reader

@[expose] public section

/-!
# The contracts' absorbing

What the transcript library absorbs besides single elements. Bytes: of the calldata
(`fun_observeBytesCalldata_spec`) and of an array in memory (`fun_observeBytes_spec`), copied
past those absorbed. Elements: the eight of a digest (`fun_observeDigest_spec`), and those of an
array, each checked to be in range and written as four bytes to a new byte array that is then
absorbed (`fun_observe_spec`): the Lean verifier's `absorb`.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The place of an element of an array of eight, its index below eight. -/
theorem index_static_spec {p i : Word} {Q : List Word → Machine → Prop}
    (h : i.toNat < 8 → Q [p + i <<< 5] m) :
    SCall R env memory_array_index_access_uint256 [p, i] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_uint256, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- The Lean verifier's state after elements are absorbed, one by one. -/
theorem foldl_absorbed : ∀ (xs : List F) (s : KState), xs ≠ [] →
    xs.foldl (fun s x => absorbed x s) s =
      { s with input := s.input ++ xs.flatMap leBytes, remaining := 0 }
  | [], _, h => absurd rfl h
  | [x], s, _ => by simp [absorbed]
  | x :: y :: xs, s, _ => by
    rw [List.foldl_cons, foldl_absorbed (y :: xs) _ (List.cons_ne_nil _ _)]
    simp [absorbed, List.append_assoc]

/-- The Lean verifier's `absorb` of elements, one at least. -/
theorem runK_absorb {xs : List F} (h : xs ≠ []) (s : KState) :
    runK (absorb xs) s =
      some ((), { s with input := s.input ++ xs.flatMap leBytes, remaining := 0 }) := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- `observeBytesCalldata`: bytes of the calldata absorbed. -/
theorem fun_observeBytesCalldata_spec (henv : env.self.funs = funs) {self off len start n : Word}
    {s : KState} {Q : List Word → Machine → Prop} (hr : KRel m self s)
    (h : ∀ m', KRel m' self { s with
        input := s.input ++ readBytes env.calldata (off + start).toNat n.toNat, remaining := 0 } →
      Step m m' self → Q [] m') :
    SCall R env fun_observeBytesCalldata [self, off, len, start, n] m Q := by
  refine SCall.intro ?_
  simp only [fun_observeBytesCalldata, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine checked_add_spec fun hadd => ?_
  yul_run using henv
  yul_vars
  rename_i w hw
  subst hw
  refine fun_ensureCapacity_spec (hr.chal.setLeft 0#256).1 fun m2 hG => ?_
  yul_run
  yul_vars
  rename_i w _ hw tcp _
  subst hw
  obtain ⟨hK, hS⟩ := absorb_bytes (readBytes env.calldata (off + start).toNat n.toNat) hr
    (readBytes_length _ _ _) hadd hG tcp
  exact h _ hK hS

/-- `observeBytes`: the bytes of an array in memory absorbed. -/
theorem fun_observeBytes_spec (henv : env.self.funs = funs) {self data : Word}
    {s : KState} {Q : List Word → Machine → Prop} (hr : KRel m self s)
    (hd : Held m self data.toNat (data.toNat + 32 + (m.load data).toNat))
    (h : ∀ m', KRel m' self { s with
        input := s.input ++ readBytes m.memory (data.toNat + 32) (m.load data).toNat,
        remaining := 0 } →
      Step m m' self → Q [] m') :
    SCall R env fun_observeBytes [self, data] m Q := by
  refine SCall.intro ?_
  simp only [fun_observeBytes, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine checked_add_spec fun hadd => ?_
  yul_run using henv
  yul_vars
  rename_i w hw
  subst hw
  refine fun_ensureCapacity_spec (hr.chal.setLeft 0#256).1 fun m2 hG => ?_
  yul_run
  yul_vars
  rename_i w _ hw tcp tsrc _
  subst hw
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have hd1 := hd.1
  have a96 : (self + 96#256).toNat = self.toNat + 96 := toNat_addLit (by omega)
  have h0 := (hd.2 data.toNat (Nat.le_refl _) (by omega)).1
  have h31 := (hd.2 (data.toNat + 31) (by omega) (by omega)).1
  have eld : (m.store (self + 96#256) 0#256).load data = m.load data :=
    Machine.load_store_ne _ _ (by omega)
  rw [eld] at hadd hG tcp tsrc ⊢
  have tsrc' := tooFar_iff.mp tsrc
  have a32 : (data + 32#256).toNat = data.toNat + 32 := toNat_addLit (by omega)
  rw [a32] at tsrc' ⊢
  have hL := (hc.setLeft 0#256).1.len
  have htop := hc.top
  have hG' := hG (by rw [hadd, hL]; omega)
  have hS2 : Step m m2 self := (hc.setLeft_step 0#256).trans hG'.step
  have eb : readBytes m2.memory (data.toNat + 32) (m.load data).toNat =
      readBytes m.memory (data.toNat + 32) (m.load data).toNat :=
    Machine.read_congr fun i hi => (hd.step hS2).2 _ (by omega) (by omega)
  rw [eb]
  obtain ⟨hK, hS⟩ := absorb_bytes (readBytes m.memory (data.toNat + 32) (m.load data).toNat) hr
    (readBytes_length _ _ _) hadd hG tcp
  exact h _ hK hS

/-- `observeDigest`: eight elements of an array in memory, each in range, absorbed. -/
theorem fun_observeDigest_spec (henv : env.self.funs = funs) {st d : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hr : KRel m (m.load st) s)
    (hst : Held m (m.load st) st.toNat (st.toNat + 32))
    (hd : Held m (m.load st) d.toNat (d.toNat + 256))
    (h : ∀ m' (xs : List F), xs.length = 8 →
      (∀ j, j < 8 → m.load (d + BitVec.ofNat 256 j <<< 5) = BitVec.ofNat 256 (xs.getD j 0).val) →
      KRel m' (m.load st) { s with input := s.input ++ xs.flatMap leBytes, remaining := 0 } →
      Step m m' (m.load st) → Q [] m') :
    SCall R env fun_observeDigest [st, d] m Q := by
  refine SCall.intro ?_
  simp only [fun_observeDigest, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (xs : List F) (v3 : Word),
      l = [st, d, BitVec.ofNat 256 xs.length, v3] ∧ xs.length ≤ 8 ∧
      (∀ j, j < xs.length →
        m.load (d + BitVec.ofNat 256 j <<< 5) = BitVec.ofNat 256 (xs.getD j 0).val) ∧
      KRel m1 (m.load st) (xs.foldl (fun s x => absorbed x s) s) ∧ Step m m1 (m.load st))
    ⟨[], _, rfl, by decide, fun j hj => absurd hj (Nat.not_lt_zero _), hr, Step.refl _ _⟩ ?_
  rintro l m1 ⟨xs, v3, rfl, hi, hel, hr1, hst1⟩
  have c8 : (8#256 : Word).toNat = 8 := rfl
  yul_run using henv
  · yul_vars
    have hz : Evm.bool (decide (BitVec.ofNat 256 xs.length < 8#256)) = 0 := by
      with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, toNat_ofNat_small (by omega)] at hz
    have h8 : xs.length = 8 := by omega
    refine h m1 xs h8 (fun j hj => hel j (by omega)) ?_ hst1
    rw [← foldl_absorbed xs s (fun h0 => by rw [h0] at h8; exact absurd h8 (by decide))]
    exact hr1
  · yul_vars
    rename_i w hlt _ hw
    subst hw
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, toNat_ofNat_small (by omega)] at hlt
    have hdf := hd.1
    have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
    refine index_static_spec fun _ => ?_
    yul_run using henv
    yul_vars
    rw [Held.load hst hst1]
    have ep : (d + BitVec.ofNat 256 xs.length <<< 5).toNat = d.toNat + 32 * xs.length := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        toNat_ofNat_small (by omega)]
      omega
    have eload : m1.load (d + BitVec.ofNat 256 xs.length <<< 5) =
        m.load (d + BitVec.ofNat 256 xs.length <<< 5) :=
      load_kept fun i h1 h2 => (hd.step hst1).2 i (by omega) (by omega)
    refine fun_observeBase_spec henv hr1 fun m2 x hx hK hS => ?_
    yul_run
    yul_vars
    rename_i w2 hw2
    subst hw2
    refine fun _ => ⟨xs ++ [x], _, by rw [List.length_append, List.length_singleton,
      BitVec.ofNat_add], by rw [List.length_append, List.length_singleton]; omega,
      fun j hj => ?_, ?_, hst1.trans hS⟩
    · rw [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · rw [List.getD_append _ _ _ _ hj']; exact hel j hj'
      · rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self, ← eload]
        exact hx
    · rw [List.foldl_append]
      exact hK

/-- The size of a byte array's allocation. -/
theorem alloc_size_string_spec {n : Word} {Q : List Word → Machine → Prop}
    (h : n.toNat < 2 ^ 64 →
      Q [(n + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) + 32#256] m) :
    SCall R env array_allocation_size_string [n] m Q := by
  refine SCall.intro ?_
  simp only [array_allocation_size_string, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at hz
  exact h (Nat.lt_succ_of_le hz)

/-- The word `observe` stores for an element: its four bytes, the least significant first, at the
top. -/
def obsWord (v : Word) : Word :=
  (((v <<< 24 &&& 4278190080#256) ||| (v <<< 8 &&& 16711680#256)) |||
    ((v >>> 8 &&& 65280#256) ||| v >>> 24)) <<< 224

/-- It is the word `observeBase` stores, for a value below `2^32`. -/
theorem obsWord_eq {v : Word} (h : v.toNat < 2 ^ 32) : obsWord v = leWord v := by
  have e : v >>> 24 = v >>> 24 &&& 255#256 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (255#256 : Word).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    omega
  rw [obsWord, leWord, ← BitVec.or_assoc, ← e]

/-- A new allocation at the free memory pointer: the pointer raised, the memory below kept. -/
theorem alloc_above {m : Machine} {nf len : Word} (zs : List UInt8) (hf : 128 ≤ free m)
    (hp : free m + 32 < 2 ^ 256) :
    free (((m.store (64#256) nf).store (m.load 64#256) len).write (m.load 64#256 + 32#256).toNat
      zs) = nf.toNat ∧ ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) →
      (((m.store (64#256) nf).store (m.load 64#256) len).write (m.load 64#256 + 32#256).toNat
        zs).byte i = m.byte i := by
  have hfm : free m = (m.load 64#256).toNat := rfl
  have c64 := c64
  rw [hfm] at hf hp
  have e32 : (m.load 64#256 + 32#256).toNat = (m.load 64#256).toNat + 32 := toNat_addLit hp
  refine ⟨?_, fun i hi hn => ?_⟩
  · show ((((m.store (64#256) nf).store (m.load 64#256) len).write _ zs).load 64#256).toNat = _
    rw [Machine.load_write_ne _ _ (Or.inl (by omega)), Machine.load_store_ne _ _ (by omega),
      Machine.load_store]
  · rw [hfm] at hi
    rw [Machine.byte_write_ne _ _ (Or.inl (by omega)), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]

/-- `observe`: the elements of an array in memory, each in range, absorbed; none for an empty
array. -/
theorem fun_observe_spec (henv : env.self.funs = funs) {st arr : Word} {s : KState} {ws : List Word} {Q : List Word → Machine → Prop}
    (hr : KRel m (m.load st) s) (hst : Held m (m.load st) st.toNat (st.toNat + 32))
    (ha : Arr m arr ws) (hah : Held m (m.load st) arr.toNat (arr.toNat + 32 + 32 * ws.length))
    (h : ∀ m' (xs : List F), ws = xs.map (fun x => BitVec.ofNat 256 x.val) → ∀ s',
      runK (absorb xs) s = some ((), s') → KRel m' (m.load st) s' → Step m m' (m.load st) →
      Q [] m') :
    SCall R env fun_observe [st, arr] m Q := by
  refine SCall.intro ?_
  simp only [fun_observe, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  · yul_vars
    rename_i w _ hw hz
    subst hw
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    have hws : ws = [] := List.length_eq_zero_iff.mp (by rw [← ha.1, hz]; rfl)
    subst hws
    exact h m [] rfl s rfl hr (Step.refl _ _)
  · yul_vars
    rename_i n v3 v4 w hw _ hn hnz hv3 _ hv4 _
    subst hw
    subst hv4
    subst hv3
    subst hn
    refine alloc_size_string_spec fun hsz => ?_
    intro w hw
    subst hw
    yul_run using henv
    yul_vars
    refine finalize_allocation_spec fun hA hB => ?_
    replace hA : _ < 2 ^ 64 := Nat.lt_succ_of_le hA
    yul_run using henv
    yul_vars
    refine alloc_size_string_spec fun _ => ?_
    yul_run using henv
    yul_vars
    rename_i t4 _ _ _ _
    clear t4
    subst_vars
    have hlenN := ha.1
    have hN := ha.2.1
    have hel := ha.2.2
    have hc := hr.chal
    have hlo := hc.lo
    have hhi := hc.hi
    have hfm : free m = (m.load 64#256).toNat := rfl
    have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
    have e5 : (m.load arr <<< 5).toNat = 32 * ws.length := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hlenN]; omega
    have eend : (arr + m.load arr <<< 5 + 32#256).toNat = arr.toNat + 32 * ws.length + 32 := by
      rw [toNat_addLit (by rw [BitVec.toNat_add, e5]; omega), BitVec.toNat_add, e5]; omega
    have e3 : (m.load arr <<< 2).toNat = 4 * ws.length := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hlenN]; omega
    generalize m.load arr <<< 2 = v3 at *
    have e4 : (v3 + 28#256).toNat = 4 * ws.length + 28 := by rw [toNat_addLit (by omega), e3]
    generalize v3 + 28#256 = v4 at *
    have er := round31 (n := v4) (by omega)
    rw [e4] at er
    generalize (v4 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) = r at *
    have eR : (r + 32#256).toNat = (4 * ws.length + 59) / 32 * 32 + 32 := by
      rw [toNat_addLit (by omega), er]
    generalize r + 32#256 = sz at *
    have er2 := round31 (n := sz) (by omega)
    rw [eR] at er2
    generalize (sz + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) = r2 at *
    have enf : (m.load 64#256 + r2).toNat = free m + ((4 * ws.length + 59) / 32 * 32 + 32) := by
      have e := BitVec.toNat_add (m.load 64#256) r2
      omega
    generalize m.load 64#256 + r2 = nf at *
    have e32 : (m.load 64#256 + 32#256).toNat = free m + 32 := toNat_addLit (by omega)
    obtain ⟨hf0, hk0⟩ := alloc_above (m := m) (nf := nf) (len := v4)
      (readBytes env.calldata (BitVec.ofNat 256 env.calldata.size).toNat
        (sz + 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat) (by omega) (by omega)
    generalize ((m.store (64#256) nf).store (m.load 64#256) v4).write _ _ = m0 at hf0 hk0 ⊢
    have hah1 := hah.1
    have earr : m0.load arr = m.load arr := load_kept fun i h1 h2 =>
      hk0 i (by omega) (hah.2 i (by omega) (by omega)).2.1
    rw [earr]
    refine SExecs.loop ?_
    refine STurns.inv (fun l m1 => ∃ (k : ℕ) (bad dst src v14 : Word),
        l = [st, arr, m.load arr, v3, v4, m.load 64#256, sz, m.load 64#256, sz,
          m.load 64#256 + 32#256, bad, dst, src, arr + m.load arr <<< 5 + 32#256, v14] ∧
        k ≤ ws.length ∧ src.toNat = arr.toNat + 32 + 32 * k ∧ dst.toNat = free m + 32 + 4 * k ∧
        free m1 = nf.toNat ∧ (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m1.byte i = m.byte i) ∧
        (bad = 0 → ∀ j, j < k → (ws.getD j 0).toNat < P) ∧
        readBytes m1.memory (free m + 32) (4 * k) =
          (ws.take k).flatMap fun w => (bytesOfWord (obsWord w)).take 4)
      ⟨0, _, _, _, _, rfl, Nat.zero_le _, toNat_addLit (by omega), e32, hf0, hk0,
        fun _ j hj => absurd hj (Nat.not_lt_zero _), rfl⟩ ?_
    rintro l m1 ⟨k, bad, dst, src, v14, rfl, hk, hsrc, hdst, hf1, hk1, hbad, hby⟩
    have c64 := c64
    have hq := elem_toNat (p := arr) (j := k)
    yul_run using henv
    · yul_vars
      rename_i hx _ hb0 _
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hsrc, eend] at hx
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
        not_not] at hb0
      rw [bool_eq_zero, decide_eq_false_iff_not] at hnz
      obtain rfl : k = ws.length := by omega
      have hcan := hbad hb0
      rw [List.take_length] at hby
      have hcan' : ∀ w ∈ ws, w.toNat < P := fun w hw => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        have := hcan j hj
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
      have ew : ∀ w ∈ ws, BitVec.ofNat 256 (natToF w.toNat).val = w := fun w hw => by
        rw [show (natToF w.toNat).val = w.toNat from Nat.mod_eq_of_lt (hcan' w hw)]
        exact (word_eq_ofNat rfl).symm
      have hne : ws.map (fun w => natToF w.toNat) ≠ [] := fun h0 =>
        hnz (BitVec.eq_of_toNat_eq (by rw [hlenN, ← List.length_map (as := ws), h0]; rfl))
      have hk2 : ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) →
          (m1.store (m.load 64#256) v3).byte i = m.byte i :=
        fun i hi hn => (Machine.byte_store_ne _ _ (by omega)).trans (hk1 i hi hn)
      have hf2 : free (m1.store (m.load 64#256) v3) = nf.toNat :=
        (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans hf1
      obtain ⟨hK2, hS2, hI2⟩ := hr.above hk2 (by rw [hf2, enf]; omega)
      have hst1 := hst.1
      have hst2 : (m1.store (m.load 64#256) v3).load st = m.load st := load_kept fun i h1 h2 =>
        hk2 i (by omega) (hst.2 i h1 h2).2.1
      have el : (m1.store (m.load 64#256) v3).load (m.load 64#256) = v3 := Machine.load_store _ _ _
      have hbx : (ws.flatMap fun w => (bytesOfWord (obsWord w)).take 4) =
          (ws.map fun w => natToF w.toNat).flatMap leBytes := by
        simp only [List.flatMap_def, List.map_map]
        refine congrArg List.flatten (List.map_congr_left fun w hw => ?_)
        have hl := leWord_bytes (natToF w.toNat)
        rw [ew w hw] at hl
        rw [obsWord_eq (lt_trans (hcan' w hw) (by decide))]
        exact hl
      have hread : readBytes (m1.store (m.load 64#256) v3).memory ((m.load 64#256).toNat + 32)
          (4 * ws.length) = (ws.map fun w => natToF w.toNat).flatMap leBytes :=
        (Machine.read_congr fun i hi => Machine.byte_store_ne _ _ (by omega)).trans
          (hby.trans hbx)
      rw [hst2]
      refine fun_observeBytes_spec henv hK2 ⟨?_, fun i h1 h2 => ⟨?_, ?_, fun hb => ?_⟩⟩
        fun m' hK' hS' => ?_
      · rw [el, e3, hf2, enf]; omega
      · omega
      · omega
      · exact absurd (hI2 i hb) (by omega)
      · rw [el, e3, hread] at hK'
        yul_run
        refine h m' (ws.map fun w => natToF w.toNat) ?_ _ (runK_absorb hne s) hK' (hS2.trans hS')
        rw [List.map_map]
        exact ((List.map_congr_left fun w hw => ew w hw).trans (List.map_id ws)).symm
    · yul_vars
      rename_i w14 wbad wsrc wdst hx tsrc h14 hbd tdst hs hd
      subst hd
      subst hs
      subst hbd
      subst h14
      rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hsrc, eend] at hx
      have hkn : k < ws.length := by omega
      have tdst' := tooFar_iff.mp tdst
      have hq' := hq (by omega)
      have e14 : m1.load src = ws.getD k 0 := by
        rw [← hel k hkn, show src = arr + BitVec.ofNat 256 k <<< 5 + 32#256 from
          BitVec.eq_of_toNat_eq (by rw [hsrc, hq']; omega)]
        exact load_kept fun i h1 h2 => hk1 i (by omega) (hah.2 i (by omega) (by omega)).2.1
      refine fun _ => ⟨k + 1, _, _, _, _, rfl, by omega, ?_, ?_, ?_, fun i hi hn => ?_,
        fun hb0 j hj => ?_, ?_⟩
      · rw [toNat_addLit (by omega), hsrc]; omega
      · rw [toNat_addLit (by omega), hdst]; omega
      · exact (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans hf1
      · exact (Machine.byte_store_ne _ _ (by omega)).trans (hk1 i hi hn)
      · obtain ⟨hb, hfl⟩ := BitVec.or_eq_zero_iff.mp hb0
        replace hfl : Evm.bool _ = 0 := hfl
        rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
          not_not, BitVec.lt_def, e14] at hfl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hbad hb j hj'
        · exact hfl
      · have hA : readBytes (m1.store dst (obsWord (m1.load src))).memory (free m + 32) (4 * k) =
            readBytes m1.memory (free m + 32) (4 * k) :=
          Machine.read_congr fun i hi => Machine.byte_store_ne _ _ (by omega)
        have hB : readBytes (m1.store dst (obsWord (m1.load src))).memory (free m + 32 + 4 * k) 4 =
            (bytesOfWord (obsWord (ws.getD k 0))).take 4 := by
          rw [← hdst, ← readBytes_take _ _ (show 4 ≤ 32 by decide), Machine.read_store, e14]
        have hT : ((ws.take (k + 1)).flatMap fun w => (bytesOfWord (obsWord w)).take 4) =
            ((ws.take k).flatMap fun w => (bytesOfWord (obsWord w)).take 4) ++
              (bytesOfWord (obsWord (ws.getD k 0))).take 4 := by
          rw [List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem hkn,
            Option.toList_some, List.flatMap_singleton, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hkn, Option.getD_some]
        show readBytes (m1.store dst (obsWord (m1.load src))).memory (free m + 32) (4 * k + 4) = _
        rw [readBytes_add, hA, hB, hby, hT]

end ZkEvm
