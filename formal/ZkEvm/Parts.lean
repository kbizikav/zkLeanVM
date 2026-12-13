module

public import ZkEvm.Table
public import ZkEvm.Eq
public import ZkLeanVM.Terminal.Bytes

@[expose] public section

/-!
# Small parts of the contracts

The constants of the tables (`groups`, `columns`), the word `storeForm` stores (`spreadLo`), the
list the AIR's constraints are put in (`Evl`: `_zero` adds a value, `_bus` a multiplicity and a
fingerprint, `_finish` gives the list when it is full), LogUp's fingerprint, and the digest of
eight limbs of 30 bits (`pack4`); and the arrays the statements are built of: `consecutive`,
`single`, `slice`, an element's coefficients put in an array (`appendExtension`) or matched against
one (`matchPublicMemoryExtension`), a claim's point and value as base-field values
(`flattenClaim`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- `bool_eq_zero`, the zero written as a literal word. -/
theorem bool_eq_zero' {b : Bool} : Evm.bool b = 0#256 ↔ b = false := bool_eq_zero

/-- `groups`: 2 for kind 3, 5 for kind 4, else 1. -/
theorem fun_groups_spec {k : Word} {Q : List Word → Machine → Prop}
    (h : Q [if k = 3#256 then 2#256 else if k = 4#256 then 5#256 else 1#256] m) :
    SCall R env fun_groups [k] m Q := by
  refine SCall.intro ?_
  simp only [fun_groups, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  all_goals yul_vars
  · rename_i h3 h3n h4 h4n _ _
    subst_vars
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at h3n h4n
    simp only [h3n, h4n, ↓reduceIte] at h
    exact h
  · rename_i h3 h3n h4 h4n _ _
    subst_vars
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at h3n
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not]
      at h4n
    simp only [h4n, ↓reduceIte] at h
    exact h
  · rename_i h3 h3n _
    subst_vars
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not]
      at h3n
    simp only [h3n, ↓reduceIte] at h
    exact h

/-- `storeForm` stores a word's first four lanes, 64 bits apart. -/
theorem fun_storeForm_spec {p b : Word} {Q : List Word → Machine → Prop}
    (h : Q [] (m.store p (spreadLo b))) : SCall R env fun_storeForm [p, b] m Q := by
  refine SCall.intro ?_
  simp only [fun_storeForm, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  exact h

/-- An evaluator in the memory: an array of `cap` places, of which the first are filled, and
the count of those. -/
structure Evl (m : Machine) (e V : Word) (cap : ℕ) (vals : List Word) : Prop where
  ptr : m.load e = V
  len : (m.load V).toNat = cap
  idx : m.load (e + 32#256) = BitVec.ofNat 256 vals.length
  fits : V.toNat + 32 + 32 * cap < 2 ^ 64 ∧ e.toNat + 64 < 2 ^ 64
  apart : e.toNat + 64 ≤ V.toNat ∨ V.toNat + 32 + 32 * cap ≤ e.toNat
  le : vals.length ≤ cap
  elems : Elems m V vals

/-- `_finish` gives the list, and reverts unless it is full. -/
theorem fun_finish_spec {e V : Word} {cap : ℕ} {vals : List Word}
    {Q : List Word → Machine → Prop} (hE : Evl m e V cap vals)
    (h : vals.length = cap → Q [V] m) : SCall R env fun_finish [e] m Q := by
  refine SCall.intro ?_
  simp only [fun_finish, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  rename_i w1 w2 _ h1 _ _ heq _ h2
  subst h1 h2
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    hE.idx, hE.ptr] at heq
  rw [hE.ptr]
  refine h ?_
  have e := congrArg BitVec.toNat heq
  rw [hE.len, BitVec.toNat_ofNat] at e
  have := hE.le
  have := hE.fits.1
  omega

/-- `_zero` adds a value to the list (it reverts if the list is full), and writes only the
count and the value's place. -/
theorem fun_zero_spec (henv : env.self.funs = funs) {e V x : Word} {cap : ℕ} {vals : List Word}
    {Q : List Word → Machine → Prop} (hE : Evl m e V cap vals)
    (h : vals.length < cap → ∀ m', Evl m' e V cap (vals ++ [x]) →
      (∀ b, ¬(e.toNat + 32 ≤ b ∧ b < e.toNat + 64) →
        ¬(V.toNat + 32 ≤ b ∧ b < V.toNat + 32 + 32 * cap) → m'.byte b = m.byte b) → Q [] m') :
    SCall R env fun_zero [e, x] m Q := by
  refine SCall.intro ?_
  simp only [fun_zero, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  rename_i w2 w3 w4 _ h2 h3 _ h4
  subst h2 h3 h4
  rw [hE.idx, hE.ptr]
  refine increment_spec fun hinc => ?_
  rw [one_one]
  yul_run using henv
  yul_vars
  refine index_dyn_spec fun hlt => ?_
  rw [one_one]
  yul_run using henv
  obtain ⟨hptr, hlen, hidx, ⟨hfV, hfe⟩, hap, hle, hel⟩ := hE
  have he32 : (e + 32#256).toNat = e.toNat + 32 := toNat_addLit (by omega)
  have hvl : (BitVec.ofNat 256 vals.length : Word).toNat = vals.length :=
    ofNat_toNat_lt (by omega)
  rw [Machine.load_store_ne _ _ (by omega), hlen, hvl] at hlt
  have hq := elem_toNat (p := V) (j := vals.length) (by omega)
  refine h hlt _ ⟨?_, ?_, ?_, ⟨hfV, hfe⟩, hap, ?_, fun j hj => ?_⟩ fun b h1 h2 => ?_
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
    exact hptr
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
    exact hlen
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store, List.length_append,
      List.length_singleton, BitVec.ofNat_add]
  · rw [List.length_append, List.length_singleton]
    omega
  · rw [List.length_append, List.length_singleton] at hj
    by_cases e1 : j = vals.length
    · subst e1
      rw [Machine.load_store, List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
      rfl
    · have hq' := elem_toNat (p := V) (j := j) (by omega)
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
        hel j (by omega), List.getD_append _ _ _ _ (by omega)]
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

/-- An element of an array of extension elements, at its address as one sum. -/
theorem Arr.at {m : Machine} {p : Word} {bs : List EF} (h : Arr m p (bs.map packed)) {j : ℕ}
    (hj : j < bs.length) : m.load (p + BitVec.ofNat 256 (32 * j + 32)) = packed (bs.getD j 0) := by
  rw [← elemAddr, h.2.2 j (by rw [List.length_map]; exact hj), getD_map_packed hj]

/-- LogUp's fingerprint of three values and a domain: `β₀ a + β₁ b + β₂ c + β₁₅ d`. -/
theorem fun_fingerprint_spec (henv : env.self.funs = funs) {a b c dom beta : Word}
    {bs : List EF} {a' b' c' d' : EF} {Q : List Word → Machine → Prop}
    (hB : Arr m beta (bs.map packed)) (hbl : 16 ≤ bs.length)
    (ha : a = packed a') (hb : b = packed b') (hc : c = packed c') (hd : dom = packed d')
    (h : Q [packed (bs.getD 0 0 * a' + bs.getD 1 0 * b' + bs.getD 2 0 * c' +
      bs.getD 15 0 * d')] m) :
    SCall R env fun_fingerprint [a, b, c, dom, beta] m Q := by
  subst ha hb hc hd
  have e0 : m.load (beta + 32#256) = packed (bs.getD 0 0) := hB.at (j := 0) (by omega)
  have e1 : m.load (beta + 64#256) = packed (bs.getD 1 0) := hB.at (j := 1) (by omega)
  have e2 : m.load (beta + 96#256) = packed (bs.getD 2 0) := hB.at (j := 2) (by omega)
  have e15 : m.load (beta + 512#256) = packed (bs.getD 15 0) := hB.at (j := 15) (by omega)
  refine SCall.intro ?_
  simp only [fun_fingerprint, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
  rw [one_one]
  intro _
  rw [e0]
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  intro w6 h6
  subst h6
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_47813_spec fun _ => ?_
  rw [one_one]
  intro _
  rw [e1]
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  yul_run using henv
  yul_vars
  refine usr_addLanes_spec ?_
  rw [one_one, addW_packed]
  intro w7 hw7
  subst hw7
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_47839_spec fun _ => ?_
  rw [one_one]
  intro _
  rw [e2]
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  yul_run using henv
  yul_vars
  refine usr_addLanes_spec ?_
  rw [one_one, addW_packed]
  intro w8 hw8
  subst hw8
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_54313_spec fun _ => ?_
  rw [one_one]
  intro _
  rw [e15]
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  yul_run using henv
  yul_vars
  refine usr_addLanes_spec ?_
  rw [one_one, addW_packed]
  intro w5 hw5
  subst hw5
  yul_run using henv
  yul_vars
  exact h

/-- `columns`: 20 for table 0, 29 for table 1, else 110. -/
theorem fun_columns_spec {t : Word} {Q : List Word → Machine → Prop}
    (h : Q [if t = 0 then 20#256 else if t = 1#256 then 29#256 else 110#256] m) :
    SCall R env fun_columns [t] m Q := by
  refine SCall.intro ?_
  simp only [fun_columns, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  all_goals yul_vars
  · rename_i h0 h0n h1 h1n _ _
    subst_vars
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at h0n h1n
    simp only [h0n, h1n, ↓reduceIte] at h
    exact h
  · rename_i h0 h0n h1 h1n _ _
    subst_vars
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at h0n
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not]
      at h1n
    simp only [h1n, ↓reduceIte] at h
    exact h
  · rename_i h0 h0n _
    subst_vars
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not]
      at h0n
    simp only [h0n, ↓reduceIte] at h
    exact h

/-- `_bus` adds a multiplicity and the fingerprint of three values and a domain. -/
theorem fun_bus_spec (henv : env.self.funs = funs) {e V beta mult dom a b c : Word} {cap : ℕ}
    {vals : List Word} {bs : List EF} {a' b' c' d' : EF} {Q : List Word → Machine → Prop}
    (hE : Evl m e V cap vals) (hB : Arr m beta (bs.map packed)) (hbl : 16 ≤ bs.length)
    (hd1 : beta.toNat + 32 + 32 * bs.length ≤ e.toNat + 32 ∨ e.toNat + 64 ≤ beta.toNat)
    (hd2 : beta.toNat + 32 + 32 * bs.length ≤ V.toNat + 32 ∨
      V.toNat + 32 + 32 * cap ≤ beta.toNat)
    (ha : a = packed a') (hb : b = packed b') (hc : c = packed c') (hd : dom = packed d')
    (h : vals.length + 1 < cap → ∀ m', Evl m' e V cap (vals ++ [mult,
        packed (bs.getD 0 0 * a' + bs.getD 1 0 * b' + bs.getD 2 0 * c' +
        bs.getD 15 0 * d')]) →
      (∀ i, ¬(e.toNat + 32 ≤ i ∧ i < e.toNat + 64) →
        ¬(V.toNat + 32 ≤ i ∧ i < V.toNat + 32 + 32 * cap) → m'.byte i = m.byte i) → Q [] m') :
    SCall R env fun_bus [e, beta, mult, dom, a, b, c] m Q := by
  subst ha hb hc hd
  have hbt := hB.2.1
  rw [List.length_map] at hbt
  refine SCall.intro ?_
  simp only [fun_bus, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  refine fun_zero_spec henv hE fun hlt1 m1 hE1 hk1 => ?_
  have t0 := toNat_addLit (a := beta) (k := 32) (by omega)
  have t1 := toNat_addLit (a := beta) (k := 64) (by omega)
  have t2 := toNat_addLit (a := beta) (k := 96) (by omega)
  have t15 := toNat_addLit (a := beta) (k := 512) (by omega)
  have e0 : m1.load (beta + 32#256) = packed (bs.getD 0 0) := by
    rw [load_kept fun i h1 h2 => hk1 i (by omega) (by omega)]
    exact hB.at (j := 0) (by omega)
  have e1 : m1.load (beta + 64#256) = packed (bs.getD 1 0) := by
    rw [load_kept fun i h1 h2 => hk1 i (by omega) (by omega)]
    exact hB.at (j := 1) (by omega)
  have e2 : m1.load (beta + 96#256) = packed (bs.getD 2 0) := by
    rw [load_kept fun i h1 h2 => hk1 i (by omega) (by omega)]
    exact hB.at (j := 2) (by omega)
  have e15 : m1.load (beta + 512#256) = packed (bs.getD 15 0) := by
    rw [load_kept fun i h1 h2 => hk1 i (by omega) (by omega)]
    exact hB.at (j := 15) (by omega)
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
  rw [one_one]
  intro _
  rw [e0]
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  intro w7 h7
  subst h7
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_47813_spec fun _ => ?_
  rw [one_one]
  intro _
  rw [e1]
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  yul_run using henv
  yul_vars
  refine usr_addLanes_spec ?_
  rw [one_one, addW_packed]
  intro w8 hw8
  subst hw8
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_47839_spec fun _ => ?_
  rw [one_one]
  intro _
  rw [e2]
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  yul_run using henv
  yul_vars
  refine usr_addLanes_spec ?_
  rw [one_one, addW_packed]
  intro w9 hw9
  subst hw9
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_54313_spec fun _ => ?_
  rw [one_one]
  intro _
  rw [e15]
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  yul_run using henv
  yul_vars
  refine usr_addLanes_spec ?_
  rw [one_one, addW_packed]
  yul_run using henv
  yul_vars
  refine fun_zero_spec henv hE1 fun hlt2 m2 hE2 hk2 => ?_
  yul_run using henv
  rw [List.length_append, List.length_singleton] at hlt2
  rw [List.append_assoc] at hE2
  exact h hlt2 m2 hE2 fun i h1 h2 => (hk2 i h1 h2).trans (hk1 i h1 h2)

/-- One more limb. -/
theorem pack4_snoc (l : List F) (x : F) :
    pack4 (l ++ [x]) = 2 ^ 30 * pack4 l + x.val := by
  unfold pack4
  rw [List.foldl_append]
  rfl

/-- Limbs below `2 ^ 30` fill 30 bits each. -/
theorem pack4_lt (l : List F) (h : ∀ x ∈ l, x.val < 2 ^ 30) :
    pack4 l < 2 ^ (30 * l.length) := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.one_pos
  | append_singleton l x ih =>
    have h1 := ih fun y hy => h y (List.mem_append_left _ hy)
    have h2 := h x (List.mem_append_right _ (List.mem_singleton_self x))
    rw [pack4_snoc, List.length_append, List.length_singleton, Nat.mul_add, pow_add]
    omega

/-- A limb put below a number shifted by 30 bits. -/
theorem shl30_or {A v : ℕ} (hA : A < 2 ^ 210) (hv : v < 2 ^ 30) :
    (BitVec.ofNat 256 A <<< 30 ||| BitVec.ofNat 256 v : Word) =
      BitVec.ofNat 256 (2 ^ 30 * A + v) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : A < 2 ^ 256),
    Nat.mod_eq_of_lt (by omega : v < 2 ^ 256), Nat.mod_eq_of_lt (by omega : A * 2 ^ 30 < 2 ^ 256),
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm, or_disj 30 A v hv]

/-- `digest`: eight limbs below `2 ^ 30` as one word, 16 zero bits last. It reverts on another
length or a larger limb. -/
theorem fun_digest_spec (henv : env.self.funs = funs) {p : Word} {xs : List F}
    {Q : List Word → Machine → Prop} (hA : Arr m p (xs.map fun x => BitVec.ofNat 256 x.val))
    (h : xs.length = 8 → (∀ x ∈ xs, x.val < 2 ^ 30) →
      Q [BitVec.ofNat 256 (pack4 xs) <<< 16] m) :
    SCall R env fun_digest [p] m Q := by
  obtain ⟨hlen, hfit, hel⟩ := hA
  rw [List.length_map] at hlen hfit
  refine SCall.intro ?_
  simp only [fun_digest, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  rename_i w2a _ w2 h2 w3a _ w3 h3 _ hl8
  subst h2 h3
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not]
    at hl8
  have hl : xs.length = 8 := by
    rw [← hlen, hl8]
    rfl
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (i : ℕ),
    l = [p, 0, BitVec.ofNat 256 (pack4 (xs.take i)), BitVec.ofNat 256 i] ∧ i ≤ 8 ∧
    (∀ x ∈ xs.take i, x.val < 2 ^ 30) ∧ m' = m) ?_ ?_
  · exact ⟨0, rfl, Nat.zero_le _, fun x hx => absurd hx (List.not_mem_nil), rfl⟩
  rintro l m' ⟨i, rfl, hi, hall, rfl⟩
  yul_run using henv
  all_goals yul_vars
  · rename_i w hx hw
    subst hw
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 from rfl] at hx
    have hie : i = 8 := by omega
    subst hie
    rw [List.take_of_length_le (by omega)] at hall
    rw [List.take_of_length_le (by omega)]
    exact h hl hall
  · rename_i hlt
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 from rfl] at hlt
    have hix : i < xs.length := by omega
    refine index_dyn_spec fun _ => ?_
    rw [one_one]
    intro _
    rw [hel i (by rw [List.length_map]; exact hix),
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hix), List.getElem_map]
    yul_run using henv
    yul_vars
    rename_i _ _ hok
    have hv31 := lt31 xs[i]
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (1073741824#256 : Word).toNat = 2 ^ 30 from rfl] at hok
    refine index_dyn_spec fun _ => ?_
    rw [one_one]
    intro _
    rw [hel i (by rw [List.length_map]; exact hix),
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hix), List.getElem_map]
    yul_run using henv
    yul_vars
    rename_i wa wi hwa hwi
    have htk : xs.take (i + 1) = xs.take i ++ [xs[i]] := List.take_succ_eq_append_getElem hix
    have hlt210 : pack4 (xs.take i) < 2 ^ 210 := by
      have := pack4_lt _ hall
      rw [List.length_take, Nat.min_eq_left (by omega)] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    rw [shl30_or hlt210 hok, ← pack4_snoc, ← htk] at hwa
    rw [← BitVec.ofNat_add] at hwi
    subst hwa hwi
    refine fun _ => ⟨i + 1, rfl, by omega, fun x hx => ?_, trivial⟩
    rw [htk] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hall x hx
    · rw [List.mem_singleton.mp hx]
      exact hok

/-! ## Arrays made and filled -/


/-- An array of `n` zeros, taken at the free memory pointer (the other contracts' copy of
`allocate_zero_spec`). -/
theorem allocate_zero_b_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {n : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', Fresh m m' n → free m' < 2 ^ 64 → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_array_array_uint256_dyn_b [n] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_array_array_uint256_dyn_b, Nat.reduceSub,
    List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  refine array_allocation_size_spec fun hn => ?_
  rw [one_one]
  refine allocate_memory_spec fun hA hB => ?_
  replace hA : _ < 2 ^ 64 := Nat.lt_succ_of_le hA
  intro w hw
  subst hw
  yul_run using henv
  yul_vars
  refine array_allocation_size_spec fun _ => ?_
  yul_run using henv
  yul_vars
  rename_i hw _ _
  subst hw
  obtain ⟨hF, hlt⟩ := alloc_fresh hcd hf hn hA hB
  exact h _ hF (by rw [hF.free]; exact hlt)

/-- `consecutive`: a new array of `start, start + 1, …`, `count` of them. -/
theorem fun_consecutive_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {start count : Word} {Q : List Word → Machine → Prop}
    (h : start.toNat + count.toNat ≤ 2 ^ 256 → ∀ m',
      Arr m' (m.load 64#256) ((List.range count.toNat).map fun i => start + BitVec.ofNat 256 i) →
      free m' = free m + 32 + 32 * count.toNat → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_consecutive [start, count] m Q := by
  refine SCall.intro ?_
  simp only [fun_consecutive, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  refine allocate_zero_spec henv hcd hf fun m0 hF hF64 => ?_
  rw [one_one]
  intro w hw
  subst hw
  yul_run using henv
  yul_vars
  rename_i _ _ w3 h3
  subst h3
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hFf := hF.free
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ i : ℕ,
    l = [start, count, m.load 64#256, BitVec.ofNat 256 i] ∧ i ≤ count.toNat ∧
    start.toNat + i ≤ 2 ^ 256 ∧
    (∀ j, j < i → m1.load (m.load 64#256 + BitVec.ofNat 256 j <<< 5 + 32#256) =
      start + BitVec.ofNat 256 j) ∧ TabFr m m0 m1 count) ?_ ?_
  · exact ⟨0, rfl, Nat.zero_le _, by omega, fun j hj => absurd hj (Nat.not_lt_zero _),
      hF.len, rfl, hF.kept⟩
  rintro l m1 ⟨i, rfl, hi, hov, hel, hT⟩
  yul_run using henv
  all_goals yul_vars
  · rename_i hx
    have hcl := count.isLt
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega)] at hx
    have hie : i = count.toNat := by omega
    subst hie
    refine h hov m1 ⟨?_, ?_, fun j hj => ?_⟩ ?_ ?_ hT.2.2
    · rw [hT.1, List.length_map, List.length_range]
    · rw [List.length_map, List.length_range]
      omega
    · rw [List.length_map, List.length_range] at hj
      rw [hel j hj, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hj),
        List.getElem_map, List.getElem_range]
    · show (m1.load 64#256).toNat = _
      rw [hT.2.1]
      exact hFf
    · show (m1.load 64#256).toNat < _
      rw [hT.2.1]
      exact hF64
  · rename_i hx
    have hcl := count.isLt
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega)] at hx
    refine checked_add_spec fun hadd => ?_
    rw [one_one]
    yul_run using henv
    yul_vars
    refine index_dyn_spec fun _ => ?_
    rw [one_one]
    intro _
    yul_run using henv
    yul_vars
    rename_i wi hwi
    rw [← BitVec.ofNat_add] at hwi
    subst hwi
    rw [ofNat_toNat_lt (by omega)] at hadd
    have hBv := hadd ▸ (start + BitVec.ofNat 256 i).isLt
    have hb : ∀ idx, idx < count.toNat → (m.load 64#256).toNat + 32 * idx + 32 < 2 ^ 64 :=
      fun idx hidx => by omega
    refine fun _ => ⟨i + 1, rfl, by omega, by omega, fun j hj => ?_, hT.store _ hf (by omega)⟩
    by_cases e : j = i
    · subst e
      exact Machine.load_store _ _ _
    · rw [load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (fun e' => e e'.symm)]
      exact hel j (by omega)

/-- `single`: a new array of one value. -/
theorem fun_single_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {v : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', Arr m' (m.load 64#256) [v] → free m' = free m + 64 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_single [v] m Q := by
  refine SCall.intro ?_
  simp only [fun_single, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  rename_i wp hwp
  subst hwp
  refine finalize_allocation_spec fun hA hB => ?_
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
  rw [one_one]
  intro _
  yul_run using henv
  yul_vars
  rename_i hw _ _
  subst hw
  have e64 : (1#256 <<< 5 + 32#256 : Word) = 64#256 := by decide
  have hfr := alloc_fresh (m := m) (n := 1#256) hcd hf (by decide)
    (by rw [e64]; exact Nat.lt_succ_of_le hA) (by rw [e64]; exact hB)
  rw [e64, show (1#256 : Word).toNat = 1 from rfl] at hfr
  obtain ⟨hF, hlt⟩ := hfr
  have hfm : free m = (m.load 64#256).toNat := rfl
  have t32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have hFf := hF.free
  rw [show (1#256 : Word).toNat = 1 from rfl] at hFf
  refine h _ ⟨?_, by rw [List.length_singleton]; omega, fun j hj => ?_⟩ ?_ ?_ fun i hi hn => ?_
  · rw [Machine.load_store_ne _ _ (by omega), hF.len]
    rfl
  · rw [List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [elemAddr]
    exact Machine.load_store _ _ _
  · show ((Machine.store _ _ _).load 64#256).toNat = _
    rw [Machine.load_store_ne _ _ (by rw [show (64#256 : Word).toNat = 64 from rfl]; omega)]
    exact hFf
  · show ((Machine.store _ _ _).load 64#256).toNat < _
    rw [Machine.load_store_ne _ _ (by rw [show (64#256 : Word).toNat = 64 from rfl]; omega)]
    show free _ < _
    omega
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact hF.kept i hi hn

/-- A word of bytes copied within the memory is the word at their source. -/
theorem load_copy (M : Machine) {d s n k : ℕ} {q q' : Word} (hq : q.toNat = d + k)
    (hkn : k + 32 ≤ n) (hq' : q'.toNat = s + k) :
    (M.write d (readBytes M.memory s n)).load q = M.load q' := by
  refine Machine.load_congr fun i hi => ?_
  rw [Machine.byte_write, ite_eq_left ⟨by omega, by rw [readBytes_length]; omega⟩,
    getD_readBytes, ite_eq_left (by omega)]
  show M.byte _ = M.byte _
  congr 1
  omega

/-- An element of a part of a list. -/
theorem getD_take_drop (vs : List Word) {s l j : ℕ} (hj : j < l) :
    ((vs.drop s).take l).getD j 0 = vs.getD (s + j) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
    List.getElem?_drop]

/-- A count of words as a count of bytes. -/
theorem shl5_toNat {x : Word} (h : x.toNat < 2 ^ 64) : (x <<< 5).toNat = 32 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- `slice`: a new array of `len` of the values from `start`; it reverts if they are not all
there. -/
theorem fun_slice_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {values start len : Word} {vs : List Word}
    {Q : List Word → Machine → Prop} (hA : Arr m values vs)
    (hv : 96 ≤ values.toNat ∧ values.toNat + 32 + 32 * vs.length ≤ free m)
    (h : start.toNat + len.toNat ≤ vs.length → ∀ m',
      Arr m' (m.load 64#256) ((vs.drop start.toNat).take len.toNat) →
      free m' = free m + 32 + 32 * len.toNat → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_slice [values, start, len] m Q := by
  obtain ⟨hlen, hfit, hel⟩ := hA
  refine SCall.intro ?_
  simp only [fun_slice, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  refine checked_add_spec fun hadd => ?_
  rw [one_one]
  intro w4 h4
  subst h4
  yul_run using henv
  yul_vars
  rename_i hgt
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt, hadd, hlen] at hgt
  refine allocate_zero_spec henv hcd hf fun m0 hF hF64 => ?_
  rw [one_one]
  intro w3 h3
  subst h3
  yul_run using henv
  yul_vars
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hFf := hF.free
  have hl64 : len.toNat < 2 ^ 64 := by omega
  have e5 := shl5_toNat hl64
  have t32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have es : values + start <<< 5 + 32#256 =
      values + BitVec.ofNat 256 start.toNat <<< 5 + 32#256 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have tS : (values + start <<< 5 + 32#256).toNat = values.toNat + 32 * start.toNat + 32 := by
    rw [es]
    exact elem_toNat (by omega)
  have hlt : ((vs.drop start.toNat).take len.toNat).length = len.toNat := by
    rw [List.length_take, List.length_drop]
    omega
  rw [e5, t32, tS]
  refine h hgt _ ⟨?_, ?_, fun j hj => ?_⟩ ?_ ?_ fun i hi hn => ?_
  · rw [Machine.load_write_ne _ _ (Or.inl (by omega)), hF.len, hlt]
  · rw [hlt]
    omega
  · rw [hlt] at hj
    have tq := elem_toNat (p := values) (j := start.toNat + j) (by omega)
    rw [getD_take_drop vs hj,
      load_copy m0 (q' := values + BitVec.ofNat 256 (start.toNat + j) <<< 5 + 32#256)
        (k := 32 * j) (by rw [elem_toNat (by omega)]; omega) (by omega) (by omega),
      load_kept fun i h1 h2 => hF.kept i (by omega) (by omega)]
    exact hel (start.toNat + j) (by omega)
  · show ((Machine.write _ _ _).load 64#256).toNat = _
    rw [Machine.load_write_ne _ _
      (Or.inl (by rw [show (64#256 : Word).toNat = 64 from rfl]; omega))]
    exact hFf
  · show ((Machine.write _ _ _).load 64#256).toNat < _
    rw [Machine.load_write_ne _ _
      (Or.inl (by rw [show (64#256 : Word).toNat = 64 from rfl]; omega))]
    exact hF64
  · rw [Machine.byte_write_ne _ _ (Or.inl (by omega))]
    exact hF.kept i hi hn

/-- `slice`, the other contracts' copy. -/
theorem fun_slice_b_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {values start len : Word} {vs : List Word}
    {Q : List Word → Machine → Prop} (hA : Arr m values vs)
    (hv : 96 ≤ values.toNat ∧ values.toNat + 32 + 32 * vs.length ≤ free m)
    (h : start.toNat + len.toNat ≤ vs.length → ∀ m',
      Arr m' (m.load 64#256) ((vs.drop start.toNat).take len.toNat) →
      free m' = free m + 32 + 32 * len.toNat → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_slice_b [values, start, len] m Q := by
  obtain ⟨hlen, hfit, hel⟩ := hA
  refine SCall.intro ?_
  simp only [fun_slice_b, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  refine checked_add_spec fun hadd => ?_
  rw [one_one]
  intro w4 h4
  subst h4
  yul_run using henv
  yul_vars
  rename_i hgt
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt, hadd, hlen] at hgt
  refine allocate_zero_b_spec henv hcd hf fun m0 hF hF64 => ?_
  rw [one_one]
  intro w3 h3
  subst h3
  yul_run using henv
  yul_vars
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hFf := hF.free
  have hl64 : len.toNat < 2 ^ 64 := by omega
  have e5 := shl5_toNat hl64
  have t32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have es : values + start <<< 5 + 32#256 =
      values + BitVec.ofNat 256 start.toNat <<< 5 + 32#256 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have tS : (values + start <<< 5 + 32#256).toNat = values.toNat + 32 * start.toNat + 32 := by
    rw [es]
    exact elem_toNat (by omega)
  have hlt : ((vs.drop start.toNat).take len.toNat).length = len.toNat := by
    rw [List.length_take, List.length_drop]
    omega
  rw [e5, t32, tS]
  refine h hgt _ ⟨?_, ?_, fun j hj => ?_⟩ ?_ ?_ fun i hi hn => ?_
  · rw [Machine.load_write_ne _ _ (Or.inl (by omega)), hF.len, hlt]
  · rw [hlt]
    omega
  · rw [hlt] at hj
    have tq := elem_toNat (p := values) (j := start.toNat + j) (by omega)
    rw [getD_take_drop vs hj,
      load_copy m0 (q' := values + BitVec.ofNat 256 (start.toNat + j) <<< 5 + 32#256)
        (k := 32 * j) (by rw [elem_toNat (by omega)]; omega) (by omega) (by omega),
      load_kept fun i h1 h2 => hF.kept i (by omega) (by omega)]
    exact hel (start.toNat + j) (by omega)
  · show ((Machine.write _ _ _).load 64#256).toNat = _
    rw [Machine.load_write_ne _ _
      (Or.inl (by rw [show (64#256 : Word).toNat = 64 from rfl]; omega))]
    exact hFf
  · show ((Machine.write _ _ _).load 64#256).toNat < _
    rw [Machine.load_write_ne _ _
      (Or.inl (by rw [show (64#256 : Word).toNat = 64 from rfl]; omega))]
    exact hF64
  · rw [Machine.byte_write_ne _ _ (Or.inl (by omega))]
    exact hF.kept i hi hn

/-- An element of a list with a part replaced. -/
theorem getD_splice (ws l : List Word) {p : ℕ} (hp : p + l.length ≤ ws.length) (j : ℕ) :
    (ws.take p ++ l ++ ws.drop (p + l.length)).getD j 0 =
      if p ≤ j ∧ j < p + l.length then l.getD (j - p) 0 else ws.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : j < p
  · rw [ite_eq_right (by omega), List.append_assoc,
      List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt h1]
  · by_cases h2 : j < p + l.length
    · rw [ite_eq_left ⟨by omega, h2⟩,
        List.getElem?_append_left (by rw [List.length_append, List.length_take]; omega),
        List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
        Nat.min_eq_left (by omega)]
    · rw [ite_eq_right (by omega),
        List.getElem?_append_right (by rw [List.length_append, List.length_take]; omega),
        List.getElem?_drop, List.length_append, List.length_take, Nat.min_eq_left (by omega)]
      congr 2
      omega

/-- Five words stored in a row are five elements of the array. -/
theorem Arr.store5 {p pos : Word} {ws : List Word} (hA : Arr m p ws) (v0 v1 v2 v3 v4 : Word)
    (hp : pos.toNat + 5 ≤ ws.length) :
    Arr (((((m.store (p + pos <<< 5 + 32#256) v0).store (p + pos <<< 5 + 64#256) v1).store
        (p + pos <<< 5 + 96#256) v2).store (p + pos <<< 5 + 128#256) v3).store
        (p + pos <<< 5 + 160#256) v4) p
      (ws.take pos.toNat ++ [v0, v1, v2, v3, v4] ++ ws.drop (pos.toNat + 5)) ∧
    ∀ i, ¬(p.toNat + 32 + 32 * pos.toNat ≤ i ∧ i < p.toNat + 32 + 32 * (pos.toNat + 5)) →
      (((((m.store (p + pos <<< 5 + 32#256) v0).store (p + pos <<< 5 + 64#256) v1).store
        (p + pos <<< 5 + 96#256) v2).store (p + pos <<< 5 + 128#256) v3).store
        (p + pos <<< 5 + 160#256) v4).byte i = m.byte i := by
  obtain ⟨hlen, hfit, hel⟩ := hA
  have ta : (p + pos <<< 5).toNat = p.toNat + 32 * pos.toNat := by
    rw [BitVec.toNat_add, shl5_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  have t0 := toNat_addLit (a := p + pos <<< 5) (k := 32) (by omega)
  have t1 := toNat_addLit (a := p + pos <<< 5) (k := 64) (by omega)
  have t2 := toNat_addLit (a := p + pos <<< 5) (k := 96) (by omega)
  have t3 := toNat_addLit (a := p + pos <<< 5) (k := 128) (by omega)
  have t4 := toNat_addLit (a := p + pos <<< 5) (k := 160) (by omega)
  generalize p + pos <<< 5 = a at *
  have hl : (ws.take pos.toNat ++ [v0, v1, v2, v3, v4] ++ ws.drop (pos.toNat + 5)).length =
      ws.length := by
    simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
      List.length_nil]
    omega
  refine ⟨⟨?_, by rw [hl]; exact hfit, fun j hj => ?_⟩, fun i hi => ?_⟩
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), hl]
    exact hlen
  · rw [hl] at hj
    have tj := elem_toNat (p := p) (j := j) (by omega)
    refine Eq.trans ?_ (getD_splice ws [v0, v1, v2, v3, v4] hp j).symm
    show _ = if pos.toNat ≤ j ∧ j < pos.toNat + 5 then _ else _
    by_cases hin : pos.toNat ≤ j ∧ j < pos.toNat + 5
    · rw [ite_eq_left hin]
      rcases (by omega : j = pos.toNat ∨ j = pos.toNat + 1 ∨ j = pos.toNat + 2 ∨
        j = pos.toNat + 3 ∨ j = pos.toNat + 4) with e | e | e | e | e
      · rw [show p + BitVec.ofNat 256 j <<< 5 + 32#256 = a + 32#256 from
            BitVec.eq_of_toNat_eq (by rw [tj, t0]; omega),
          Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store, show j - pos.toNat = 0 from by omega]
        rfl
      · rw [show p + BitVec.ofNat 256 j <<< 5 + 32#256 = a + 64#256 from
            BitVec.eq_of_toNat_eq (by rw [tj, t1]; omega),
          Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store_ne _ _ (by omega),
          Machine.load_store, show j - pos.toNat = 1 from by omega]
        rfl
      · rw [show p + BitVec.ofNat 256 j <<< 5 + 32#256 = a + 96#256 from
            BitVec.eq_of_toNat_eq (by rw [tj, t2]; omega),
          Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
          Machine.load_store, show j - pos.toNat = 2 from by omega]
        rfl
      · rw [show p + BitVec.ofNat 256 j <<< 5 + 32#256 = a + 128#256 from
            BitVec.eq_of_toNat_eq (by rw [tj, t3]; omega),
          Machine.load_store_ne _ _ (by omega),
          Machine.load_store, show j - pos.toNat = 3 from by omega]
        rfl
      · rw [show p + BitVec.ofNat 256 j <<< 5 + 32#256 = a + 160#256 from
            BitVec.eq_of_toNat_eq (by rw [tj, t4]; omega),
          Machine.load_store, show j - pos.toNat = 4 from by omega]
        rfl
    · rw [ite_eq_right hin, Machine.load_store_ne _ _ (by omega),
        Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
        Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact hel j hj
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]

/-- `appendExtension` puts an element's five coefficients in the array from `pos`, and gives the
place after them; it reverts on a word that is not an element, and if they do not fit. -/
theorem fun_appendExtension_spec (henv : env.self.funs = funs) {encoded pos value : Word}
    {ws : List Word} {Q : List Word → Machine → Prop} (hA : Arr m encoded ws)
    (h : ∀ e : EF, value = packed e → pos.toNat + 5 ≤ ws.length → ∀ m',
      Arr m' encoded (ws.take pos.toNat ++ (e.toList.map fun x => BitVec.ofNat 256 x.val) ++
        ws.drop (pos.toNat + 5)) →
      (∀ i, ¬(encoded.toNat + 32 + 32 * pos.toNat ≤ i ∧
        i < encoded.toNat + 32 + 32 * (pos.toNat + 5)) → m'.byte i = m.byte i) →
      Q [pos + 5#256] m') :
    SCall R env fun_appendExtension [encoded, pos, value] m Q := by
  refine SCall.intro ?_
  simp only [fun_appendExtension, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  refine fun_validatePacked_spec fun hval => ?_
  obtain ⟨e, rfl⟩ := validW_packed hval
  yul_run using henv
  all_goals yul_vars
  · rename_i w4 w5 _ h4 h5 hne
    subst h4
    refine checked_sub_spec fun hsub => ?_
    rw [one_one]
    yul_run using henv
    yul_vars
    rename_i w5' h5' wa wr wo hok ha _ _ _ _ _ hr _ ho
    subst ho hr ha h5'
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt,
      show (5#256 : Word).toNat = 5 from rfl] at hok
    have hp5 : pos.toNat + 5 ≤ ws.length := by
      have := BitVec.toNat_sub (m.load encoded) pos
      have := hA.1
      omega
    obtain ⟨hArr, hk⟩ := hA.store5 (pos := pos) (packed e >>> 224)
      (packed e >>> 192 &&& 4294967295#256) (packed e >>> 160 &&& 4294967295#256)
      (packed e >>> 128 &&& 4294967295#256) (packed e >>> 96 &&& 4294967295#256) hp5
    have b0 := lt31 e.c0
    have b1 := lt31 e.c1
    have b2 := lt31 e.c2
    have b3 := lt31 e.c3
    have b4 := lt31 e.c4
    obtain ⟨l0, l1, l2, l3, l4⟩ := lanes_read (x := packed e) (a0 := e.c0.val) (a1 := e.c1.val)
      (a2 := e.c2.val) (a3 := e.c3.val) (a4 := e.c4.val) (packed_toNat e) (by omega) (by omega)
      (by omega) (by omega)
    rw [show packed e >>> 224 = BitVec.ofNat 256 e.c0.val from
        BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l0),
      show packed e >>> 192 &&& 4294967295#256 = BitVec.ofNat 256 e.c1.val from
        BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l1),
      show packed e >>> 160 &&& 4294967295#256 = BitVec.ofNat 256 e.c2.val from
        BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l2),
      show packed e >>> 128 &&& 4294967295#256 = BitVec.ofNat 256 e.c3.val from
        BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l3),
      show packed e >>> 96 &&& 4294967295#256 = BitVec.ofNat 256 e.c4.val from
        BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l4)] at hArr hk ⊢
    exact h e rfl hp5 _ hArr hk
  · rename_i hz hnz _ _ _ _ _ _ _ _ _
    rw [bool_eq_zero, decide_eq_false_iff_not] at hnz
    exact absurd hz hnz

/-- `appendExtension` of zero. -/
theorem fun_appendExtension_30537_spec (henv : env.self.funs = funs) {encoded pos : Word}
    {ws : List Word} {Q : List Word → Machine → Prop} (hA : Arr m encoded ws)
    (h : pos.toNat + 5 ≤ ws.length → ∀ m',
      Arr m' encoded (ws.take pos.toNat ++ List.replicate 5 0 ++ ws.drop (pos.toNat + 5)) →
      (∀ i, ¬(encoded.toNat + 32 + 32 * pos.toNat ≤ i ∧
        i < encoded.toNat + 32 + 32 * (pos.toNat + 5)) → m'.byte i = m.byte i) →
      Q [pos + 5#256] m') :
    SCall R env fun_appendExtension_30537 [encoded, pos] m Q := by
  refine SCall.intro ?_
  simp only [fun_appendExtension_30537, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  refine fun_validatePacked_spec fun _ => ?_
  yul_run using henv
  all_goals yul_vars
  · rename_i w4 w5 _ h4 h5 hne
    subst h4
    refine checked_sub_spec fun hsub => ?_
    rw [one_one]
    yul_run using henv
    yul_vars
    rename_i w5' h5' wa wr wo hok ha _ _ _ _ _ hr _ ho
    subst ho hr ha h5'
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt,
      show (5#256 : Word).toNat = 5 from rfl] at hok
    have hp5 : pos.toNat + 5 ≤ ws.length := by
      have := BitVec.toNat_sub (m.load encoded) pos
      have := hA.1
      omega
    obtain ⟨hArr, hk⟩ := hA.store5 (pos := pos) 0 0 0 0 0 hp5
    exact h hp5 _ hArr hk
  · rename_i hz hnz _ _ _ _ _ _ _ _ _
    rw [bool_eq_zero, decide_eq_false_iff_not] at hnz
    exact absurd hz hnz

/-- `matchPublicMemoryExtension` reverts unless the array's five values from `pos` are the five
lanes of `value`, and gives the place after them. -/
theorem fun_matchPublicMemoryExtension_spec (henv : env.self.funs = funs) {pm pos value : Word}
    {ws : List Word} {Q : List Word → Machine → Prop} (hA : Arr m pm ws)
    (h : pos.toNat + 5 ≤ ws.length →
      (∀ k, k < 5 → ws.getD (pos.toNat + k) 0 =
        value >>> (224 - 32 * k) &&& 4294967295#256) → Q [pos + 5#256] m) :
    SCall R env fun_matchPublicMemoryExtension [pm, pos, value] m Q := by
  refine SCall.intro ?_
  simp only [fun_matchPublicMemoryExtension, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run using henv
  all_goals yul_vars
  · rename_i w4 w5 _ h4 h5 hne
    subst h4
    refine checked_sub_spec fun hsub => ?_
    rw [one_one]
    yul_run using henv
    yul_vars
    rename_i w5' h5' _ _ w6 h6 hok
    subst h6 h5'
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt,
      show (5#256 : Word).toNat = 5 from rfl] at hok
    obtain ⟨hlen, hfit, hel⟩ := hA
    have hp5 : pos.toNat + 5 ≤ ws.length := by
      have := BitVec.toNat_sub (m.load pm) pos
      omega
    generalize Evm.bool (decide (Evm.bool (decide (m.load pm - pos < 5#256)) = 0)) = W5
    refine SExecs.loop ?_
    refine STurns.inv (fun l m1 => ∃ (i : ℕ) (x7 x8 : Word),
      l = [pm, pos + BitVec.ofNat 256 i, value, 0, m.load pm, W5, BitVec.ofNat 256 i, x7, x8] ∧
      i ≤ 5 ∧ (∀ k, k < i → ws.getD (pos.toNat + k) 0 =
        value >>> (224 - 32 * k) &&& 4294967295#256) ∧ m1 = m) ?_ ?_
    · exact ⟨0, 0, 0, by rw [BitVec.add_zero], Nat.zero_le _,
        fun k hk => absurd hk (Nat.not_lt_zero _), rfl⟩
    rintro l m1 ⟨i, x7, x8, rfl, hi, hmatch, rfl⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i wo hx ho
      subst ho
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
        show (5#256 : Word).toNat = 5 from rfl] at hx
      have hie : i = 5 := by omega
      subst hie
      exact h hp5 hmatch
    · rename_i w7 w8 hlt _ h7 _ h8
      subst h7 h8
      rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
        show (5#256 : Word).toNat = 5 from rfl] at hlt
      refine increment_spec fun hinc => ?_
      rw [one_one]
      intro w1 h1
      subst h1
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      yul_run using henv
      yul_vars
      rename_i _ _ hidx _ heq wi hwi
      rw [← BitVec.ofNat_add] at hwi
      subst hwi
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not]
        at heq
      have ts : (224#256 - BitVec.ofNat 256 i <<< 5 : Word).toNat = 224 - 32 * i := by
        interval_cases i <;> rfl
      have tp : (pos + BitVec.ofNat 256 i).toNat = pos.toNat + i := toNat_addLit (by omega)
      have ea : pm + (pos + BitVec.ofNat 256 i) <<< 5 + 32#256 =
          pm + BitVec.ofNat 256 (pos.toNat + i) <<< 5 + 32#256 := by
        rw [← tp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [ea, hel (pos.toNat + i) (by omega), ts] at heq
      have e1 : pos + BitVec.ofNat 256 i + 1#256 = pos + BitVec.ofNat 256 (i + 1) := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
      rw [e1]
      refine fun _ => ⟨i + 1, 224#256 - BitVec.ofNat 256 i <<< 5, pos + BitVec.ofNat 256 i, rfl,
        by omega, fun k hk => ?_, trivial⟩
      by_cases e : k = i
      · subst e
        exact heq
      · exact hmatch k (by omega)
  · rename_i hz hnz
    rw [bool_eq_zero, decide_eq_false_iff_not] at hnz
    exact absurd hz hnz

/-! ## A claim as base-field values -/

/-- An element's five coefficients, as the contracts hold base-field values. -/
def coeffWords (e : EF) : List Word := e.toList.map fun x => BitVec.ofNat 256 x.val

/-- Five words an element. -/
theorem length_flatMap_coeffWords (l : List EF) : (l.flatMap coeffWords).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    show 5 + _ = _
    omega

/-- A new array holds zeros. -/
theorem Fresh.arr {m m' : Machine} {n : Word} (hF : Fresh m m' n)
    (hlt : ZkEvm.free m + 32 + 32 * n.toNat < 2 ^ 64) :
    Arr m' (m.load 64#256) (List.replicate n.toNat 0) := by
  have hfm : ZkEvm.free m = (m.load 64#256).toNat := rfl
  refine ⟨by rw [hF.len, List.length_replicate], by rw [List.length_replicate]; omega,
    fun j hj => ?_⟩
  rw [List.length_replicate] at hj
  rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
  have tj := elem_toNat (p := m.load 64#256) (j := j) (by omega)
  exact load_zero fun i hi => hF.zero _ (by omega) (by omega)

/-- A word rounded down to a multiple of eight. -/
theorem round8 (n : Word) : (n &&& 115792089237316195423570985008687907853269984665640564039457584007913129639928#256).toNat = n.toNat / 8 * 8 := by
  have e : (n &&& 115792089237316195423570985008687907853269984665640564039457584007913129639928#256).toNat = n.toNat &&& 115792089237316195423570985008687907853269984665640564039457584007913129639928 := by
    rw [BitVec.toNat_and]
    rfl
  rw [e, and_split 3, show 115792089237316195423570985008687907853269984665640564039457584007913129639928 % 2 ^ 3 = 0 from by norm_num,
    show 115792089237316195423570985008687907853269984665640564039457584007913129639928 / 2 ^ 3 = 2 ^ 253 - 1 from by norm_num, Nat.and_zero,
    Nat.and_two_pow_sub_one_eq_mod]
  have := n.isLt
  omega

/-- A part of the zeros after a list, replaced. -/
theorem splice_fill (A l : List Word) (k : ℕ) :
    (A ++ List.replicate k 0).take A.length ++ l ++
        (A ++ List.replicate k 0).drop (A.length + l.length) =
      A ++ l ++ List.replicate (k - l.length) 0 := by
  rw [List.take_left' rfl, List.drop_append, List.drop_replicate,
    List.drop_eq_nil_of_le (by omega), List.nil_append,
    show A.length + l.length - A.length = l.length from by omega]

/-- `splice_fill` for five words. -/
theorem splice_fill5 (A : List Word) (v0 v1 v2 v3 v4 : Word) (k : ℕ) {n : ℕ}
    (hn : A.length = n) :
    (A ++ List.replicate k 0).take n ++ [v0, v1, v2, v3, v4] ++
        (A ++ List.replicate k 0).drop (n + 5) =
      A ++ [v0, v1, v2, v3, v4] ++ List.replicate (k - 5) 0 := by
  subst hn
  exact splice_fill A [v0, v1, v2, v3, v4] k

/-- The lanes of an element's word are its coefficients. -/
theorem lanes_packed (e : EF) :
    packed e >>> 224 = BitVec.ofNat 256 e.c0.val ∧
    packed e >>> 192 &&& 4294967295#256 = BitVec.ofNat 256 e.c1.val ∧
    packed e >>> 160 &&& 4294967295#256 = BitVec.ofNat 256 e.c2.val ∧
    packed e >>> 128 &&& 4294967295#256 = BitVec.ofNat 256 e.c3.val ∧
    packed e >>> 96 &&& 4294967295#256 = BitVec.ofNat 256 e.c4.val := by
  have b0 := lt31 e.c0
  have b1 := lt31 e.c1
  have b2 := lt31 e.c2
  have b3 := lt31 e.c3
  have b4 := lt31 e.c4
  obtain ⟨l0, l1, l2, l3, l4⟩ := lanes_read (x := packed e) (a0 := e.c0.val) (a1 := e.c1.val)
    (a2 := e.c2.val) (a3 := e.c3.val) (a4 := e.c4.val) (packed_toNat e) (by omega) (by omega)
    (by omega) (by omega)
  exact ⟨BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l0),
    BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l1),
    BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l2),
    BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l3),
    BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega)]; exact l4)⟩

/-- One more of a list's elements. -/
theorem take_succ_getD (l : List Word) {i : ℕ} (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i 0] := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.take_succ_eq_append_getElem h

/-- `flattenClaim`: a new array of the coefficients of a point's elements and of a value, five
each, then zeros up to a multiple of eight; it reverts on a word that is not an element. -/
theorem fun_flattenClaim_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {point value : Word} {ws : List Word}
    {Q : List Word → Machine → Prop} (hA : Arr m point ws)
    (hp : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * ws.length ≤ free m)
    (h : ∀ (es : List EF) (e : EF), ws = es.map packed → value = packed e → ∀ m',
      Arr m' (m.load 64#256) ((es ++ [e]).flatMap coeffWords ++
        List.replicate ((5 * (ws.length + 1) + 7) / 8 * 8 - 5 * (ws.length + 1)) 0) →
      free m' = free m + 32 + 32 * ((5 * (ws.length + 1) + 7) / 8 * 8) → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_flattenClaim [point, value] m Q := by
  obtain ⟨hlen, hfit, hel⟩ := hA
  refine SCall.intro ?_
  simp only [fun_flattenClaim, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  rename_i w3 w4 w5 w6 _ h3 h4 _ h5 _ h6 _
  subst h3
  have t4 : w4.toNat = ws.length + 1 := by rw [h4, toNat_addLit (by omega), hlen]
  have t5 : w5.toNat = 5 * (ws.length + 1) := by
    rw [h5, BitVec.toNat_mul, t4, show (5#256 : Word).toNat = 5 from rfl]
    omega
  have t6 : w6.toNat = 5 * (ws.length + 1) + 7 := by rw [h6, toNat_addLit (by omega), t5]
  have tL := round8 w6
  rw [t6] at tL
  generalize w6 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639928#256 = LW at *
  refine allocate_zero_spec henv hcd hf fun m0 hF hF64 => ?_
  rw [one_one]
  intro w2 h2
  subst h2
  yul_run using henv
  yul_vars
  rename_i _ _ w7 h7
  subst h7
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hFf := hF.free
  rw [tL] at hFf
  have hArr0 := hF.arr (by omega)
  rw [tL] at hArr0
  have hpt : ∀ m1 : Machine, (∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → m1.byte b = m.byte b) →
      m1.load point = m.load point :=
    fun m1 hk => load_kept fun i h1 h2 => hk i (by omega) (by omega)
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (i : ℕ) (els : List EF) (x8 x9 x10 x11 : Word),
    l = [point, value, m.load 64#256, m.load point, w4, w5, w6, BitVec.ofNat 256 i, x8, x9, x10,
      x11] ∧ i ≤ ws.length + 1 ∧ els.length = i ∧
    els.map packed = (ws ++ [value]).take i ∧
    Arr m1 (m.load 64#256) (els.flatMap coeffWords ++
      List.replicate ((5 * (ws.length + 1) + 7) / 8 * 8 - 5 * i) 0) ∧
    m1.load 64#256 = m0.load 64#256 ∧
    ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → m1.byte b = m.byte b) ?_ ?_
  · exact ⟨0, [], 0, 0, 0, 0, rfl, Nat.zero_le _, rfl, rfl, hArr0, rfl, hF.kept⟩
  rintro l m1 ⟨i, els, x8, x9, x10, x11, rfl, hi, hell, hmap, hArr, h64, hk⟩
  yul_run using henv
  all_goals yul_vars
  · rename_i hc
    exact absurd hc (by decide)
  · rename_i _ w8 _ h8 hgt
    subst h8
    rw [hpt m1 hk, bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hlen,
      ofNat_toNat_lt (by omega)] at hgt
    have hie : i = ws.length + 1 := by omega
    subst hie
    rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton]),
      List.map_eq_append_iff] at hmap
    obtain ⟨es, l2, rfl, hes, hl2⟩ := hmap
    obtain ⟨e, rfl, hev⟩ := List.map_eq_singleton_iff.mp hl2
    refine h es e hes.symm hev.symm m1 hArr ?_ ?_ hk
    · show (m1.load 64#256).toNat = _
      rw [h64]
      exact hFf
    · show (m1.load 64#256).toNat < _
      rw [h64]
      exact hF64
  · rename_i _ w8 w9z h9z w10 _ h8 hle h10 hne
    subst h8 h10
    rw [hpt m1 hk] at hle hne
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hlen, ofNat_toNat_lt (by omega)]
      at hle
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hne
    have hin : i < ws.length := by
      rcases Nat.lt_or_ge i ws.length with h' | h'
      · exact h'
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [ofNat_toNat_lt (by omega), hlen]; omega)) hne
    refine index_dyn_spec fun _ => ?_
    rw [one_one]
    intro _ w9 h9
    have hkl : m1.load (point + BitVec.ofNat 256 i <<< 5 + 32#256) = ws.getD i 0 := by
      have tj := elem_toNat (p := point) (j := i) (by omega)
      rw [load_kept fun b h1 h2 => hk b (by omega) (by omega)]
      exact hel i hin
    rw [hkl] at h9
    have hnext : (ws ++ [value]).take (i + 1) = (ws ++ [value]).take i ++ [w9] := by
      rw [take_succ_getD _ (by rw [List.length_append, List.length_singleton]; omega),
        List.getD_append _ _ _ _ hin, h9]
    yul_run using henv
    refine fun_validatePacked_spec fun hval => ?_
    obtain ⟨e, he⟩ := validW_packed hval
    subst he
    yul_run using henv
    yul_vars
    rename_i w11 h11 _ _ _ _ _
    have e160 : BitVec.ofNat 256 i * 160#256 = BitVec.ofNat 256 (5 * i) <<< 5 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ofNat_toNat_lt (by omega),
        ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
      omega
    rw [e160] at h11
    subst h11
    have hA5 : (els.flatMap coeffWords).length = 5 * i := by rw [length_flatMap_coeffWords, hell]
    have hXl : (els.flatMap coeffWords ++ List.replicate (((5 * (ws.length + 1) + 7) / 8 * 8) - 5 * i) 0).length = ((5 * (ws.length + 1) + 7) / 8 * 8) := by
      rw [List.length_append, hA5, List.length_replicate]
      omega
    obtain ⟨q0, q1, q2, q3, q4⟩ := lanes_packed e
    rw [q0, q1, q2, q3, q4]
    have hst := hArr.store5 (pos := BitVec.ofNat 256 (5 * i)) (BitVec.ofNat 256 e.c0.val)
      (BitVec.ofNat 256 e.c1.val) (BitVec.ofNat 256 e.c2.val) (BitVec.ofNat 256 e.c3.val)
      (BitVec.ofNat 256 e.c4.val) (by rw [ofNat_toNat_lt (by omega), hXl]; omega)
    rw [ofNat_toNat_lt (by omega)] at hst
    obtain ⟨hArr', hk'⟩ := hst
    rw [splice_fill5 _ _ _ _ _ _ _ hA5] at hArr'
    refine increment_spec fun hinc => ?_
    rw [one_one]
    intro w7 h7
    rw [← BitVec.ofNat_add] at h7
    subst h7
    yul_run using henv
    refine fun _ => ⟨i + 1, els ++ [e], m1.load point, packed e,
      Evm.bool (decide (BitVec.ofNat 256 i = m1.load point)),
      m.load 64#256 + BitVec.ofNat 256 (5 * i) <<< 5, rfl, by omega,
      by rw [List.length_append, hell]; rfl, ?_, ?_, ?_,
      fun b hb hn => (hk' b (by omega)).trans (hk b hb hn)⟩
    · rw [List.map_append, hmap, hnext]
      rfl
    · rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        show ((5 * (ws.length + 1) + 7) / 8 * 8) - 5 * (i + 1) = ((5 * (ws.length + 1) + 7) / 8 * 8) - 5 * i - 5 from by omega]
      exact hArr'
    · rw [load_kept fun b h1 h2 => hk' b
        (by rw [show (64#256 : Word).toNat = 64 from rfl] at h1 h2; omega)]
      exact h64
  · rename_i _ w8 w9z h9z w10 w9 _ h8 hle h10 heq h9
    subst h8 h10
    rw [hpt m1 hk] at hle heq
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not]
      at heq
    have hin : i = ws.length := by
      have := congrArg BitVec.toNat heq
      rw [ofNat_toNat_lt (by omega), hlen] at this
      exact this
    have hnext : (ws ++ [value]).take (i + 1) = (ws ++ [value]).take i ++ [w9] := by
      rw [take_succ_getD _ (by rw [List.length_append, List.length_singleton]; omega),
        List.getD_append_right _ _ _ _ (by omega), hin, Nat.sub_self, h9]
      rfl
    refine fun_validatePacked_spec fun hval => ?_
    obtain ⟨e, he⟩ := validW_packed hval
    subst he
    yul_run using henv
    yul_vars
    rename_i w11 h11 _ _ _ _ _
    have e160 : BitVec.ofNat 256 i * 160#256 = BitVec.ofNat 256 (5 * i) <<< 5 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ofNat_toNat_lt (by omega),
        ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
      omega
    rw [e160] at h11
    subst h11
    have hA5 : (els.flatMap coeffWords).length = 5 * i := by rw [length_flatMap_coeffWords, hell]
    have hXl : (els.flatMap coeffWords ++ List.replicate (((5 * (ws.length + 1) + 7) / 8 * 8) - 5 * i) 0).length = ((5 * (ws.length + 1) + 7) / 8 * 8) := by
      rw [List.length_append, hA5, List.length_replicate]
      omega
    obtain ⟨q0, q1, q2, q3, q4⟩ := lanes_packed e
    rw [q0, q1, q2, q3, q4]
    have hst := hArr.store5 (pos := BitVec.ofNat 256 (5 * i)) (BitVec.ofNat 256 e.c0.val)
      (BitVec.ofNat 256 e.c1.val) (BitVec.ofNat 256 e.c2.val) (BitVec.ofNat 256 e.c3.val)
      (BitVec.ofNat 256 e.c4.val) (by rw [ofNat_toNat_lt (by omega), hXl]; omega)
    rw [ofNat_toNat_lt (by omega)] at hst
    obtain ⟨hArr', hk'⟩ := hst
    rw [splice_fill5 _ _ _ _ _ _ _ hA5] at hArr'
    refine increment_spec fun hinc => ?_
    rw [one_one]
    intro w7 h7
    rw [← BitVec.ofNat_add] at h7
    subst h7
    yul_run using henv
    refine fun _ => ⟨i + 1, els ++ [e], m1.load point, packed e,
      Evm.bool (decide (BitVec.ofNat 256 i = m1.load point)),
      m.load 64#256 + BitVec.ofNat 256 (5 * i) <<< 5, rfl, by omega,
      by rw [List.length_append, hell]; rfl, ?_, ?_, ?_,
      fun b hb hn => (hk' b (by omega)).trans (hk b hb hn)⟩
    · rw [List.map_append, hmap, hnext]
      rfl
    · rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        show ((5 * (ws.length + 1) + 7) / 8 * 8) - 5 * (i + 1) = ((5 * (ws.length + 1) + 7) / 8 * 8) - 5 * i - 5 from by omega]
      exact hArr'
    · rw [load_kept fun b h1 h2 => hk' b
        (by rw [show (64#256 : Word).toNat = 64 from rfl] at h1 h2; omega)]
      exact h64

/-- `consecutive` of eight. -/
theorem fun_consecutive_47835_spec (henv : env.self.funs = funs)
    (hcd : env.calldata.size < 2 ^ 256) (hf : 128 ≤ free m) {start : Word}
    {Q : List Word → Machine → Prop}
    (h : start.toNat + 8 ≤ 2 ^ 256 → ∀ m',
      Arr m' (m.load 64#256) ((List.range 8).map fun i => start + BitVec.ofNat 256 i) →
      free m' = free m + 288 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_consecutive_47835 [start] m Q := by
  refine SCall.intro ?_
  simp only [fun_consecutive_47835, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  rename_i w3 h3 _ wp hwp
  subst hwp h3
  refine finalize_allocation_spec fun hA hB => ?_
  yul_run using henv
  yul_vars
  rename_i h6 _ h2' h5' _ h1'
  subst h6 h2' h5' h1'
  obtain ⟨hF, hlt⟩ := alloc_fresh (m := m) (n := 8#256) hcd hf (by decide)
    (Nat.lt_succ_of_le hA) hB
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hFf := hF.free
  rw [show (8#256 : Word).toNat = 8 from rfl] at hFf hlt
  generalize Machine.write _ _ _ = m0 at hF hFf ⊢
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ i : ℕ,
    l = [start, m.load 64#256, m.load 64#256, 8#256 <<< 5 + 32#256, m.load 64#256,
      8#256 <<< 5 + 32#256, BitVec.ofNat 256 i] ∧ i ≤ 8 ∧ start.toNat + i ≤ 2 ^ 256 ∧
    (∀ j, j < i → m1.load (m.load 64#256 + BitVec.ofNat 256 j <<< 5 + 32#256) =
      start + BitVec.ofNat 256 j) ∧ TabFr m m0 m1 8#256) ?_ ?_
  · exact ⟨0, rfl, Nat.zero_le _, by omega, fun j hj => absurd hj (Nat.not_lt_zero _),
      hF.len, rfl, hF.kept⟩
  rintro l m1 ⟨i, rfl, hi, hov, hel, hT⟩
  yul_run using henv
  all_goals yul_vars
  · rename_i hx
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 from rfl] at hx
    have hie : i = 8 := by omega
    subst hie
    refine h hov m1 ⟨?_, ?_, fun j hj => ?_⟩ ?_ ?_ hT.2.2
    · rw [hT.1, List.length_map, List.length_range]
      rfl
    · rw [List.length_map, List.length_range]
      omega
    · rw [List.length_map, List.length_range] at hj
      rw [hel j hj, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hj),
        List.getElem_map, List.getElem_range]
    · show (m1.load 64#256).toNat = _
      rw [hT.2.1]
      exact hFf
    · show (m1.load 64#256).toNat < _
      rw [hT.2.1]
      show free m0 < _
      omega
  · rename_i hx
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 from rfl] at hx
    refine checked_add_spec fun hadd => ?_
    rw [one_one]
    yul_run using henv
    yul_vars
    refine index_dyn_spec fun _ => ?_
    rw [one_one]
    intro _
    yul_run using henv
    yul_vars
    rename_i wi hwi
    rw [← BitVec.ofNat_add] at hwi
    subst hwi
    rw [ofNat_toNat_lt (by omega)] at hadd
    have hBv := hadd ▸ (start + BitVec.ofNat 256 i).isLt
    have hb : ∀ idx, idx < 8 → (m.load 64#256).toNat + 32 * idx + 32 < 2 ^ 64 :=
      fun idx hidx => by omega
    refine fun _ => ⟨i + 1, rfl, by omega, by omega, fun j hj => ?_, hT.store _ hf (by omega)⟩
    by_cases e : j = i
    · subst e
      exact Machine.load_store _ _ _
    · rw [load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (fun e' => e e'.symm)]
      exact hel j (by omega)

end ZkEvm
