module

public import ZkEvm.Table
public import ZkEvm.Eq

@[expose] public section

/-!
# Small parts of the contracts

The constants of the tables (`groups`, `columns`), the word `storeForm` stores (`spreadLo`), the
list the AIR's constraints are put in (`Evl`: `_zero` adds a value, `_bus` a multiplicity and a
fingerprint, `_finish` gives the list when it is full), LogUp's fingerprint, and the digest of
eight limbs of 30 bits (`packLimbs`).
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

/-- Limbs of 30 bits as one number, the first the most significant. -/
def packLimbs (l : List F) : ℕ := l.foldl (fun acc x => 2 ^ 30 * acc + x.val) 0

/-- One more limb. -/
theorem packLimbs_snoc (l : List F) (x : F) :
    packLimbs (l ++ [x]) = 2 ^ 30 * packLimbs l + x.val := by
  unfold packLimbs
  rw [List.foldl_append]
  rfl

/-- Limbs below `2 ^ 30` fill 30 bits each. -/
theorem packLimbs_lt (l : List F) (h : ∀ x ∈ l, x.val < 2 ^ 30) :
    packLimbs l < 2 ^ (30 * l.length) := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.one_pos
  | append_singleton l x ih =>
    have h1 := ih fun y hy => h y (List.mem_append_left _ hy)
    have h2 := h x (List.mem_append_right _ (List.mem_singleton_self x))
    rw [packLimbs_snoc, List.length_append, List.length_singleton, Nat.mul_add, pow_add]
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
      Q [BitVec.ofNat 256 (packLimbs xs) <<< 16] m) :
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
    l = [p, 0, BitVec.ofNat 256 (packLimbs (xs.take i)), BitVec.ofNat 256 i] ∧ i ≤ 8 ∧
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
    have hlt210 : packLimbs (xs.take i) < 2 ^ 210 := by
      have := packLimbs_lt _ hall
      rw [List.length_take, Nat.min_eq_left (by omega)] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    rw [shl30_or hlt210 hok, ← packLimbs_snoc, ← htk] at hwa
    rw [← BitVec.ofNat_add] at hwi
    subst hwa hwi
    refine fun _ => ⟨i + 1, rfl, by omega, fun x hx => ?_, trivial⟩
    rw [htk] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hall x hx
    · rw [List.mem_singleton.mp hx]
      exact hok

end ZkEvm
