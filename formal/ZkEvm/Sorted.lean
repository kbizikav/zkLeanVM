module

public import ZkEvm.MerkleKeys
public import ZkEvm.Inline

@[expose] public section

/-!
# Mapping each Merkle query to a row

The optimized code writes keys to a temporary array and indices to a separate, strided
frontier. A single-tree query gets a byte offset into the proof. A three-tree query gets
the position itself. Both are the same lookup with different row bases and scales.

Every query is found at the reported place, even when repeated. The proof does not
require the keys to be sorted.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

/-- The row identifier stored for the original query. -/
def rowAt (base scale : Word) (k : ℕ) : Word := base + BitVec.ofNat 256 k * scale

/-- Every frontier entry comes from a query. For every query, the recorded row points to
an entry with the original index. Both pointers refer to data, past any array length. -/
structure RowLookup (m : Machine) (front rows rb rs : Word) (stride n u : ℕ)
    (a : ℕ → Word) : Prop where
  bound : u ≤ n
  source : ∀ k, k < u → ∃ t, t < n ∧ m.load (slotAt front stride k) = a t
  lookup : ∀ t, t < n → ∃ k, k < u ∧ m.load (slotAt rows 32 t) = rowAt rb rs k ∧
    m.load (slotAt front stride k) = a t

/-- Only the two output arrays are touched by the second pass. -/
def RowFrame (m m' : Machine) (front rows : Word) (stride n : ℕ) : Prop :=
  ∀ b, (b < front.toNat ∨ front.toNat + stride * n ≤ b) →
    (b < rows.toNat ∨ rows.toNat + 32 * n ≤ b) → m'.byte b = m.byte b

private structure Layout (base front rows : Word) (stride n : ℕ) : Prop where
  count : n < 65536
  size : 32 ≤ stride
  rowsEnd : rows.toNat + 32 * n ≤ base.toNat
  keysEnd : base.toNat + 32 * n = front.toNat
  space : front.toNat + stride * n < 2 ^ 256

private theorem slot_le {stride k n : ℕ} (hs : 32 ≤ stride) (hk : k < n) :
    stride * k + 32 ≤ stride * n := by
  have := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hk)
  rw [Nat.mul_succ] at this
  omega

private theorem rowAt_succ (rb rs : Word) (k : ℕ) : rowAt rb rs (k + 1) = rowAt rb rs k + rs := by
  rw [rowAt, rowAt, BitVec.ofNat_add, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc]

private theorem rowAt_prev (rb rs : Word) {u : ℕ} (hu : 0 < u) :
    rowAt rb rs u - rs = rowAt rb rs (u - 1) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
  rw [rowAt_succ, BitVec.add_sub_cancel, Nat.succ_sub_one]

private structure UniquePrefix (m m' : Machine) (base front rows rb rs : Word)
    (stride n j u : ℕ) (last : Word) (a : ℕ → Word) : Prop where
  read : j ≤ n
  used : u ≤ j
  source : ∀ k, k < u → ∃ t, t < n ∧ m'.load (slotAt front stride k) = a t
  empty : u = 0 → last = ~~~0#256
  recent : 0 < u → m'.load (slotAt front stride (u - 1)) = last
  lookup : ∀ t, t < n → (∃ i, i < j ∧ m.load (slotAt base 32 i) = keyOf (a t) t) →
    ∃ k, k < u ∧ m'.load (slotAt rows 32 t) = rowAt rb rs k ∧
      m'.load (slotAt front stride k) = a t
  kept : RowFrame m m' front rows stride n

variable {R : Array UInt8 → Prop} {env : Env} {m m' : Machine} {base front rows rb rs last : Word}
  {stride n j u : ℕ} {a : ℕ → Word}

private theorem UniquePrefix.start :
    UniquePrefix m m base front rows rb rs stride n 0 0 (~~~0#256) a :=
  ⟨Nat.zero_le _, Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), fun _ _ h => absurd h.choose_spec.1 (Nat.not_lt_zero _),
    fun _ _ _ => rfl⟩

private theorem UniquePrefix.readKey (hp : UniquePrefix m m' base front rows rb rs stride n j u last a)
    (hl : Layout base front rows stride n) (hk : Keys m base n a) (hj : j < n) :
    ∃ t, t < n ∧ m'.load (slotAt base 32 j) = keyOf (a t) t ∧
      m.load (slotAt base 32 j) = keyOf (a t) t := by
  obtain ⟨t, ht, ek⟩ := hk.fromQuery j hj
  have := hl.rowsEnd
  have := hl.keysEnd
  have := front.isLt
  have nb : (slotAt base 32 j).toNat = base.toNat + 32 * j := slotAt_toNat (by omega)
  refine ⟨t, ht, ?_, ek⟩
  rw [← ek]
  exact Machine.load_congr fun b hb => hp.kept _ (by omega) (by omega)

private theorem UniquePrefix.nonempty (hp : UniquePrefix m m' base front rows rb rs stride n j u last a)
    {v : Word} (hv : v.toNat < 2 ^ 240) (he : v = last) : 0 < u := by
  by_contra h
  rw [he, hp.empty (by omega)] at hv
  exact absurd hv (by decide)

/-- After writing a new index, or reusing the previous one, write the row for this tag.
Any other tag already recorded must have come from an earlier key. -/
private theorem UniquePrefix.step (hp : UniquePrefix m m' base front rows rb rs stride n j u last a)
    (hl : Layout base front rows stride n) (ha : ∀ t, t < n → (a t).toNat < 2 ^ 240)
    (hj : j < n) {t : ℕ} (ht : t < n) (ek : m.load (slotAt base 32 j) = keyOf (a t) t)
    {M : Machine} {u' : ℕ}
    (hstep : (u' = u + 1 ∧ M = m'.store (slotAt front stride u) (a t)) ∨
      (u' = u ∧ a t = last ∧ M = m')) :
    UniquePrefix m (M.store (slotAt rows 32 t) (rowAt rb rs (u' - 1)))
      base front rows rb rs stride n (j + 1) u' (a t) a := by
  have hcnt := hl.count
  have hrow := hl.rowsEnd
  have hkey := hl.keysEnd
  have hspace := hl.space
  have hu := hp.used
  have hus := slot_le hl.size (show u < n from by omega)
  have hf : ∀ k, k < n → (slotAt front stride k).toNat = front.toNat + stride * k :=
    fun k hk => slotAt_toNat (by have := slot_le hl.size hk; omega)
  have hr : ∀ i, i < n → (slotAt rows 32 i).toNat = rows.toNat + 32 * i :=
    fun i hi => slotAt_toNat (by omega)
  have rt := hr t ht
  have fu := hf u (by omega)
  have bounds : 0 < u' ∧ u ≤ u' ∧ u' ≤ u + 1 := by
    rcases hstep with ⟨he, -⟩ | ⟨he, hv, -⟩
    · omega
    · have := hp.nonempty (ha t ht) hv
      omega
  have same : ∀ b, (b < front.toNat + stride * u ∨ front.toNat + stride * u + 32 ≤ b) →
      M.byte b = m'.byte b := by
    intro b hb
    rcases hstep with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    · exact Machine.byte_store_ne _ _ (by omega)
    · rfl
  let M' := M.store (slotAt rows 32 t) (rowAt rb rs (u' - 1))
  have old : ∀ k, k < u → M'.load (slotAt front stride k) = m'.load (slotAt front stride k) := by
    intro k hk
    have := hf k (by omega)
    have := slot_le hl.size hk
    unfold M'
    rw [Machine.load_store_ne _ _ (by omega)]
    exact Machine.load_congr fun b hb => same _ (by omega)
  have recent : M'.load (slotAt front stride (u' - 1)) = a t := by
    rcases hstep with ⟨he, hM⟩ | ⟨he, hv, -⟩
    · unfold M'
      rw [he, Nat.add_sub_cancel, hM, Machine.load_store_ne _ _ (by omega), Machine.load_store]
    · rw [he, old _ (by omega), hp.recent (by omega), hv]
  refine ⟨hj, by omega, fun k hk => ?_, fun he => by omega, fun _ => recent, ?_, ?_⟩
  · by_cases hku : k < u
    · obtain ⟨t', ht', e⟩ := hp.source k hku
      exact ⟨t', ht', (old k hku).trans e⟩
    · exact ⟨t, ht, by rw [show k = u' - 1 from by omega]; exact recent⟩
  · intro t' ht' hex
    by_cases htt : t' = t
    · subst t'
      exact ⟨u' - 1, by omega, Machine.load_store _ _ _, recent⟩
    obtain ⟨i, hi, e⟩ := hex
    have hij : i ≠ j := by
      intro h
      rw [h, ek] at e
      exact htt (keyOf_inj (ha t' ht') (by omega) (ha t ht) (by omega) e.symm)
    obtain ⟨k, hk, er, ef⟩ := hp.lookup t' ht' ⟨i, by omega, e⟩
    have := hr t' ht'
    refine ⟨k, by omega, ?_, (old k hk).trans ef⟩
    rw [Machine.load_store_ne _ _ (by omega), ← er]
    exact Machine.load_congr fun b hb => same _ (by omega)
  · intro b hb1 hb2
    rw [Machine.byte_store_ne _ _ (by omega), same b (by omega)]
    exact hp.kept b hb1 hb2

private theorem UniquePrefix.done (hp : UniquePrefix m m' base front rows rb rs stride n n u last a)
    (hk : Keys m base n a) : RowLookup m' front rows rb rs stride n u a :=
  ⟨hp.used, hp.source, fun t ht => hp.lookup t ht (hk.hasKey t ht)⟩

private theorem UniquePrefix.decode (hp : UniquePrefix m m' base front rows rb rs stride n j u last a)
    (hl : Layout base front rows stride n) (hk : Keys m base n a)
    (ha : ∀ t, t < n → (a t).toNat < 2 ^ 240) (hj : j < n) :
    ∃ t, t < n ∧ m.load (slotAt base 32 j) = keyOf (a t) t ∧
      m'.load (slotAt base 32 j) >>> 16 = a t ∧
      rows + (m'.load (slotAt base 32 j) <<< 5 &&& 2097120#256) = slotAt rows 32 t := by
  obtain ⟨t, ht, e, ek⟩ := hp.readKey hl hk hj
  have ht' := lt_trans ht hl.count
  refine ⟨t, ht, ek, ?_, ?_⟩
  · rw [e, keyOf_shr (ha t ht) ht']
  · rw [e, keyOf_low (ha t ht) ht']
    exact slotAt_shl rows 5 t

/-- The single-tree pass stores an offset with the caller's base and row size. -/
theorem usr_writeUnique_84913_spec {Q : List Word → Machine → Prop}
    (hn : n < 65536) (hrows : rows.toNat + 32 * n ≤ base.toNat)
    (hfront : base.toNat + 32 * n = front.toNat)
    (hspace : front.toNat + 64 * n < 2 ^ 256)
    (hk : Keys m base n a) (ha : ∀ t, t < n → (a t).toNat < 2 ^ 240)
    (h : ∀ m' unique, RowLookup m' front rows rb rs 64 n unique.toNat a →
      RowFrame m m' front rows 64 n → Q [unique] m') :
    SCall R env usr_writeUnique_84913 [base, front, front - 64#256, rows, rb - rs, rs] m Q := by
  have hl : Layout base front rows 64 n := ⟨hn, by decide, hrows, hfront, hspace⟩
  refine SCall.intro ?_
  simp only [usr_writeUnique_84913, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (j u : ℕ) (last x y : Word),
    l = [slotAt base 32 j, front, slotAt front 64 u - 64#256, rows, rowAt rb rs u - rs, rs,
      BitVec.ofNat 256 u, last, x, y] ∧ UniquePrefix m m' base front rows rb rs 64 n j u last a)
    ⟨0, 0, ~~~0#256, 0, 0, by simp [slotAt, rowAt], UniquePrefix.start⟩ ?_
  rintro l m' ⟨j, u, last, x, y, rfl, hp⟩
  have hj := hp.read
  have hu := hp.used
  have nj : (slotAt base 32 j).toNat = base.toNat + 32 * j := slotAt_toNat (by omega)
  yul_run
  · yul_vars
    rename_i hone
    exact absurd hone (by decide)
  · yul_vars
    rename_i hone hc
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, nj]
      at hc
    have he : j = n := by omega
    subst j
    refine h m' (BitVec.ofNat 256 u) ?_ hp.kept
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hp.done hk
  · yul_vars
    subst_vars
    rename_i hc _ _ _ _
    rw [bool_bool_zero, decide_eq_true_iff, BitVec.lt_def, nj] at hc
    have hj' : j < n := by omega
    obtain ⟨t, ht, ek, ev, er⟩ := hp.decode hl hk ha hj'
    rw [ev, er, slotAt_succ, BitVec.sub_add_cancel, BitVec.sub_add_cancel, ← BitVec.ofNat_add]
    have step := hp.step hl ha hj' ht ek (M := m'.store (slotAt front 64 u) (a t))
      (u' := u + 1) (Or.inl ⟨rfl, rfl⟩)
    rw [Nat.add_sub_cancel] at step
    refine fun _ => ⟨j + 1, u + 1, a t, m'.load (slotAt base 32 j), a t, ?_, step⟩
    rw [← slotAt_succ front, BitVec.add_sub_cancel, rowAt_succ, BitVec.add_sub_cancel]
  yul_vars
  subst_vars
  rename_i hc _ _ same
  rw [bool_bool_zero, decide_eq_true_iff, BitVec.lt_def, nj] at hc
  have hj' : j < n := by omega
  obtain ⟨t, ht, ek, ev, er⟩ := hp.decode hl hk ha hj'
  rw [ev, bool_bool_zero, decide_eq_true_iff] at same
  have pos := hp.nonempty (ha t ht) same
  have step := hp.step hl ha hj' ht ek (M := m') (u' := u) (Or.inr ⟨rfl, same, rfl⟩)
  rw [← rowAt_prev rb rs pos, same] at step
  rw [er, slotAt_succ]
  exact fun _ => ⟨j + 1, u, last, _, _, rfl, step⟩

/-- The three-tree pass stores the ordinal of each row. -/
theorem usr_writeUnique_spec {Q : List Word → Machine → Prop}
    (hn : n < 65536) (hrows : rows.toNat + 32 * n ≤ base.toNat)
    (hfront : base.toNat + 32 * n = front.toNat)
    (hspace : front.toNat + 128 * n < 2 ^ 256)
    (hk : Keys m base n a) (ha : ∀ t, t < n → (a t).toNat < 2 ^ 240)
    (h : ∀ m' unique, RowLookup m' front rows 0 1 128 n unique.toNat a →
      RowFrame m m' front rows 128 n → Q [unique] m') :
    SCall R env usr_writeUnique [base, front, front - 128#256, rows] m Q := by
  have hl : Layout base front rows 128 n := ⟨hn, by decide, hrows, hfront, hspace⟩
  refine SCall.intro ?_
  simp only [usr_writeUnique, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (j u : ℕ) (last x y : Word),
    l = [slotAt base 32 j, front, slotAt front 128 u - 128#256, rows, BitVec.ofNat 256 u,
      rowAt 0 1#256 u - 1#256, last, x, y] ∧ UniquePrefix m m' base front rows 0 1 128 n j u last a)
    ⟨0, 0, ~~~0#256, 0, 0, by simp [slotAt, rowAt], UniquePrefix.start⟩ ?_
  rintro l m' ⟨j, u, last, x, y, rfl, hp⟩
  have hj := hp.read
  have hu := hp.used
  have nj : (slotAt base 32 j).toNat = base.toNat + 32 * j := slotAt_toNat (by omega)
  yul_run
  · yul_vars
    rename_i hone
    exact absurd hone (by decide)
  · yul_vars
    rename_i hone hc
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, nj]
      at hc
    have he : j = n := by omega
    subst j
    refine h m' (BitVec.ofNat 256 u) ?_ hp.kept
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hp.done hk
  · yul_vars
    subst_vars
    rename_i hc _ _ _ _
    rw [bool_bool_zero, decide_eq_true_iff, BitVec.lt_def, nj] at hc
    have hj' : j < n := by omega
    obtain ⟨t, ht, ek, ev, er⟩ := hp.decode hl hk ha hj'
    rw [ev, er, slotAt_succ, BitVec.sub_add_cancel, BitVec.sub_add_cancel, ← BitVec.ofNat_add]
    have step := hp.step hl ha hj' ht ek (M := m'.store (slotAt front 128 u) (a t))
      (u' := u + 1) (Or.inl ⟨rfl, rfl⟩)
    rw [Nat.add_sub_cancel] at step
    refine fun _ => ⟨j + 1, u + 1, a t, m'.load (slotAt base 32 j), a t, ?_, step⟩
    rw [← slotAt_succ front, BitVec.add_sub_cancel, rowAt_succ, BitVec.add_sub_cancel]
  yul_vars
  subst_vars
  rename_i hc _ _ same
  rw [bool_bool_zero, decide_eq_true_iff, BitVec.lt_def, nj] at hc
  have hj' : j < n := by omega
  obtain ⟨t, ht, ek, ev, er⟩ := hp.decode hl hk ha hj'
  rw [ev, bool_bool_zero, decide_eq_true_iff] at same
  have pos := hp.nonempty (ha t ht) same
  have step := hp.step hl ha hj' ht ek (M := m') (u' := u) (Or.inr ⟨rfl, same, rfl⟩)
  rw [← rowAt_prev 0 1 pos, same] at step
  rw [er, slotAt_succ]
  exact fun _ => ⟨j + 1, u, last, _, _, rfl, step⟩

/-! ## Both copies of the inlined sort -/

/-- The source array has its length before the data; the frontier holds only entries. -/
def queryIndex (m : Machine) (indices : Word) (t : ℕ) : Word :=
  m.load (slotAt (indices + 32#256) 32 t)

/-- Allocation and lookup at the end of the inlined block. The key array is temporary but
is included in the free pointer until the opening releases the workspace. -/
structure SortedRows (m m' : Machine) (indices rows height front unique rb rs : Word)
    (stride : ℕ) : Prop where
  memory : 128 ≤ free m ∧ free m + 32 ≤ 2 ^ 32
  heightBound : height.toNat ≤ 240
  count : (m.load indices).toNat < 65536
  start : front.toNat = free m + 32 * (m.load indices).toNat
  valid : ∀ t, t < (m.load indices).toNat → (queryIndex m indices t).toNat < 2 ^ height.toNat
  positions : RowLookup m' front (rows + 32#256) rb rs stride (m.load indices).toNat
    unique.toNat (queryIndex m indices)
  after : free m' = front.toNat + stride * (m.load indices).toNat

private theorem sortedRows_finish {mid : Machine} {indices height unique next : Word}
    (hH : height.toNat ≤ 240) (hb : free m + 32 ≤ 2 ^ 32)
    (hn : n = (m.load indices).toNat) (hc : n < 65536)
    (hI : 96 ≤ indices.toNat ∧ indices.toNat + 32 + 32 * n ≤ free m)
    (hR : 96 ≤ rows.toNat ∧ rows.toNat + 32 + 32 * n ≤ free m)
    (hf : front.toNat = free m + 32 * n) (he : next.toNat = front.toNat + stride * n)
    (hv : ∀ t, t < n → queryIndex (m.store 64#256 next) indices t < 1#256 <<< height.toNat)
    (hf1 : ∀ b, b < free m → mid.byte b = (m.store 64#256 next).byte b)
    (hf2 : RowFrame mid m' front (rows + 32#256) stride n)
    (hl : RowLookup m' front (rows + 32#256) rb rs stride n unique.toNat
      (fun t => index240 (queryIndex (m.store 64#256 next) indices t))) :
    SortedRows m m' indices rows height front unique rb rs stride ∧
    ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) →
      ¬(rows.toNat + 32 ≤ i ∧ i < rows.toNat + 32 + 32 * n) → m'.byte i = m.byte i := by
  subst n
  have hmax : free m < 2 ^ 256 := (m.load 64#256).isLt
  have e64 : (64#256 : Word).toNat = 64 := rfl
  have er : (rows + 32#256).toNat = rows.toNat + 32 := toNat_addLit (by omega)
  have ei : (indices + 32#256).toNat = indices.toNat + 32 := toNat_addLit (by omega)
  have eq : ∀ t, t < (m.load indices).toNat →
      queryIndex (m.store 64#256 next) indices t = queryIndex m indices t := by
    intro t ht
    unfold queryIndex
    exact Machine.load_store_ne _ _ (by rw [slotAt_toNat (by omega)]; omega)
  have valid : ∀ t, t < (m.load indices).toNat →
      (queryIndex m indices t).toNat < 2 ^ height.toNat := by
    intro t ht
    have h := hv t ht
    rw [eq t ht, BitVec.lt_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show (1#256 : Word).toNat = 1 from rfl, Nat.one_mul] at h
    exact lt_of_lt_of_le h (Nat.mod_le _ _)
  have orig : ∀ t, t < (m.load indices).toNat →
      index240 (queryIndex (m.store 64#256 next) indices t) = queryIndex m indices t := by
    intro t ht
    rw [eq t ht]
    exact index240_eq (lt_of_lt_of_le (valid t ht) (Nat.pow_le_pow_right (by decide) hH))
  refine ⟨⟨⟨by omega, hb⟩, hH, hc, hf, valid, ⟨hl.bound, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro k hk
    obtain ⟨t, ht, e⟩ := hl.source k hk
    exact ⟨t, ht, e.trans (orig t ht)⟩
  · intro t ht
    obtain ⟨k, hk, e, eg⟩ := hl.lookup t ht
    exact ⟨k, hk, e, eg.trans (orig t ht)⟩
  · have e : m'.load 64#256 = (m.store 64#256 next).load 64#256 :=
      Machine.load_congr fun b hb => (hf2 _ (by omega) (by omega)).trans (hf1 _ (by omega))
    rw [free, e, Machine.load_store, he]
  · intro i hi h1 h2
    rw [hf2 i (by omega) (by omega), hf1 i hi, Machine.byte_store_ne _ _ (by omega)]

/-- In a one-tree opening the row scale is four bytes per scalar, five scalars per extension
element, and the base is the proof cursor before the leaves. -/
def stirSortedUniqueBlock : List Stmt := (fun_stirWithCodec.body.drop 31).take 9

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem stir_sortedUnique_spec (henv : env.self.funs = funs)
    {l : List Word} (hl : 52 ≤ l.length) {indices height leafLog : Word}
    (h14 : l.getD 14 0 = leafLog) (h15 : l.getD 15 0 = height) (h17 : l.getD 17 0 = indices)
    (h42 : l.getD 42 0 = rb) (h45 : l.getD 45 0 = rows)
    (hH : height.toNat ≤ 240)
    (hI : 96 ≤ indices.toNat ∧ indices.toNat + 32 + 32 * (m.load indices).toNat ≤ free m)
    (hR : 96 ≤ rows.toNat ∧ rows.toNat + 32 + 32 * (m.load indices).toNat ≤ free m)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ l' m' front unique, l'.length = l.length → (∀ i, i < 46 → l'.getD i 0 = l.getD i 0) →
      l'.getD 47 0 = 5#256 <<< leafLog.toNat <<< 2 →
      l'.getD 49 0 = front → l'.getD 51 0 = unique →
      SortedRows m m' indices rows height front unique rb (5#256 <<< leafLog.toNat <<< 2) 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) →
        ¬(rows.toNat + 32 ≤ i ∧ i < rows.toNat + 32 + 32 * (m.load indices).toNat) →
        m'.byte i = m.byte i) → Q .next l' m') :
    SExecs R env stirSortedUniqueBlock l m Q := by
  yul_run using henv
  yul_locals
  rename_i _ v46 h46 v47 v48 v49 _ h47 _ h48 hc h49
  rw [h14] at h47
  rw [h17] at h48
  subst v46 v47 v48 v49
  rw [h17, h15]
  rw [bool_bool_zero, decide_eq_true_iff, BitVec.lt_def] at hc
  replace hc : (m.load indices).toNat < 65536 := hc
  have hmax : free m < 2 ^ 256 := (m.load 64#256).isLt
  have hi : (indices + 32#256).toNat = indices.toNat + 32 := toNat_addLit (by omega)
  have hr : (rows + 32#256).toNat = rows.toNat + 32 := toNat_addLit (by omega)
  have ep : (m.load 64#256).toNat = free m := rfl
  refine usr_sortKeys_spec (by omega) hc fun mid inR hb hk hin hf1 => ?_
  intro v hv
  subst v
  yul_run using henv
  yul_locals
  rw [h45, h42, show (~~~63#256 : Word) = -64#256 from by decide, ← BitVec.sub_eq_add_neg]
  let front := m.load 64#256 + m.load indices <<< 5
  have ef : front.toNat = free m + 32 * (m.load indices).toNat := by
    unfold front
    rw [slotAt_shl_word, slotAt_toNat (by omega)]
    rfl
  have en : (front + m.load indices <<< 6).toNat = front.toNat + 64 * (m.load indices).toNat := by
    rw [slotAt_shl_word, slotAt_toNat (by omega)]
    rfl
  refine usr_writeUnique_84913_spec (front := front) hc (by omega) ef.symm (by omega) hk
    (fun _ _ => index240_lt _) fun m' unique pos hf2 => ?_
  intro v hv
  subst v
  yul_run
  yul_locals
  rename_i hvalid
  rw [bool_eq_zero, decide_eq_false_iff_not] at hvalid
  obtain ⟨hs, hf⟩ := sortedRows_finish hH hb rfl hc hI hR ef en (hin hvalid)
    (fun b hb => hf1 b (Or.inl hb)) hf2 pos
  refine h _ _ _ _ ?_ ?_ ?_ ?_ ?_ hs hf
  · yul_locals
  · intro i hi
    yul_locals
  · yul_locals
  · yul_locals
    rfl
  · yul_locals

private theorem SortedRows.saveCount {indices height unique : Word}
    (hs : SortedRows m m' indices rows height front unique 0 1 128)
    (hR : 320 ≤ rows.toNat ∧ rows.toNat + 32 + 32 * (m.load indices).toNat ≤ free m) :
    SortedRows m (m'.store 320#256 unique) indices rows height front unique 0 1 128 := by
  have e320 : (320#256 : Word).toNat = 320 := rfl
  have hmax : free m < 2 ^ 256 := (m.load 64#256).isLt
  have hmax' : free m' < 2 ^ 256 := (m'.load 64#256).isLt
  rw [hs.after] at hmax'
  have hf := hs.start
  have hu := hs.positions.bound
  have hr : (rows + 32#256).toNat = rows.toNat + 32 := toNat_addLit (by omega)
  have keep : ∀ k, k < unique.toNat →
      (m'.store 320#256 unique).load (slotAt front 128 k) = m'.load (slotAt front 128 k) :=
    fun k hk => Machine.load_store_ne _ _ (by rw [slotAt_toNat (by omega)]; omega)
  refine ⟨hs.memory, hs.heightBound, hs.count, hs.start, hs.valid, ⟨hu, ?_, ?_⟩, ?_⟩
  · intro k hk
    rw [keep k hk]
    exact hs.positions.source k hk
  · intro t ht
    obtain ⟨k, hk, er, e⟩ := hs.positions.lookup t ht
    refine ⟨k, hk, ?_, (keep k hk).trans e⟩
    rw [Machine.load_store_ne _ _ (by rw [slotAt_toNat (by omega)]; omega), er]
  · rw [free, Machine.load_store_ne _ _ (by decide)]
    exact hs.after

/-- In three trees the recorded word itself is the position, with no arithmetic to undo. -/
theorem SortedRows.ordinal {indices height unique : Word}
    (hs : SortedRows m m' indices rows height front unique 0 1 128) (t : ℕ)
    (ht : t < (m.load indices).toNat) :
    (m'.load (slotAt (rows + 32#256) 32 t)).toNat < unique.toNat ∧
    m'.load (slotAt front 128 (m'.load (slotAt (rows + 32#256) 32 t)).toNat) =
      queryIndex m indices t := by
  obtain ⟨k, hk, er, e⟩ := hs.positions.lookup t ht
  have := unique.isLt
  have hrow : rowAt 0 1 k = BitVec.ofNat 256 k := by simp [rowAt]
  rw [er, hrow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hk, e⟩

/-- The shared three-tree branch of the WHIR rounds contract. -/
def roundsSortedUniqueBlock : List Stmt :=
  ((noAt (loopAt (yesAt (yesAt Rounds.main 1) 0) 118) 58).drop 34).take 7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rounds_sortedUnique_spec (henv : env.self.funs = funs)
    {l : List Word} (hl : 149 ≤ l.length) {indices height : Word}
    (h768 : m.load 768#256 = indices) (h832 : m.load 832#256 = height)
    (h352 : m.load 352#256 = rows) (hf : 864 ≤ free m)
    (hH : height.toNat ≤ 240)
    (hI : 96 ≤ indices.toNat ∧ indices.toNat + 32 + 32 * (m.load indices).toNat ≤ free m)
    (hR : 320 ≤ rows.toNat ∧ rows.toNat + 32 + 32 * (m.load indices).toNat ≤ free m)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ l' m' front unique, l'.length = l.length → (∀ i, i < 146 → l'.getD i 0 = l.getD i 0) →
      l'.getD 146 0 = m.load 64#256 →
      l'.getD 147 0 = m.load indices → m'.load 320#256 = unique →
      SortedRows m m' indices rows height front unique 0 1 128 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → ¬(320 ≤ i ∧ i < 352) →
        ¬(rows.toNat + 32 ≤ i ∧ i < rows.toNat + 32 + 32 * (m.load indices).toNat) →
        m'.byte i = m.byte i) → Q .next l' m') :
    SExecs R env roundsSortedUniqueBlock l m Q := by
  yul_run using henv
  yul_locals
  rename_i _ v146 h146 _ _ v147 h147 _ _ _ hc
  rw [h768] at h147
  subst v146 v147
  rw [Machine.load_store_ne _ _ (by decide), Machine.load_store_ne _ _ (by decide), h768, h832]
  rw [bool_bool_zero, decide_eq_true_iff, BitVec.lt_def] at hc
  replace hc : (m.load indices).toNat < 65536 := hc
  have hmax : free m < 2 ^ 256 := (m.load 64#256).isLt
  have hi : (indices + 32#256).toNat = indices.toNat + 32 := toNat_addLit (by omega)
  have hr : (rows + 32#256).toNat = rows.toNat + 32 := toNat_addLit (by omega)
  have ep : (m.load 64#256).toNat = free m := rfl
  refine usr_sortKeys_spec (by omega) hc fun mid inR hb hk hin hf1 => ?_
  intro v hv
  subst v
  yul_run using henv
  yul_locals
  let front := m.load 64#256 + m.load indices <<< 5
  let next := front + m.load indices <<< 7
  have ef : front.toNat = free m + 32 * (m.load indices).toNat := by
    unfold front
    rw [slotAt_shl_word, slotAt_toNat (by omega)]
    rfl
  have en : next.toNat = front.toNat + 128 * (m.load indices).toNat := by
    unfold next
    rw [slotAt_shl_word, slotAt_toNat (by omega)]
    rfl
  have er : mid.load 352#256 = (m.store 64#256 next).load 352#256 := by
    have e352 : (352#256 : Word).toNat = 352 := rfl
    exact Machine.load_congr fun b h => hf1 _ (Or.inl (by omega))
  rw [er, Machine.load_store_ne _ _ (by decide), h352,
    show (~~~127#256 : Word) = -128#256 from by decide, ← BitVec.sub_eq_add_neg]
  refine usr_writeUnique_spec (front := front) hc (by omega) ef.symm (by omega) hk
    (fun _ _ => index240_lt _) fun m' unique pos hf2 => ?_
  yul_run
  yul_locals
  rename_i hvalid
  rw [bool_eq_zero, decide_eq_false_iff_not] at hvalid
  obtain ⟨hs, kept⟩ := sortedRows_finish hH hb rfl hc hI ⟨by omega, hR.2⟩ ef en (hin hvalid)
    (fun b hb => hf1 b (Or.inl hb)) hf2 pos
  refine h _ _ _ _ ?_ ?_ ?_ ?_ (Machine.load_store _ _ _) (hs.saveCount hR) ?_
  · yul_locals
  · intro i hi
    yul_locals
  · yul_locals
  · yul_locals
  · intro i hi h1 h2 h3
    rw [Machine.byte_store_ne _ _ (by have : (320#256 : Word).toNat = 320 := rfl; omega)]
    exact kept i hi h1 h3

end ZkEvm
