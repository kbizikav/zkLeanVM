module

public import ZkEvm.BaseLeaf

@[expose] public section

/-!
# Preparing the base-field leaf in Rounds

The point is a dynamic array at the pointer in slot 640. Both branches first compute the
sixteen suffix weights. The width-32 branch expands these according to the first coordinate.
Both transpose the resulting weights and publish the table pointer in slot 512.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {m m₁ m₂ : Machine} {q : List EF} {u v n : ℕ}

/-- The coordinate words in the array. Its length is checked by the Yul. -/
def LeafPoint (m : Machine) (q : List EF) : Prop :=
  ∀ i, i < q.length → m.load (m.load 640#256 + BitVec.ofNat 256 (32 * (i + 1))) =
    packed (q.getD i 0)

private structure Growth (m m' : Machine) (count : ℕ) : Prop where
  next : m'.load 64#256 = m.load 64#256 + BitVec.ofNat 256 count
  kept : ∀ i, ¬(64 ≤ i ∧ i < 96) → ¬(free m ≤ i ∧ i < free m + count) → m'.byte i = m.byte i

private theorem Growth.free_eq (a : Growth m m₁ u) (hf : free m + u < 2 ^ 256) :
    free m₁ = free m + u := by
  unfold free
  rw [a.next]
  exact toNat_addLit hf

private theorem Growth.trans (a : Growth m m₁ u) (b : Growth m₁ m₂ v) (hf : free m + u < 2 ^ 256) :
    Growth m m₂ (u + v) := by
  have := a.free_eq hf
  refine ⟨?_, fun i hi ho => ?_⟩
  · rw [b.next, a.next, BitVec.add_assoc, BitVec.ofNat_add]
  · rw [b.kept i hi (by omega), a.kept i hi (by omega)]

/-- The output keeps the table in the allocated interval and the pointer in the slot
read by all three base-field folds of the next loop. -/
structure PreparedLeaf (m m' : Machine) (q : List EF) (offset : ℕ) : Prop where
  length : m.load (m.load 640#256) = BitVec.ofNat 256 q.length
  tablePtr : m'.load 512#256 = m.load 64#256 + BitVec.ofNat 256 offset
  table : BaseTable m' (m'.load 512#256) (fun i => packed (eqWeight q i)) (2 ^ q.length / 8)
  next : m'.load 64#256 =
    m.load 64#256 + BitVec.ofNat 256 (offset + 320 * (2 ^ q.length / 8))
  kept : ∀ i, ¬(64 ≤ i ∧ i < 96) → ¬(512 ≤ i ∧ i < 544) →
    ¬(free m ≤ i ∧ i < free m + offset + 320 * (2 ^ q.length / 8)) → m'.byte i = m.byte i

private theorem publishLeaf (hq : m.load (m.load 640#256) = BitVec.ofNat 256 q.length)
    (hn : 2 ^ q.length / 8 = n) (hf : 544 ≤ free m) (hf2 : free m + u + 320 * n < 2 ^ 256)
    (a : Growth m m₁ u) (b : Growth m₁ m₂ (320 * n))
    (ht : BaseTable m₂ (m₁.load 64#256) (fun i => packed (eqWeight q i)) n) :
    PreparedLeaf m (m₂.store 512#256 (m₁.load 64#256)) q u := by
  have hfree := a.free_eq (by omega)
  have c := a.trans b (by omega)
  have h512 : (512#256).toNat = 512 := rfl
  refine ⟨hq, by rw [Machine.load_store, a.next], ?_, ?_, ?_⟩
  · rw [Machine.load_store, hn]
    intro g r k hg hr hk
    have haddr : (tableAt (m₁.load 64#256) g r k).toNat = free m₁ + (320 * g + 32 * r + 64 * k) :=
      toNat_addLit (by unfold free at *; omega)
    rw [Machine.load_store_ne _ _ (by omega), ht g r k hg hr hk]
  · rw [Machine.load_store_ne _ _ (by decide), hn, c.next]
  · intro i hi hp ho
    rw [hn] at ho
    rw [Machine.byte_store_ne _ _ (by omega), c.kept i hi (by omega)]

variable {R : Array UInt8 → Prop} {env : Env} {l : List Word}
  {Q : Flow → List Word → Machine → Prop}

/-! ## Four coordinates -/

def prepareLeaf16 : List Stmt := noAt initialFold 18

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem prepareLeaf16_spec (henv : env.self.funs = funs) {a b c d : EF} (hl : 141 ≤ l.length)
    (hf : 544 ≤ free m) (hf2 : free m + 512 < 2 ^ 64) (hp : LeafPoint m [a, b, c, d])
    (h : ∀ l' m', PreparedLeaf m m' [a, b, c, d] 512 → Q .next l' m') :
    SExecs R env prepareLeaf16 l m Q := by
  refine SExecs.append (a := prepareLeaf16.take 5) (b := prepareLeaf16.drop 5) ?_
  yul_run using henv
  rename_i hlen _
  rw [bool_bool_zero, decide_eq_true_eq] at hlen
  refine memory_array_index_access_struct_Statement_dyn_44558_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_struct_Statement_dyn_44560_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_struct_Statement_dyn_44570_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_uint256_dyn_dyn_40836_spec fun _ => ?_
  yul_run using henv
  yul_locals
  subst_vars
  have h0 : m.load (m.load 640#256 + 32#256) = packed a := hp 0 (by simp)
  have h1 : m.load (m.load 640#256 + 64#256) = packed b := hp 1 (by simp)
  have h2 : m.load (m.load 640#256 + 96#256) = packed c := hp 2 (by simp)
  have h3 : m.load (m.load 640#256 + 128#256) = packed d := hp 3 (by simp)
  rw [h0, h1, h2, h3]
  refine fun_computeDim4EqWeights_spec henv (by omega) (by omega) fun m₁ hw hn hk => ?_
  intro p he
  subst p
  have a₁ : Growth m m₁ 512 := ⟨hn, hk⟩
  have hm := a₁.free_eq (by omega)
  have haddr : (m.load 64#256).toNat = free m := rfl
  refine SExecs.nil ?_
  rw [andThen_next]
  refine SExecs.append (a := prepareTable16) (b := prepareLeaf16.drop 9) ?_
  refine prepareTable16_spec (src := m.load 64#256) (by simpa) (by omega) (by omega)
    (by yul_locals) (by omega) fun l' m₂ hptr ht hnext hk' => ?_
  rw [andThen_next]
  yul_run
  rw [hptr]
  refine h _ _ (publishLeaf (n := 2) hlen (by norm_num) hf (by omega) a₁ ⟨hnext, hk'⟩ (ht.congr ?_))
  intro i hi
  exact (hw i hi).trans (dim4_weight a b c d i)

/-! ## Expanding to five coordinates -/

private theorem Growth.write (a : Growth m m₁ u) {addr : Word} (x : Word) (hf : 128 ≤ free m)
    (ha : free m ≤ addr.toNat) (hb : addr.toNat + 32 ≤ free m + u) :
    Growth m (m₁.store addr x) u := by
  have := c64
  refine ⟨?_, fun i h64 hreg => ?_⟩
  · rw [Machine.load_store_ne _ _ (by omega), a.next]
  · rw [Machine.byte_store_ne _ _ (by omega), a.kept i h64 hreg]

private theorem Growth.read (a : Growth m m₁ u) {addr : Word}
    (ha : 96 ≤ addr.toNat) (hb : addr.toNat + 32 ≤ free m) : m₁.load addr = m.load addr :=
  load_kept fun i _ _ => a.kept i (by omega) (by omega)

/-- A single iteration writes one element of each half. The index modulo 16 is its
iteration number in both halves. -/
private structure Expanding (m m' : Machine) (p : EF) (q : List EF) (t : ℕ) : Prop where
  growth : Growth m m' 1024
  written : ∀ i, i < 32 → i % 16 < t →
    weightAt m' (m.load 64#256) i = packed (eqWeight (p :: q) i)

variable {p : EF} {t : ℕ}

private theorem Expanding.start (m : Machine) (p : EF) (q : List EF) :
    Expanding m (m.store 64#256 (m.load 64#256 + 1024#256)) p q 0 := by
  have := c64
  exact ⟨⟨Machine.load_store _ _ _, fun i h _ => Machine.byte_store_ne _ _ (by omega)⟩,
    fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem weightHigh (x : Word) (t : ℕ) :
    x + BitVec.ofNat 256 (32 * (t + 16)) = x + BitVec.ofNat 256 (32 * t) + 512#256 := by
  rw [show 32 * (t + 16) = 32 * t + 512 by omega, BitVec.ofNat_add, BitVec.add_assoc]

private theorem Expanding.step (a : Expanding m m₁ p q t) (hq : q.length = 4)
    (hf : 128 ≤ free m) (hf2 : free m < 2 ^ 64) (ht : t < 16) :
    let addr := m.load 64#256 + BitVec.ofNat 256 (32 * t)
    let w := eqWeight q t
    Expanding m ((m₁.store addr (packed (w - w * p))).store (addr + 512#256) (packed (w * p)))
      p q (t + 1) := by
  dsimp only
  have h0 : (m.load 64#256 + BitVec.ofNat 256 (32 * t)).toNat = free m + 32 * t :=
    toNat_addLit (by unfold free at hf2; omega)
  have h1 : (m.load 64#256 + BitVec.ofNat 256 (32 * t) + 512#256).toNat = free m + 32 * t + 512 := by
    rw [toNat_addLit (by omega), h0]
  refine ⟨(a.growth.write _ hf (by omega) (by omega)).write _ hf (by omega) (by omega), ?_⟩
  intro i hi hit
  by_cases prev : i % 16 < t
  · have haddr : (m.load 64#256 + BitVec.ofNat 256 (32 * i)).toNat = free m + 32 * i :=
      toNat_addLit (by unfold free at hf2; omega)
    unfold weightAt
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
    exact a.written i hi prev
  · rw [eqWeight_cons, hq, show 2 ^ 4 = 16 by decide]
    unfold weightAt
    rcases show i = t ∨ i = t + 16 by omega with rfl | rfl
    · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store, ite_eq_left ht]
    · rw [weightHigh, Machine.load_store, ite_eq_right (by omega), Nat.add_sub_cancel]

def prepareLeaf32 : List Stmt := yesAt (yesAt initialFold 18) 0

private def expandLeaf32 : List Stmt := (prepareLeaf32.drop 6).take 4

private theorem shl5_eq (i : ℕ) : BitVec.ofNat 256 i <<< 5 = BitVec.ofNat 256 (32 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem expandLeaf32_spec (henv : env.self.funs = funs) {src : Word}
    (hl : 127 ≤ l.length) (hf : 128 ≤ free m) (hf2 : free m < 2 ^ 64)
    (hp : l.getD 109 0 = packed p) (hq : q.length = 4)
    (hsrc : l.getD 108 0 = src) (hs : 96 ≤ src.toNat ∧ src.toNat + 512 ≤ free m)
    (hw : ∀ i, i < 16 → weightAt m src i = packed (eqWeight q i))
    (h : ∀ l' : List Word, ∀ m', 127 ≤ l'.length → l'.getD 110 0 = m.load 64#256 →
      Growth m m' 1024 →
      (∀ i, i < 32 → weightAt m' (m.load 64#256) i = packed (eqWeight (p :: q) i)) →
      Q .next l' m') :
    SExecs R env expandLeaf32 l m Q := by
  yul_run
  yul_locals
  rename_i _ dst hd _ j hj
  subst dst j
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m' => ∃ t : ℕ, t ≤ 16 ∧ 127 ≤ l'.length ∧ l'.getD 108 0 = src ∧
      l'.getD 109 0 = packed p ∧ l'.getD 110 0 = m.load 64#256 ∧
      l'.getD 111 0 = BitVec.ofNat 256 t ∧ Expanding m m' p q t)
    ⟨0, Nat.zero_le _, by simpa, by yul_locals; exact hsrc, by yul_locals; exact hp,
      by yul_locals, by yul_locals, Expanding.start _ _ _⟩ ?_
  rintro l' m' ⟨t, ht, hl', hsrc', hp', hd, hj, a⟩
  yul_run using henv
  · rename_i hge
    rw [bool_eq_zero, decide_eq_false_iff_not, hj, BitVec.lt_def, BitVec.toNat_ofNat,
      show (16#256).toNat = 16 from rfl] at hge
    have ht' : t = 16 := by omega
    subst t
    exact h l' m' hl' hd a.growth (fun i hi => a.written i hi (Nat.mod_lt _ (by decide)))
  refine fun_mulPacked_spec ?_
  intro prod eprod
  yul_run using henv
  refine fun_sub_b_spec ?_
  intro diff ediff
  yul_run using henv
  yul_locals
  rename_i hlt off hoff value dst j _ hvalue hdst _ _ hj'
  rw [bool_ne_zero, decide_eq_true_eq, hj, BitVec.lt_def, BitVec.toNat_ofNat,
    show (16#256).toNat = 16 from rfl] at hlt
  have ht' : t < 16 := by omega
  have haddr : (src + BitVec.ofNat 256 (32 * t)).toNat = src.toNat + 32 * t :=
    toNat_addLit (by omega)
  rw [hj, shl5_eq] at hoff
  rw [hoff, hsrc', a.growth.read (by omega) (by omega)] at hvalue
  change value = weightAt m src t at hvalue
  rw [hw t ht'] at hvalue
  rw [hvalue, hp', mulW_packed] at eprod
  rw [hvalue, eprod, subW_packed] at ediff
  rw [hd, hoff] at hdst
  rw [hj, ofNat_succ] at hj'
  refine fun _ => ⟨t + 1, ht', hl', hsrc', hp', hd, hj', ?_⟩
  rw [hdst, ediff, eprod]
  exact a.step hq hf hf2 ht'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem prepareLeaf32_spec (henv : env.self.funs = funs) {a b c d : EF} (hl : 127 ≤ l.length)
    (hf : 672 ≤ free m) (hf2 : free m + 1536 < 2 ^ 64) (hp : LeafPoint m [p, a, b, c, d])
    (hs : 96 ≤ (m.load 640#256).toNat ∧ (m.load 640#256).toNat + 64 ≤ free m)
    (h : ∀ l' m', PreparedLeaf m m' [p, a, b, c, d] 1536 → Q .next l' m') :
    SExecs R env prepareLeaf32 l m Q := by
  refine SExecs.append (a := prepareLeaf32.take 6) (b := prepareLeaf32.drop 6) ?_
  yul_run using henv
  rename_i hlen _
  rw [bool_bool_zero, decide_eq_true_eq] at hlen
  refine memory_array_index_access_struct_Statement_dyn_44560_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_struct_Statement_dyn_44570_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_uint256_dyn_dyn_40836_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_uint256_dyn_dyn_40837_spec fun _ => ?_
  yul_run using henv
  yul_locals
  subst_vars
  have h0 : m.load (m.load 640#256 + 32#256) = packed p := hp 0 (by simp)
  have h1 : m.load (m.load 640#256 + 64#256) = packed a := hp 1 (by simp)
  have h2 : m.load (m.load 640#256 + 96#256) = packed b := hp 2 (by simp)
  have h3 : m.load (m.load 640#256 + 128#256) = packed c := hp 3 (by simp)
  have h4 : m.load (m.load 640#256 + 160#256) = packed d := hp 4 (by simp)
  rw [h1, h2, h3, h4]
  refine fun_computeDim4EqWeights_spec henv (by omega) (by omega) fun m₁ hw hn hk => ?_
  intro ptr he
  subst ptr
  have a₁ : Growth m m₁ 512 := ⟨hn, hk⟩
  have hm := a₁.free_eq (by omega)
  have haddr : (m.load 64#256).toNat = free m := rfl
  yul_run using henv
  refine memory_array_index_access_struct_Statement_dyn_44558_spec fun _ => ?_
  intro _ vp hvp
  -- Solc postpones the first coordinate load until the suffix allocation has completed.
  have hhead : (m.load 640#256 + 32#256).toNat = (m.load 640#256).toNat + 32 :=
    toNat_addLit (by omega)
  rw [a₁.read (addr := 640#256) (by decide) (by exact hf),
    a₁.read (by omega) (by omega), h0] at hvp
  subst vp
  refine SExecs.nil ?_
  rw [andThen_next]
  refine SExecs.append (a := expandLeaf32) (b := prepareLeaf32.drop 10) ?_
  refine expandLeaf32_spec henv (p := p) (q := [a, b, c, d]) (src := m.load 64#256)
    (by simpa) (by omega) (by omega) (by yul_locals) rfl (by yul_locals)
    (by omega) (fun i hi => (hw i hi).trans (dim4_weight a b c d i))
    fun l₂ m₂ hl₂ hsrc a₂ hw' => ?_
  rw [andThen_next]
  have a₁₂ : Growth m m₂ 1536 := a₁.trans a₂ (by omega)
  have hfree := a₂.free_eq (by omega)
  have haddr' : (m₁.load 64#256).toNat = free m₁ := rfl
  refine SExecs.append (a := prepareTable32) (b := prepareLeaf32.drop 14) ?_
  refine prepareTable32_spec hl₂ (by omega) (by omega) hsrc (by omega)
    fun l' m₃ hptr ht hnext hk' => ?_
  rw [andThen_next]
  yul_run
  rw [hptr]
  exact h _ _ (publishLeaf (n := 4) hlen (by norm_num) (by omega) (by omega)
    a₁₂ ⟨hnext, hk'⟩ (ht.congr hw'))

end ZkEvm
