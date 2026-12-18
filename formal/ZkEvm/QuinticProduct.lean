module

public import ZkEvm.QuinticRun
public import ZkEvm.Alloc

@[expose] public section

/-! The scratch buffers used in the optimized quintic multiplication. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m m' : Machine}

/-- All three buffers are completely overwritten. Only the allocator and the old
memory below its starting point are needed from each calldatacopy. -/
private structure Reserve (m m' : Machine) (n : ℕ) : Prop where
  next : free m' = free m + n
  fit : free m' < 2 ^ 64
  kept : ∀ i, i < free m → ¬ (64 ≤ i ∧ i < 96) → m'.byte i = m.byte i

private theorem reserve {k : ℕ} (hf : 128 ≤ free m) (fit : free m + k < 2 ^ 64)
    (data : List UInt8) :
    Reserve m ((m.store 64#256 (m.load 64#256 + BitVec.ofNat 256 k)).write
      (m.load 64#256).toNat data) k := by
  have := c64
  have fm : (m.load 64#256).toNat = free m := rfl
  have he : free ((m.store 64#256 (m.load 64#256 + BitVec.ofNat 256 k)).write
      (m.load 64#256).toNat data) = free m + k := by
    rw [free, Machine.load_write_ne _ _ (Or.inl (by omega)), Machine.load_store,
      toNat_addLit (by omega), fm]
  refine ⟨he, by omega, fun i hi hn => ?_⟩
  rw [Machine.byte_write_ne _ _ (Or.inl (by omega)), Machine.byte_store_ne _ _ (by omega)]

private theorem Reserve.trans {n k : ℕ} {m'' : Machine} (a : Reserve m m' n)
    (b : Reserve m' m'' k) : Reserve m m'' (n + k) := by
  have := a.next
  refine ⟨by rw [b.next, a.next, Nat.add_assoc], b.fit, fun i hi hn => ?_⟩
  exact (b.kept i (by omega) hn).trans (a.kept i hi hn)

private theorem Reserve.block {n : ℕ} {a : Word} {f : ℕ → EF} (r : Reserve m m' n)
    (ha : 96 ≤ a.toNat ∧ a.toNat + 160 ≤ free m) (arr : Blk m a 5 f) : Blk m' a 5 f := by
  have := r.next
  have := r.fit
  exact arr.kept (by omega) fun i h1 h2 => r.kept i (by omega) (by omega)

private theorem Reserve.below {m'' : Machine} {n : ℕ} (r : Reserve m m' n) (hf : 128 ≤ free m)
    (kept : ∀ i, i < free m → m''.byte i = m'.byte i) : Reserve m m'' n := by
  have := c64
  have eq : free m'' = free m' := by
    rw [free, load_kept (fun j h₁ h₂ => kept j (by omega))]
    rfl
  exact ⟨eq.trans r.next, eq.symm ▸ r.fit, fun i hi hn => (kept i hi).trans (r.kept i hi hn)⟩

set_option maxHeartbeats 1400000 in
private theorem low_product (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {l : List Word} (hl : 50 ≤ l.length) {a b : Word} {as bs : List EF}
    (al : l.getD 0 0 = a) (bl : l.getD 1 0 = b)
    (hA : Blk m a 5 fun k => as.getD k 0) (hB : Blk m b 5 fun k => bs.getD k 0)
    (ha : 96 ≤ a.toNat ∧ a.toNat + 160 ≤ free m) (hb : 96 ≤ b.toNat ∧ b.toNat + 160 ≤ free m)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m' p, 50 ≤ l'.length → (∀ i, i < 2 → l'.getD i 0 = l.getD i 0) →
      l'.getD 2 0 = m.load 64#256 → l'.getD 3 0 = m.load 64#256 → l'.getD 4 0 = p →
      l'.getD 6 0 = a + 64#256 → l'.getD 8 0 = b + 64#256 →
      l'.getD 10 0 = packed (as.getD 2 0 * bs.getD 2 0) →
      l'.getD 12 0 = a + 32#256 → l'.getD 15 0 = b + 32#256 →
      Reserve m m' 448 → p.toNat = free m + 160 → Blk m' p 4 (karaLow as bs) →
      Q .next l' m') :
    SExecs R env (fun_quinticProduct.body.take 19) l m Q := by
  yul_run using henv
  refine allocate_memory_37062_spec fun fit => ?_
  rw [one_one]
  yul_run using henv
  yul_locals
  rename_i q hq prev _ p t _ i j k e _ hprev hp ht hz _ hi _ hj hk _ he
  subst hprev hq ht
  have first := reserve hf fit
    (readBytes env.calldata (BitVec.ofNat 256 env.calldata.size).toNat (160#256).toNat)
  generalize ((m.store 64#256 (m.load 64#256 + 160#256)).write (m.load 64#256).toNat
    (readBytes env.calldata (BitVec.ofNat 256 env.calldata.size).toNat (160#256).toNat)) = m₁ at *
  subst hp
  have top : free m₁ + 288 < 2 ^ 64 := allocationLimit (k := 288) (by decide) (by assumption)
  have next := first.next
  have second := reserve (m := m₁) (by omega) top
    (readBytes env.calldata (BitVec.ofNat 256 env.calldata.size).toNat (288#256).toNat)
  generalize ((m₁.store 64#256 (m₁.load 64#256 + 288#256)).write (m₁.load 64#256).toNat
    (readBytes env.calldata (BitVec.ofNat 256 env.calldata.size).toNat (288#256).toNat)) = m₂ at *
  have both : Reserve m m₂ 448 := first.trans second
  have A := both.block ha hA
  have B := both.block hb hB
  subst hi hj hk he
  rw [al, bl, A.at64 (by decide), B.at64 (by decide)]
  refine fun_mulPacked_spec ?_
  rw [one_one, mulW_packed]
  yul_run using henv
  yul_locals
  rename_i c hc x a₁ y u b₁ _ hx ha₁ _ hy _ hu hb₁ _
  subst hc hx ha₁ hy hu hb₁
  simp only [al, bl, A.zero (by decide), A.at32 (by decide),
    B.zero (by decide), B.at32 (by decide)]
  refine kara_block henv (by unfold free at top; omega) fun m₃ arr kept => ?_
  yul_run
  refine h _ _ (m₁.load 64#256) (by simpa only [List.length_set] using hl) ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ next arr
  · intro i hi
    simp (disch := omega) only [getD_set_ne]
  all_goals try solve | yul_locals
  refine both.below hf fun i hi => kept i (Or.inl ?_)
  change i < free m₁
  omega

set_option maxHeartbeats 1400000 in
private theorem high_product (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {l : List Word} (hl : 50 ≤ l.length) {a b : Word} {as bs : List EF}
    (al : l.getD 0 0 = a) (bl : l.getD 1 0 = b)
    (a₂ : l.getD 6 0 = a + 64#256) (b₂ : l.getD 8 0 = b + 64#256)
    (c : l.getD 10 0 = packed (as.getD 2 0 * bs.getD 2 0))
    (a₁ : l.getD 12 0 = a + 32#256) (b₁ : l.getD 15 0 = b + 32#256)
    (hA : Blk m a 5 fun k => as.getD k 0) (hB : Blk m b 5 fun k => bs.getD k 0)
    (ha : 96 ≤ a.toNat ∧ a.toNat + 160 ≤ free m) (hb : 96 ≤ b.toNat ∧ b.toNat + 160 ≤ free m)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', 50 ≤ l'.length → (∀ i, i < 16 → l'.getD i 0 = l.getD i 0) →
      l'.getD 16 0 = m.load 64#256 →
      l'.getD 19 0 = a + 96#256 → l'.getD 22 0 = a + 128#256 →
      l'.getD 26 0 = b + 96#256 → l'.getD 29 0 = b + 128#256 →
      Reserve m m' 128 → Blk m' (m.load 64#256) 4 (karaSum as bs) → Q .next l' m') :
    SExecs R env ((fun_quinticProduct.body.drop 19).take 19) l m Q := by
  yul_run using henv
  yul_locals
  rename_i z hz endp _ x u he guard _ _ hx hu _
  subst he hz hx hu
  have fit : free m + 128 < 2 ^ 64 := allocationLimit (k := 128) (by decide) guard
  have r := reserve hf fit
    (readBytes env.calldata (BitVec.ofNat 256 env.calldata.size).toNat (128#256).toNat)
  generalize ((m.store 64#256 (m.load 64#256 + 128#256)).write (m.load 64#256).toNat
    (readBytes env.calldata (BitVec.ofNat 256 env.calldata.size).toNat (128#256).toNat)) = m₁ at *
  have A := r.block ha hA
  have B := r.block hb hB
  repeat
    refine usr_addLanes_spec ?_
    rw [one_one]
    yul_run using henv
  yul_locals
  subst_vars
  simp only [a₁, b₁, a₂, b₂, c, A.zero (by decide), A.at32 (by decide), A.at64 (by decide),
    A.at96 (by decide), A.at128 (by decide), B.zero (by decide), B.at32 (by decide),
    B.at64 (by decide), B.at96 (by decide), B.at128 (by decide), addW_packed]
  refine kara_block henv fit fun m₂ arr kept => ?_
  yul_run
  refine h _ _ (by simpa only [List.length_set] using hl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ arr
  · intro i hi
    simp (disch := omega) only [getD_set_ne]
  all_goals try solve | yul_locals
  exact r.below hf fun i hi => kept i (Or.inl hi)

set_option maxHeartbeats 1200000 in
/-- The new implementation allocates the five-word result, nine coefficients
and four additional words for the second Karatsuba multiplication. -/
theorem fun_quinticProduct_spec (henv : env.self.funs = funs)
    (hf : 128 ≤ free m) {a b : Word} {as bs : List EF} {Q : List Word → Machine → Prop}
    (hA : Blk m a 5 fun k => as.getD k 0) (hB : Blk m b 5 fun k => bs.getD k 0)
    (ha : 96 ≤ a.toNat ∧ a.toNat + 160 ≤ free m) (hb : 96 ≤ b.toNat ∧ b.toNat + 160 ≤ free m)
    (h : ∀ m', Blk m' (m.load 64#256) 5 (fun k => (quinticMul as bs).getD k 0) →
      free m' = free m + 576 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_quinticProduct [a, b] m Q := by
  refine SCall.intro ?_
  refine SExecs.append (a := fun_quinticProduct.body.take 19)
    (b := fun_quinticProduct.body.drop 19) ?_
  refine low_product (l := [a, b] ++ List.replicate 48 0) (a := a) (b := b) (as := as) (bs := bs) henv hf
    (by simp) rfl rfl hA hB ha hb
    fun l m₁ p hl same hq hr hp a₂ b₂ hc a₁ b₁ first start low => ?_
  rw [andThen_next]
  have h1 := first.next
  refine SExecs.append (a := (fun_quinticProduct.body.drop 19).take 19)
    (b := fun_quinticProduct.body.drop 38) ?_
  refine high_product (l := l) (a := a) (b := b) (as := as) (bs := bs) henv (by omega) hl (same 0 (by decide)) (same 1 (by decide))
    a₂ b₂ hc a₁ b₁ (first.block ha hA) (first.block hb hB) (by omega) (by omega)
    fun l' m₂ hl' prev hz ha3 ha4 hb3 hb4 second high => ?_
  rw [andThen_next]
  have h2 := second.next
  have fit := second.fit
  have hz' : (m₁.load 64#256).toNat = free m₁ := rfl
  have hq' : (m.load 64#256).toNat = free m := rfl
  have both : Reserve m m₂ 576 := first.trans second
  have keptLow : Blk m₂ p 4 (karaLow as bs) :=
    low.kept (by omega) fun i hi hi' => second.kept i (by omega) (by omega)
  refine product_tail henv hl' ((prev 3 (by decide)).trans hr) ((prev 4 (by decide)).trans hp)
    ((prev 10 (by decide)).trans hc) hz ha3 ha4 hb3 hb4 (both.block ha hA) (both.block hb hB)
    keptLow high (by omega) (by omega) (by omega) fun t m₃ res arr rest => ?_
  have final := both.below hf rest
  change Q [t.getD 2 0] m₃
  rw [res, prev 2 (by decide), hq]
  exact h m₃ arr final.next final.fit final.kept

end ZkEvm
