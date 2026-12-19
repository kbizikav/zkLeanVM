module

public import ZkEvm.Quintic

@[expose] public section

/-! The optimized constraint evaluator's quintic multiplication and scratch memory. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}
variable {p : Word} {n : ℕ} {f : ℕ → EF}

theorem Blk.zero (a : Blk m p n f) (h : 0 < n) : m.load p = packed (f 0) := by
  simpa only [show (BitVec.ofNat 256 0 <<< 5 : Word) = 0#256 from rfl, BitVec.add_zero]
    using a 0 h

theorem Blk.at32 (a : Blk m p n f) (h : 1 < n) :
    m.load (p + 32#256) = packed (f 1) := a 1 h

theorem Blk.at64 (a : Blk m p n f) (h : 2 < n) :
    m.load (p + 64#256) = packed (f 2) := a 2 h

theorem Blk.at96 (a : Blk m p n f) (h : 3 < n) :
    m.load (p + 96#256) = packed (f 3) := a 3 h

theorem Blk.at128 (a : Blk m p n f) (h : 4 < n) :
    m.load (p + 128#256) = packed (f 4) := a 4 h

private theorem extendBlock (a : Blk m p n f) (hp : p.toNat + 32 * (n + 1) < 2 ^ 64) :
    Blk (m.store (p + BitVec.ofNat 256 n <<< 5) (packed (f n))) p (n + 1) f := by
  intro j hj
  by_cases h : j = n
  · subst h
    exact Machine.load_store _ _ _
  have := blk_toNat (p := p) (k := n) (by omega)
  have := blk_toNat (p := p) (k := j) (by omega)
  rw [Machine.load_store_ne _ _ (by omega)]
  exact a _ (by omega)

set_option maxHeartbeats 1000000 in
theorem kara_block (henv : env.self.funs = funs)
    {a b c d e f : EF} {Q : List Word → Machine → Prop}
    (hp : p.toNat + 128 < 2 ^ 64)
    (h : ∀ m', Blk m' p 4 (fun i => (lowFour a b c d e f).getD i 0) →
      (∀ i, i < p.toNat ∨ p.toNat + 128 ≤ i → m'.byte i = m.byte i) → Q [] m') :
    SCall R env fun_karatsuba3
      [p, packed a, packed b, packed c, packed d, packed e, packed f, packed (c*f)] m Q := by
  refine fun_karatsuba3_spec henv (h _ ?_ (fun i hi => ?_))
  · have first : Blk (m.store p (packed (a*d))) p 1
        (fun i => (lowFour a b c d e f).getD i 0) := by
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [show (BitVec.ofNat 256 0 <<< 5 : Word) = 0#256 from rfl, BitVec.add_zero]
      exact Machine.load_store _ _ _
    have e1 := extendBlock first (by omega)
    have e2 := extendBlock e1 (by omega)
    have e3 := extendBlock e2 (by omega)
    exact e3
  · have e32 : (p + 32#256).toNat = p.toNat + 32 := toNat_addLit (by omega)
    have e64 : (p + 64#256).toNat = p.toNat + 64 := toNat_addLit (by omega)
    have e96 : (p + 96#256).toNat = p.toNat + 96 := toNat_addLit (by omega)
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

/-- The last loop copies the five reduced coefficients to the result array. -/
private theorem copy_product {l : List Word} (hl : 50 ≤ l.length)
    {q : Word} (hr : l.getD 3 0 = q) (hp : l.getD 4 0 = p)
    (src : Blk m p 5 f) (sep : q.toNat + 160 ≤ p.toNat) (fit : p.toNat + 160 < 2 ^ 64)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', l'.getD 2 0 = l.getD 2 0 → Blk m' q 5 f →
      (∀ i, i < q.toNat ∨ q.toNat + 160 ≤ i → m'.byte i = m.byte i) → Q .next l' m') :
    SExecs R env (fun_quinticProduct.body.drop 59) l m Q := by
  yul_run
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m' => ∃ i : ℕ, i ≤ 5 ∧ l'.length = l.length ∧
    l'.getD 2 0 = l.getD 2 0 ∧ l'.getD 3 0 = q ∧ l'.getD 4 0 = p ∧
    l'.getD 48 0 = BitVec.ofNat 256 i ∧ Blk m' q i f ∧
    ∀ j, j < q.toNat ∨ q.toNat + 160 ≤ j → m'.byte j = m.byte j) ?_ ?_
  · rename_i w hw
    subst hw
    refine ⟨0, by decide, by simp, getD_set_ne (by decide), ?_, ?_,
      getD_set_self (by omega), fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
    · rw [getD_set_ne (by decide), hr]
    · rw [getD_set_ne (by decide), hp]
  rintro l' m' ⟨i, hi, hl', hc, hq, hb, hi', arr, kept⟩
  have hN : (BitVec.ofNat 256 i : Word).toNat = i := ofNat_toNat_lt (by omega)
  yul_run
  · rename_i hz
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hi', hN,
      show (5#256 : Word).toNat = 5 by rfl] at hz
    exact h _ _ hc (by rwa [show 5 = i by omega]) kept
  · yul_locals
    rename_i hlt v hv j _ _ hj
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hi', hN,
      show (5#256 : Word).toNat = 5 by rfl] at hlt
    subst hv hj
    have qs := blk_toNat (p := q) (k := i) (by omega)
    have ps := blk_toNat (p := p) (k := i) (by omega)
    rw [hi', hb, hq, load_kept (fun j a b => kept j (by omega)), src i hlt, ← BitVec.ofNat_add]
    refine fun _ => ⟨i + 1, hlt, hl', hc, rfl, rfl, rfl, extendBlock arr (by omega), fun j hj => ?_⟩
    rw [Machine.byte_store_ne _ _ (by omega)]
    exact kept j hj

private theorem finish_product (henv : env.self.funs = funs) {l : List Word} (hl : 50 ≤ l.length)
    {as bs : List EF} {q : Word} (hr : l.getD 3 0 = q) (hp : l.getD 4 0 = p)
    (src : Blk m p 9 (fun j => (karaCoeffs as bs).getD j 0))
    (sep : q.toNat + 160 ≤ p.toNat) (fit : p.toNat + 288 < 2 ^ 64)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', l'.getD 2 0 = l.getD 2 0 →
      Blk m' q 5 (fun j => (quinticMul as bs).getD j 0) →
      (∀ i, i < q.toNat → m'.byte i = m.byte i) → Q .next l' m') :
    SExecs R env (fun_quinticProduct.body.drop 57) l m Q := by
  refine SExecs.append (a := (fun_quinticProduct.body.drop 57).take 2)
    (b := fun_quinticProduct.body.drop 59) ?_
  refine reduceQuintic_spec henv (by omega) fun l' len same => ?_
  rw [andThen_next, hp]
  obtain ⟨b, kept⟩ := reduced_product src fit
  refine copy_product (by omega) ((same 3 (by decide)).trans hr)
    ((same 4 (by decide)).trans hp) b sep (by omega) fun t m' he arr rest => ?_
  exact h t m' (he.trans (same 2 (by decide))) arr fun i hi =>
    (rest i (Or.inl hi)).trans (kept i (Or.inl (by omega)))

abbrev karaLow (as bs : List EF) (i : ℕ) :=
  (lowFour (as.getD 0 0) (as.getD 1 0) (as.getD 2 0)
    (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0)).getD i 0

abbrev karaSum (as bs : List EF) (i : ℕ) :=
  (lowFour (as.getD 0 0 + as.getD 3 0) (as.getD 1 0 + as.getD 4 0) (as.getD 2 0)
    (bs.getD 0 0 + bs.getD 3 0) (bs.getD 1 0 + bs.getD 4 0) (bs.getD 2 0)).getD i 0

set_option maxHeartbeats 2200000 in
private theorem combine_product (henv : env.self.funs = funs) {l : List Word} (hl : 50 ≤ l.length)
    {a b z : Word} {as bs : List EF} (hp : l.getD 4 0 = p)
    (hc : l.getD 10 0 = packed (as.getD 2 0 * bs.getD 2 0)) (hz : l.getD 16 0 = z)
    (ha3 : l.getD 19 0 = a + 96#256) (ha4 : l.getD 22 0 = a + 128#256)
    (hb3 : l.getD 26 0 = b + 96#256) (hb4 : l.getD 29 0 = b + 128#256)
    (ha : Blk m a 5 fun i => as.getD i 0) (hb : Blk m b 5 fun i => bs.getD i 0)
    (lo : Blk m p 4 (karaLow as bs)) (hi : Blk m z 4 (karaSum as bs))
    (base : p.toNat + 288 ≤ z.toNat)
    (fit : z.toNat + 128 < 2 ^ 64)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', 50 ≤ l'.length → (∀ i, i < 5 → l'.getD i 0 = l.getD i 0) →
      Blk m' p 9 (fun j => (karaCoeffs as bs).getD j 0) →
      (∀ i, i < p.toNat → m'.byte i = m.byte i) → Q .next l' m') :
    SExecs R env ((fun_quinticProduct.body.drop 38).take 19) l m Q := by
  yul_run using henv
  repeat
    first
    | refine usr_addLanes_c_spec ?_
    | refine usr_subLanes_d_spec ?_
    | refine fun_mulPacked_spec ?_
    rw [one_one]
    yul_run using henv
  yul_locals
  subst_vars
  have p32 : (l.getD 4 0 + 32#256).toNat = (l.getD 4 0).toNat + 32 := toNat_addLit (by omega)
  have p64 : (l.getD 4 0 + 64#256).toNat = (l.getD 4 0).toNat + 64 := toNat_addLit (by omega)
  have p96 : (l.getD 4 0 + 96#256).toNat = (l.getD 4 0).toNat + 96 := toNat_addLit (by omega)
  have p128 : (l.getD 4 0 + 128#256).toNat = (l.getD 4 0).toNat + 128 := toNat_addLit (by omega)
  have p160 : (l.getD 4 0 + 160#256).toNat = (l.getD 4 0).toNat + 160 := toNat_addLit (by omega)
  have p192 : (l.getD 4 0 + 192#256).toNat = (l.getD 4 0).toNat + 192 := toNat_addLit (by omega)
  have p224 : (l.getD 4 0 + 224#256).toNat = (l.getD 4 0).toNat + 224 := toNat_addLit (by omega)
  have p256 : (l.getD 4 0 + 256#256).toNat = (l.getD 4 0).toNat + 256 := toNat_addLit (by omega)
  have z32 : (l.getD 16 0 + 32#256).toNat = (l.getD 16 0).toNat + 32 := toNat_addLit (by omega)
  have z64 : (l.getD 16 0 + 64#256).toNat = (l.getD 16 0).toNat + 64 := toNat_addLit (by omega)
  have z96 : (l.getD 16 0 + 96#256).toNat = (l.getD 16 0).toNat + 96 := toNat_addLit (by omega)
  refine h _ _ (by simpa only [List.length_set] using hl) ?_ ?_ ?_
  · intro i hi'
    simp (disch := omega) only [getD_set_ne]
  · simp (disch := omega) only [Machine.load_store_ne, ha3, ha4, hb3, hb4, hc]
    simp only [lo.zero (by decide), lo.at32 (by decide), lo.at64 (by decide),
      lo.at96 (by decide), hi.zero (by decide), hi.at32 (by decide), hi.at64 (by decide),
      hi.at96 (by decide), ha.at96 (by decide), ha.at128 (by decide), hb.at96 (by decide),
      hb.at128 (by decide), mulW_packed, addW_packed, subW_packed]
    have low : Blk m (l.getD 4 0) 3 (fun i => (karaCoeffs as bs).getD i 0) := by
      intro i hn
      have hlt : i < 4 := by omega
      rw [lo i hlt]
      interval_cases i <;> rfl
    have c3 := extendBlock low (by omega)
    have c4 := extendBlock c3 (by omega)
    have c5 := extendBlock c4 (by omega)
    have c6 := extendBlock c5 (by omega)
    have c7 := extendBlock c6 (by omega)
    have c8 := extendBlock c7 (by omega)
    simp only [Nat.reduceAdd, karaCoeffs, karaLow, karaSum, lowFour, List.getD_cons_succ,
      List.getD_cons_zero] at c8 ⊢
    exact c8
  · intro i hi'
    simp (disch := omega) only [Machine.byte_store_ne]

/-- Recombine the two half products before reducing and copying into the output. -/
theorem product_tail (henv : env.self.funs = funs) {l : List Word} (hl : 50 ≤ l.length)
    {a b q z : Word} {as bs : List EF} (hr : l.getD 3 0 = q) (hp : l.getD 4 0 = p)
    (hc : l.getD 10 0 = packed (as.getD 2 0 * bs.getD 2 0)) (hz : l.getD 16 0 = z)
    (ha3 : l.getD 19 0 = a + 96#256) (ha4 : l.getD 22 0 = a + 128#256)
    (hb3 : l.getD 26 0 = b + 96#256) (hb4 : l.getD 29 0 = b + 128#256)
    (ha : Blk m a 5 fun i => as.getD i 0) (hb : Blk m b 5 fun i => bs.getD i 0)
    (lo : Blk m p 4 (karaLow as bs)) (hi : Blk m z 4 (karaSum as bs))
    (sep : q.toNat + 160 ≤ p.toNat) (base : p.toNat + 288 ≤ z.toNat)
    (fit : z.toNat + 128 < 2 ^ 64)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', l'.getD 2 0 = l.getD 2 0 →
      Blk m' q 5 (fun j => (quinticMul as bs).getD j 0) →
      (∀ i, i < q.toNat → m'.byte i = m.byte i) → Q .next l' m') :
    SExecs R env (fun_quinticProduct.body.drop 38) l m Q := by
  refine SExecs.append (a := (fun_quinticProduct.body.drop 38).take 19)
    (b := fun_quinticProduct.body.drop 57) ?_
  refine combine_product henv hl hp hc hz ha3 ha4 hb3 hb4 ha hb lo hi base fit
    fun t m' len same src bytes => ?_
  rw [andThen_next]
  refine finish_product henv len ((same 3 (by decide)).trans hr) ((same 4 (by decide)).trans hp)
    src sep (by omega) fun u m'' he arr kept => ?_
  exact h _ _ (he.trans (same 2 (by decide))) arr fun i hi' =>
    (kept i hi').trans (bytes i (by omega))

end ZkEvm
