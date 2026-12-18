module

public import ZkEvm.LeafLoop
public import ZkEvm.Observe
public import ZkEvm.Pow

@[expose] public section

/-! The query indices in the optimized WHIR verifier. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- A new `Queries`: two words at the free memory pointer, each the place of the empty array. -/
theorem allocate_Queries_spec (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', m'.load (m.load 64#256) = 96#256 → m'.load (m.load 64#256 + 32#256) = 96#256 →
      free m' = free m + 64 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_struct_struct_Queries [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_struct_struct_Queries, Nat.reduceSub, List.reduceReplicate,
    List.nil_append]
  yul_run using henv
  yul_vars
  refine finalize_allocation_44534_spec fun h1 h2 => ?_
  yul_run
  yul_vars
  rename_i _ p hp w hw _ _
  subst hw hp
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 : (m.load 64#256 + 32#256).toNat = (m.load 64#256).toNat + 32 :=
    toNat_addLit (by omega)
  have hfree : free (((m.store (64#256) (m.load 64#256 + 64#256)).store (m.load 64#256)
      96#256).store (m.load 64#256 + 32#256) 96#256) = free m + 64 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store, h1, hfm]
  refine h _ ?_ (Machine.load_store _ _ _) hfree (by rw [hfree]; omega) fun i hi hn => ?_
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]

/-- Where an element is, as one sum. -/
theorem elemAddr (p : Word) (j : ℕ) :
    p + BitVec.ofNat 256 j <<< 5 + 32#256 = p + BitVec.ofNat 256 (32 * j + 32) := by
  rw [shl5, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A list of four. -/
theorem len4 {α : Type} {l : List α} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at h
  all_goals first | omega | exact ⟨_, _, _, _, rfl⟩

/-- A list of five. -/
theorem len5 {α : Type} {l : List α} (h : l.length = 5) : ∃ a b c d e, l = [a, b, c, d, e] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at h
  all_goals first | omega | exact ⟨_, _, _, _, _, rfl⟩

/-- What the transcript's functions and a store of a held word keep: every region held before,
away from the word that says how far the proof is read and from `[a, b)`, is held after, with
the same bytes. -/
def Keeps (m m' : Machine) (st : Word) (a b : ℕ) : Prop :=
  m'.load st = m.load st ∧ ∀ lo hi, Held m (m.load st) lo hi →
    (hi ≤ st.toNat + 32 ∨ st.toNat + 64 ≤ lo) → (hi ≤ a ∨ b ≤ lo) →
    Held m' (m.load st) lo hi ∧ ∀ i, lo ≤ i → i < hi → m'.byte i = m.byte i

theorem Keeps.trans {m m1 m2 : Machine} {st : Word} {a b : ℕ} (h1 : Keeps m m1 st a b)
    (h2 : Keeps m1 m2 st a b) : Keeps m m2 st a b := by
  refine ⟨h2.1.trans h1.1, fun lo hi hh hd ha => ?_⟩
  obtain ⟨hh1, hb1⟩ := h1.2 lo hi hh hd ha
  have h2' := h2.2 lo hi (by rw [h1.1]; exact hh1) hd ha
  rw [h1.1] at h2'
  exact ⟨h2'.1, fun i x y => (h2'.2 i x y).trans (hb1 i x y)⟩

theorem Keeps.of_tstep {m m' : Machine} {st : Word} (a b : ℕ) (hs : TStep m m' st) :
    Keeps m m' st a b := by
  refine ⟨hs.ptr, fun lo hi hh hd _ => ⟨⟨hh.1.trans hs.free, fun i h1 h2 => ?_⟩, fun i h1 h2 => ?_⟩⟩
  · obtain ⟨x, y, z⟩ := hh.2 i h1 h2
    refine ⟨x, y, fun hb => ?_⟩
    rcases hs.moved i hb with h | h
    · exact z h
    · have := hh.1
      omega
  · obtain ⟨x, y, z⟩ := hh.2 i h1 h2
    exact hs.kept i (by have := hh.1; omega) x y z (by omega)

theorem Keeps.load {m m' : Machine} {st p : Word} {a b lo hi : ℕ} (hk : Keeps m m' st a b)
    (hh : Held m (m.load st) lo hi) (hd : hi ≤ st.toNat + 32 ∨ st.toNat + 64 ≤ lo)
    (ha : hi ≤ a ∨ b ≤ lo) (h1 : lo ≤ p.toNat) (h2 : p.toNat + 32 ≤ hi) : m'.load p = m.load p :=
  load_kept fun i x y => (hk.2 lo hi hh hd ha).2 i (by omega) (by omega)

theorem Keeps.of_step {m m' : Machine} {st : Word} (a b : ℕ) (hs : Step m m' (m.load st))
    (hst : Held m (m.load st) st.toNat (st.toNat + 32)) : Keeps m m' st a b :=
  ⟨Held.load hst hs, fun _ _ hh _ _ => hh.step hs⟩

theorem Keeps.store {m : Machine} {st q : Word} {s : KState} (v : Word)
    (hr : KRel m (m.load st) s) (hq : Held m (m.load st) q.toNat (q.toNat + 32))
    (hd : q.toNat + 32 ≤ st.toNat ∨ st.toNat + 32 ≤ q.toNat) :
    Keeps m (m.store q v) st q.toNat (q.toNat + 32) := by
  obtain ⟨_, hfree, hI⟩ := hr.store_held v hq (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨Machine.load_store_ne _ _ (by omega), fun lo hi hh _ ha =>
    ⟨hh.same hfree hI, fun i h1 h2 => Machine.byte_store_ne _ _ (by omega)⟩⟩

/-- A held word stored leaves the transcript as it was. -/
theorem TRel.store {cd : Array UInt8} {m : Machine} {st off len q : Word} {s : KState} (v : Word)
    (ht : TRel cd m st off len s) (hq : Held m (m.load st) q.toNat (q.toNat + 32))
    (hd : q.toNat + 32 ≤ st.toNat ∨ st.toNat + 64 ≤ q.toNat) :
    TRel cd (m.store q v) st off len s := by
  obtain ⟨hK, hfree, hI⟩ := ht.chal.store_held v hq (Nat.le_refl _) (Nat.le_refl _)
  have e : (m.store q v).load st = m.load st := Machine.load_store_ne _ _ (by omega)
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have hle := ht.held.1
  have e32 : (st + 32#256).toNat = st.toNat + 32 := toNat_addLit (by omega)
  refine ⟨by rw [e]; exact hK, by rw [e]; exact ht.held.same hfree hI, ?_, ht.proof⟩
  rw [Machine.load_store_ne _ _ (by omega)]
  exact ht.offset

theorem drawIndices_zero (bits : ℕ) (s : KState) :
    runK (drawIndices khash bits 0) s = some ([], s) := rfl

theorem drawIndices_succ {bits k : ℕ} {s s1 s2 : KState} {idx : List ℕ} {v : ℕ}
    (h1 : runK (drawIndices khash bits k) s = some (idx, s1))
    (h2 : runK (drawU32 khash) s1 = some (v, s2)) :
    runK (drawIndices khash bits (k + 1)) s = some (idx ++ [v % 2 ^ bits], s2) := by
  rw [drawIndices] at h1 ⊢
  rw [List.range_succ, List.mapM_append, runK_bind, h1]
  simp only [Option.bind_some, List.mapM_cons, List.mapM_nil, runK_bind, runK_pure, h2]

/-- `sampleBits`, with what it does when no bit is asked for and otherwise said together. -/
theorem fun_sampleBits_spec' (henv : env.self.funs = funs) {self : Word} {H : ℕ} (hH : H < 256)
    {s : KState} {Q : List Word → Machine → Prop} (hr : KRel m self s)
    (h : ∀ m' x s', KRel m' self s' → Step m m' self → Same s s' → (H = 0 → s' = s ∧ x = 0) →
      (H ≠ 0 → ∃ v, runK (drawU32 khash) s = some (v, s') ∧ x = v % 2 ^ H) →
      Q [BitVec.ofNat 256 x] m') :
    SCall R env fun_sampleBits [self, BitVec.ofNat 256 H] m Q := by
  have e : (BitVec.ofNat 256 H : Word).toNat = H := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine fun_sampleBits_spec henv hr (fun h0 => ?_) (fun hn _ m' v s' hrun hK hS => ?_)
  · have h0' : H = 0 := by
      rw [← e, h0]
      rfl
    exact h m 0 s hr (Step.refl _ _) (Same.refl _) (fun _ => ⟨rfl, rfl⟩) (fun hc => absurd h0' hc)
  · have hn' : H ≠ 0 := fun hc => hn (by rw [hc]; rfl)
    rw [e]
    exact h m' (v % 2 ^ H) s' hK hS (drawU32_same hrun) (fun hc => absurd hc hn')
      (fun _ => ⟨v, hrun, rfl⟩)

set_option maxHeartbeats 3200000 in
/-- The first part of `stirWithCodec`: the fold point is as long as the round folds, the proof of
work is checked, and the indices are drawn into a new array, as many as the round asks, each
below the height `log2 (domainSize >> fold)` kept in local 15. When the height is `0` no
index is drawn from the transcript. -/
theorem stir_indices (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st toff tlen oo ol cur par com point : Word}
    {v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32
      v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55
      v56 v57 v58 v59 v60 v61 v62 v63 v64 : Word}
    {s : KState} {Q : Flow → List Word → Machine → Prop}
    (hf : 128 ≤ free m) (ht : TRel env.calldata m st toff tlen s) (hst : 1440 ≤ st.toNat)
    (hpar : Held m (m.load st) par.toNat (par.toNat + 224))
    (hdpar : 1440 ≤ par.toNat ∧ (par.toNat + 224 ≤ st.toNat + 32 ∨ st.toNat + 64 ≤ par.toNat))
    (hpt : Held m (m.load st) point.toNat (point.toNat + 32))
    (hdpt : 1440 ≤ point.toNat ∧ (point.toNat + 32 ≤ st.toNat + 32 ∨ st.toNat + 64 ≤ point.toNat))
    (hcom : Held m (m.load st) com.toNat (com.toNat + 32))
    (hdcom : 1440 ≤ com.toNat ∧ (com.toNat + 32 ≤ st.toNat + 32 ∨ st.toNat + 64 ≤ com.toNat))
    (h : ∀ (w13 I : Word) (m' : Machine) (H : ℕ) (idx : List ℕ) (s1 s2 : KState),
      m.load (par + 32#256) = m.load point →
      m.load par + m.load (par + 32#256) = m.load com →
      (m.load par + m.load (par + 32#256)).toNat =
        (m.load par).toNat + (m.load (par + 32#256)).toNat →
      H < 256 → (m.load (par + 64#256) >>> (m.load (par + 32#256)).toNat).toNat = 2 ^ H →
      runK (checkPow khash (m.load (par + 192#256)).toNat) s = some ((), s1) →
      idx.length = (m.load (par + 128#256)).toNat → (∀ x ∈ idx, x < 2 ^ H) →
      (H = 0 → s2 = s1) →
      (H ≠ 0 → runK (drawIndices khash H idx.length) s1 = some (idx, s2)) →
      TRel env.calldata m' st toff tlen s2 → Keeps m m' st 0 0 →
      Held m' (m.load st) (free m) (free m + 64) → free m + 64 ≤ I.toNat →
      Held m' (m.load st) I.toNat (I.toNat + 32 + 32 * idx.length) →
      m'.load I = m.load (par + 128#256) → Elems m' I (idx.map (BitVec.ofNat 256)) →
      Q .next
        [st, toff, tlen, oo, ol, cur, par, com, point, m.load 64#256, par + 32#256, m.load
          (par + 32#256), w13, m.load par + m.load (par + 32#256), m.load (par + 32#256),
          BitVec.ofNat 256 H, par + 128#256, I, BitVec.ofNat 256 idx.length, v19, v20, v21, v22, v23, v24, v25, v26, v27,
          v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45,
          v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58,
          v59, v60, v61, v62, v63, v64] m') :
    SExecs R env (fun_stirWithCodec.body.take 13)
      [st, toff, tlen, oo, ol, cur, par, com, point, v9, v10, v11, v12, v13, v14, v15, v16, v17,
        v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35,
        v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53,
        v54, v55, v56, v57, v58,
          v59, v60, v61, v62, v63, v64] m Q := by
  simp only [fun_stirWithCodec, List.take_succ_cons, List.take_zero]
  yul_run using henv
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  refine allocate_Queries_spec henv hf fun mq hq1 hq2 hfq hfq64 hkq => ?_
  rw [one_one]
  obtain ⟨hKq, hSq, hIq⟩ := ht.chal.above hkq (by omega)
  obtain ⟨htq, hTq⟩ := ht.keep hKq hSq (Same.refl s)
  yul_run using henv
  all_goals yul_vars
  · rename_i wq hwq w11 w12 w13 h11 _ h12 _ h13 hne _
    subst hwq h11
    have hparle := hpar.1
    have hptle := hpt.1
    have hcomle := hcom.1
    have hstle := ht.held.1
    have e32 : (par + 32#256).toNat = par.toNat + 32 := toNat_addLit (by omega)
    have Kq := Keeps.of_tstep 0 0 hTq
    have lq : ∀ {p : Word}, par.toNat ≤ p.toNat → p.toNat + 32 ≤ par.toNat + 224 →
        mq.load p = m.load p := fun h1 h2 => Kq.load hpar hdpar.2 (Or.inr (by omega)) h1 h2
    rw [lq (by omega) (by omega)] at h12
    rw [Kq.load hpt hdpt.2 (Or.inr (by omega)) (Nat.le_refl _) (Nat.le_refl _)] at h13
    rw [lq (Nat.le_refl _) (by omega)]
    refine checked_add_spec fun hadd => ?_
    rw [one_one]
    intro w14 h14
    yul_run using henv
    yul_vars
    rename_i w13b w15 _ h13b hz13 _ h15 _
    rw [Kq.load hcom hdcom.2 (Or.inr (by omega)) (Nat.le_refl _) (Nat.le_refl _)] at h13b
    rw [lq (by omega) (by omega)] at h15
    subst h12 h15 h14
    have e64 : (par + 64#256).toNat = par.toNat + 64 := toNat_addLit (by omega)
    have e128 : (par + 128#256).toNat = par.toNat + 128 := toNat_addLit (by omega)
    have e192 : (par + 192#256).toNat = par.toNat + 192 := toNat_addLit (by omega)
    rw [lq (by omega) (by omega)]
    have hfold : m.load (par + 32#256) = m.load point := by
      rw [h13, bool_ne_zero, decide_eq_true_iff] at hne
      exact hne
    have hvars : m.load par + m.load (par + 32#256) = m.load com := by
      rw [bool_eq_zero, decide_eq_false_iff_not] at hz13
      by_contra hc
      exact hz13 (by rw [h13b]; exact bool_eq_zero.mpr (decide_eq_false hc))
    refine fun_log2_spec fun H hH hpow => ?_
    rw [one_one]
    intro wH hWH
    subst hWH
    yul_run using henv
    yul_vars
    rw [Kq.load hpar hdpar.2 (Or.inr (by omega)) (by omega) (by omega)]
    refine fun_checkPow_spec henv hcd htq fun m9 s1 hrun1 ht9 hT9 => ?_
    yul_run using henv
    yul_vars
    rename_i w16 h16 _
    subst h16
    have K9 : Keeps m m9 st 0 0 := Kq.trans (Keeps.of_tstep _ _ hT9)
    have e9 : m9.load st = m.load st := K9.1
    rw [K9.load hpar hdpar.2 (Or.inr (by omega)) (by omega) (by omega)]
    have hfr9 := hT9.free
    have hfrq := hTq.free
    refine allocate_zero_d_spec henv hcd (by omega) fun m10 hF10 hF10b => ?_
    rw [one_one]
    intro w17 h17
    subst h17
    have hK9 := ht9.chal
    have hh9 := ht9.held
    rw [e9] at hK9 hh9
    obtain ⟨hK10, hS10, hH10⟩ := Fresh.held hK9 hF10
    yul_run using henv
    yul_vars
    rename_i w18 h18
    subst h18
    refine SExecs.loop ?_
    refine STurns.inv (fun l m1 => ∃ (idx : List ℕ) (s2 : KState),
        l =
          [st, toff, tlen, oo, ol, cur, par, com, point, m.load 64#256, par + 32#256, m.load
            (par + 32#256), w13b, m.load par + m.load (par + 32#256), m.load (par + 32#256),
            BitVec.ofNat 256 H, par + 128#256, m9.load 64#256, BitVec.ofNat 256 idx.length, v19, v20, v21, v22, v23, v24,
            v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41,
            v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58,
          v59, v60, v61, v62, v63, v64] ∧
        idx.length ≤ (m.load (par + 128#256)).toNat ∧
        (∀ x ∈ idx, x < 2 ^ H) ∧ (H = 0 → s2 = s1) ∧
        (H ≠ 0 → runK (drawIndices khash H idx.length) s1 = some (idx, s2)) ∧ Same s1 s2 ∧
        KRel m1 (m.load st) s2 ∧ Step m9 m1 (m.load st) ∧
        Held m1 (m.load st) (free m9) (free m9 + 32 + 32 * (m.load (par + 128#256)).toNat) ∧
        m1.load (m9.load 64#256) = m.load (par + 128#256) ∧
        Elems m1 (m9.load 64#256) (idx.map (BitVec.ofNat 256))) ?_ ?_
    · exact ⟨[], s1, rfl, Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil, fun _ => rfl,
        fun _ => drawIndices_zero _ _, Same.refl _, hK10, hS10, hH10, hF10.len,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    rintro l m1 ⟨idx, s2, rfl, hi, hlt2, hz, hnz, hsame, hK1, hS1, hH1, hn1, hel1⟩
    have hfm9 : free m9 = (m9.load 64#256).toNat := rfl
    have hFf := hF10.free
    have hnlt := (m.load (par + 128#256)).isLt
    have hst9 : Held m9 (m9.load st) st.toNat (st.toNat + 32) := by
      rw [e9]
      exact ⟨le_trans (by omega) hh9.1, fun i h1 h2 => hh9.2 i h1 (by omega)⟩
    have Ks : Keeps m9 m1 st 0 0 := Keeps.of_step _ _ (by rw [e9]; exact hS1) hst9
    have e1st : m1.load st = m.load st := Ks.1.trans e9
    yul_run using henv
    · rename_i hc
      exact absurd hc (by decide)
    · yul_vars
      rename_i hz'
      rw [bool_ne_zero, decide_eq_true_iff, hn1, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hz'
      have hlen : idx.length = (m.load (par + 128#256)).toNat := by omega
      have hHq : Held mq (mq.load st) (free m) (free m + 64) := by
        have hhi := ht.chal.chal.hi
        rw [hTq.ptr]
        exact ⟨by omega, fun i h1 h2 => ⟨by omega, by omega, fun hb => by
          have := hIq i hb
          omega⟩⟩
      have Kq1 : Keeps mq m1 st 0 0 :=
        (Keeps.of_tstep _ _ hT9).trans (Keeps.of_step _ _ (by rw [e9]; exact hS1) hst9)
      have hHq1 := (Kq1.2 _ _ hHq (Or.inr (by omega)) (Or.inr (by omega))).1
      rw [hTq.ptr] at hHq1
      refine h w13b (m9.load 64#256) m1 H idx s1 s2 hfold hvars hadd hH hpow hrun1 hlen hlt2 hz
        hnz (TRel.keep ht9 (by rw [e9]; exact hK1) (by rw [e9]; exact hS1) hsame).1
        (K9.trans (Keeps.of_step _ _ (by rw [e9]; exact hS1) hst9)) hHq1 (by omega) ?_ hn1
        hel1
      rw [hlen]
      exact hH1
    · yul_vars
      rename_i hlt _
      rw [bool_eq_zero, decide_eq_false_iff_not, hn1] at hlt
      have hlt : Evm.bool (decide (BitVec.ofNat 256 idx.length < m.load (par + 128#256))) ≠ 0 := hlt
      rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hlt
      rw [e1st]
      refine fun_sampleBits_spec' henv hH hK1 fun m2 x s3 hK2 hS2 hsame2 h0 hn0 => ?_
      rw [one_one]
      yul_run using henv
      yul_vars
      rename_i w hw
      subst hw
      obtain ⟨hh2, hb2⟩ := hH1.step hS2
      have hq := elem_toNat (p := m9.load 64#256) (j := idx.length) (by omega)
      obtain ⟨hK3, hH3, hS3⟩ := Held.store
        (q := m9.load 64#256 + BitVec.ofNat 256 idx.length <<< 5 + 32#256)
        (v := BitVec.ofNat 256 x) hK2 hh2 (by omega) (by omega) (hS1.trans hS2) (Nat.le_refl _)
      refine fun _ => ⟨idx ++ [x], s3,
        by rw [List.length_append, List.length_singleton, BitVec.ofNat_add],
        by rw [List.length_append, List.length_singleton]; exact Nat.succ_le_of_lt hlt,
        fun y hy => ?_, fun h0' => (h0 h0').1.trans (hz h0'), fun hn' => ?_, hsame.trans hsame2,
        hK3, hS3, hH3, ?_, fun j hj => ?_⟩
      · rcases List.mem_append.mp hy with hy | hy
        · exact hlt2 y hy
        · rw [List.mem_singleton] at hy
          subst hy
          by_cases h0' : H = 0
          · rw [(h0 h0').2, h0']
            decide
          · obtain ⟨v, _, hx⟩ := hn0 h0'
            rw [hx]
            exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · obtain ⟨v, hrun, hx⟩ := hn0 hn'
        rw [List.length_append, List.length_singleton, hx]
        exact drawIndices_succ (hnz hn') hrun
      · refine (Machine.load_store_ne _ _ ?_).trans
          ((load_kept fun j h1 h2 => hb2 j ?_ ?_).trans hn1)
        all_goals omega
      · rw [List.length_map, List.length_append, List.length_singleton] at hj
        have hqj := elem_toNat (p := m9.load 64#256) (j := j) (by omega)
        rw [List.map_append]
        by_cases hji : j = idx.length
        · rw [hji, Machine.load_store,
            List.getD_append_right (List.map (BitVec.ofNat 256) idx) _ 0 idx.length
              (by rw [List.length_map]),
            List.length_map, Nat.sub_self]
          rfl
        · rw [List.getD_append _ _ _ _ (by rw [List.length_map]; omega),
            ← hel1 j (by rw [List.length_map]; omega)]
          refine (Machine.load_store_ne _ _ ?_).trans (load_kept fun k h1 h2 => hb2 k ?_ ?_)
          all_goals omega
  · rename_i hz1 hz2 _ _ _
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz2
    exact absurd hz1 hz2

end ZkEvm
