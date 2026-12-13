module

public import ZkEvm.Stir
public import ZkEvm.Extension

@[expose] public section

/-!
# The contracts' sumchecks

`hornerFrom` is the Lean verifier's `evalUnivariate`. The three `sumcheck` functions (of the
rounds' contract with and without a proof of work, of the claims' contract) run the rounds of the
Lean verifier's `sumcheck`, said here as a relation (`SumRun`) with the fuel of each challenge's
draws left open: a polynomial read, `h(0) + h(1)` the running claim, the proof of work, a
challenge drawn, the claim the polynomial at the challenge. What a round does to the memory is
proved once (`sum_round`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

/-- Two elements the contracts hold as the same word are the same. -/
theorem packed_inj {x y : EF} (h : packed x = packed y) : x = y := by
  have e := congrArg BitVec.toNat h
  rw [packed_toNat, packed_toNat, packedNat, packedNat] at e
  have := lt31 x.c0; have := lt31 x.c1; have := lt31 x.c2; have := lt31 x.c3; have := lt31 x.c4
  have := lt31 y.c0; have := lt31 y.c1; have := lt31 y.c2; have := lt31 y.c3; have := lt31 y.c4
  have e0 : x.c0 = y.c0 := Fin.ext (by omega)
  have e1 : x.c1 = y.c1 := Fin.ext (by omega)
  have e2 : x.c2 = y.c2 := Fin.ext (by omega)
  have e3 : x.c3 = y.c3 := Fin.ext (by omega)
  have e4 : x.c4 = y.c4 := Fin.ext (by omega)
  cases x
  cases y
  simp only [EF.mk.injEq]
  exact ⟨e0, e1, e2, e3, e4⟩

/-- Zero, as the contracts hold it. -/
theorem packed_zero : packed 0 = 0#256 := by
  apply BitVec.eq_of_toNat_eq
  rw [packed_toNat]
  rfl

/-- A cursor taken back one word. -/
theorem back32 (a : Word) :
    a + 32#256 + 115792089237316195423570985008687907853269984665640564039457584007913129639904#256 = a := by
  bv_omega

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- `hornerFrom` with no first value: the polynomial of the array's coefficients at the point. -/
theorem fun_hornerFrom_b_spec (henv : env.self.funs = funs) {p x : Word} {cs : List EF} {y : EF}
    {Q : List Word → Machine → Prop} (hA : Arr m p (cs.map packed)) (hx : x = packed y)
    (h : Q [packed (evalUnivariate cs y)] m) : SCall R env fun_hornerFrom_b [p, x] m Q := by
  subst hx
  obtain ⟨hlen, hfit, hel⟩ := hA
  rw [List.length_map] at hlen hfit
  refine SCall.intro ?_
  simp only [fun_hornerFrom_b, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  all_goals yul_vars
  · rename_i w hw _ hl hz
    subst hw hl
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    have hn : cs = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hz]; rfl)
    rw [hn, show evalUnivariate [] y = 0 from rfl, packed_zero] at h
    exact h
  · rename_i w3 h3 w2 h2 wl w3b h3b w6 w7 w5a w5 wa _ hl hz h6 h7 h5a h5 _ ha
    subst h3 h2 h3b h5a h5 ha h7 h6 hl
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    have hn0 : cs.length ≠ 0 := fun hc => hz (BitVec.eq_of_toNat_eq (by rw [hlen, hc]; rfl))
    have e7 : p + m.load p <<< 5 = p + BitVec.ofNat 256 (32 * (cs.length - 1) + 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        BitVec.toNat_ofNat, hlen]
      omega
    have hld : ∀ j, j < cs.length →
        m.load (p + BitVec.ofNat 256 (32 * j + 32)) = packed (cs.getD j 0) := fun j hj => by
      rw [← elemAddr, hel j (by rw [List.length_map]; exact hj),
        List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
        List.getD_eq_getElem _ _ hj]
    have hdrop : ∀ j, j < cs.length → evalUnivariate (cs.drop j) y =
        evalUnivariate (cs.drop (j + 1)) y * y + cs.getD j 0 := fun j hj => by
      rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem _ _ hj]
      rfl
    have ea : m.load (p + BitVec.ofNat 256 (32 * (cs.length - 1) + 32)) =
        packed (evalUnivariate (cs.drop (cs.length - 1)) y) := by
      rw [hld _ (by omega), hdrop _ (by omega), show cs.length - 1 + 1 = cs.length from by omega,
        List.drop_length, show evalUnivariate [] y = 0 from rfl, zero_mul, zero_add]
    have eb : ∀ k, p + BitVec.ofNat 256 (32 * (k + 1) + 32) +
        115792089237316195423570985008687907853269984665640564039457584007913129639904#256 =
        p + BitVec.ofNat 256 (32 * k + 32) := fun k => by
      rw [show 32 * (k + 1) + 32 = (32 * k + 32) + 32 from by ring, BitVec.ofNat_add,
        ← BitVec.add_assoc, back32]
    rw [e7, ea]
    refine SExecs.loop ?_
    refine STurns.inv (fun l m1 => ∃ (j : ℕ) (w8 : Word), m1 = m ∧ j < cs.length ∧
      l = [p, packed y, 0#256, packed (evalUnivariate (cs.drop j) y), m.load p,
        p + BitVec.ofNat 256 (32 * j + 32), p + 32#256,
        p + BitVec.ofNat 256 (32 * (cs.length - 1) + 32), w8]) ?_ ?_
    · exact ⟨cs.length - 1, 0, rfl, by omega, rfl⟩
    rintro l m1 ⟨j, w8, rfl, hj, rfl⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i w hc hw
      subst hw
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
        not_not] at hc
      have hj0 : j = 0 := by
        have e := congrArg BitVec.toNat hc
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (32#256 : Word).toNat = 32 from rfl] at e
        omega
      subst hj0
      exact h
    · rename_i w5 w8' hc h5 _ h8
      subst h5 h8
      rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hc
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := Nat.exists_eq_succ_of_ne_zero (fun h0 => hc (by rw [h0]))
      rw [eb]
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one]
      intro w hw
      subst hw
      yul_run using henv
      refine fun _ => ⟨k, m1.load (p + BitVec.ofNat 256 (32 * k + 32)), trivial, by omega, ?_⟩
      rw [hld k (by omega), addW_packed, hdrop k (by omega), add_comm]

/-- `hornerFrom`: the array's coefficients folded from the last to the first, from a given value. -/
theorem fun_hornerFrom_spec (henv : env.self.funs = funs) {p x a : Word} {cs : List EF}
    {y acc : EF} {Q : List Word → Machine → Prop} (hA : Arr m p (cs.map packed))
    (hx : x = packed y) (ha : a = packed acc)
    (h : Q [packed (cs.foldr (fun c r => r * y + c) acc)] m) :
    SCall R env fun_hornerFrom [p, x, a] m Q := by
  subst hx ha
  obtain ⟨hlen, hfit, hel⟩ := hA
  rw [List.length_map] at hlen hfit
  have hld : ∀ j, j < cs.length →
      m.load (p + BitVec.ofNat 256 (32 * j + 32)) = packed (cs.getD j 0) := fun j hj => by
    rw [← elemAddr, hel j (by rw [List.length_map]; exact hj),
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
  have hdrop : ∀ j, j < cs.length → (cs.drop j).foldr (fun c r => r * y + c) acc =
      (cs.drop (j + 1)).foldr (fun c r => r * y + c) acc * y + cs.getD j 0 := fun j hj => by
    rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem _ _ hj]
    rfl
  have eb : ∀ k, p + BitVec.ofNat 256 (32 * (k + 1) + 32) +
      115792089237316195423570985008687907853269984665640564039457584007913129639904#256 =
      p + BitVec.ofNat 256 (32 * k + 32) := fun k => by
    rw [show 32 * (k + 1) + 32 = (32 * k + 32) + 32 from by ring, BitVec.ofNat_add,
      ← BitVec.add_assoc, back32]
  have e7 : p + m.load p <<< 5 + 32#256 = p + BitVec.ofNat 256 (32 * cs.length + 32) := by
    rw [← hlen, BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  have loop : ∀ (j : ℕ) (w7 w8 : Word), j ≤ cs.length →
      SExecs R env (fun_hornerFrom.body.drop 8)
        [p, packed y, packed ((cs.drop j).foldr (fun c r => r * y + c) acc), 0#256, m.load p,
          p + BitVec.ofNat 256 (32 * j + 32), p + 32#256, w7, w8] m
        (fun _ l' m' => Q [l'.getD 3 0] m') := by
    intro j w7 w8 hj
    simp only [fun_hornerFrom, List.drop_succ_cons, List.drop_zero]
    refine SExecs.loop ?_
    refine STurns.inv (fun l m1 => ∃ (j : ℕ) (w8 : Word), m1 = m ∧ j ≤ cs.length ∧
      l = [p, packed y, packed ((cs.drop j).foldr (fun c r => r * y + c) acc), 0#256, m.load p,
        p + BitVec.ofNat 256 (32 * j + 32), p + 32#256, w7, w8]) ?_ ?_
    · exact ⟨j, w8, rfl, hj, rfl⟩
    rintro l m1 ⟨j, w8, rfl, hj, rfl⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i w hc hw
      subst hw
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
        not_not] at hc
      have hj0 : j = 0 := by
        have e := congrArg BitVec.toNat hc
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (32#256 : Word).toNat = 32 from rfl] at e
        omega
      subst hj0
      exact h
    · rename_i w5 w8' hc h5 _ h8
      subst h5 h8
      rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hc
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := Nat.exists_eq_succ_of_ne_zero (fun h0 => hc (by rw [h0]))
      rw [eb]
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one]
      intro w hw
      subst hw
      yul_run using henv
      refine fun _ => ⟨k, m1.load (p + BitVec.ofNat 256 (32 * k + 32)), trivial, by omega, ?_⟩
      rw [hld k (by omega), addW_packed, hdrop k (by omega), add_comm]
  refine SCall.intro ?_
  simp only [fun_hornerFrom, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  have loop' : ∀ (j : ℕ) (w7 w8 : Word), j ≤ cs.length → _ := fun j w7 w8 hj => by
    have := loop j w7 w8 hj
    simp only [fun_hornerFrom, List.drop_succ_cons, List.drop_zero] at this
    exact this
  yul_run using henv
  all_goals yul_vars
  · rename_i w3 h3 wl w _ hl hz hw
    subst hw hl
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    have hn : cs = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hz]; rfl)
    rw [hn] at h
    exact h
  · rename_i w3 h3 wl w5a h5a w6 w7 w5b w5 w2 _ hl hz h6 h7 h5b hc h5 _ h2
    subst h3 h5a h2 h5 h5b h7 h6 hl
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    rw [bool_ne_zero, decide_eq_true_iff] at hc
    have ha0 : acc = 0 := packed_inj (hc.trans packed_zero.symm)
    have hn0 : cs.length ≠ 0 := fun hc => hz (BitVec.eq_of_toNat_eq (by rw [hlen, hc]; rfl))
    have e7b : p + m.load p <<< 5 = p + BitVec.ofNat 256 (32 * (cs.length - 1) + 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        BitVec.toNat_ofNat, hlen]
      omega
    have := loop' (cs.length - 1) (p + m.load p <<< 5) 0 (by omega)
    rw [hdrop _ (by omega), show cs.length - 1 + 1 = cs.length from by omega, List.drop_length,
      List.foldr_nil, ha0, zero_mul, zero_add, ← hld _ (by omega), ← e7b] at this
    exact this
  · rename_i w3 h3 wl w5a h5a w6 w7 w5 _ hl hz h6 h7 h5 hc
    subst h3 h5a h5 h7 h6 hl
    have := loop' cs.length (p + m.load p <<< 5) 0 (Nat.le_refl _)
    rw [List.drop_length, List.foldr_nil, ← e7] at this
    exact this

/-- The sum with one more element. -/
theorem sum_snoc (l : List EF) (x : EF) : sum (l ++ [x]) = sum l + x := by
  rw [sum, List.foldl_append]
  rfl

/-- The sum of one more of a list's elements. -/
theorem sum_take_succ {l : List EF} {j : ℕ} (h : j < l.length) :
    sum (l.take (j + 1)) = sum (l.take j) + l.getD j 0 := by
  rw [List.take_succ_eq_append_getElem h, sum_snoc, List.getD_eq_getElem _ _ h]

/-- An array whose bytes are the same is the same array. -/
theorem Arr.same {m m' : Machine} {p : Word} {ws : List Word} (h : Arr m p ws)
    (hk : ∀ i, p.toNat ≤ i → i < p.toNat + 32 + 32 * ws.length → m'.byte i = m.byte i) :
    Arr m' p ws := by
  refine ⟨?_, h.2.1, fun j hj => ?_⟩
  · rw [load_kept fun i h1 h2 => hk i (by omega) (by omega)]
    exact h.1
  · have hq := elem_toNat (p := p) (j := j) (by have := h.2.1; omega)
    rw [load_kept fun i h1 h2 => hk i (by omega) (by omega)]
    exact h.2.2 j hj

/-- A held word above what a run of the transcript library's functions started with is written:
the run is still one. -/
theorem TStep.store {m m1 : Machine} {st q : Word} {s : KState} (v : Word) (hT : TStep m m1 st)
    (hr : KRel m1 (m.load st) s) (hq : Held m1 (m.load st) q.toNat (q.toNat + 32))
    (h0 : ZkEvm.free m ≤ q.toNat) (hst : st.toNat + 32 ≤ ZkEvm.free m) :
    TStep m (m1.store q v) st := by
  obtain ⟨_, hfree, hI⟩ := hr.store_held v hq (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨(Machine.load_store_ne _ _ (by omega)).trans hT.ptr,
    hT.free.trans (le_of_eq hfree.symm),
    fun i hi a b c d => (Machine.byte_store_ne _ _ (by omega)).trans (hT.kept i hi a b c d),
    fun i hi => hT.moved i ((hI i).mp hi)⟩

/-- The rounds of a sumcheck as the Lean verifier runs them: a polynomial of `deg + 1`
coefficients read, `h(0) + h(1)` the running claim, the proof of work, a challenge drawn (with
some fuel), the claim the polynomial at the challenge. -/
inductive SumRun (deg pow : ℕ) : ℕ → EF → KState → List EF → EF → KState → Prop
  | zero (t : EF) (s : KState) : SumRun deg pow 0 t s [] t s
  | succ {n fuel : ℕ} {t t' : EF} {s s1 s2 s3 s4 : KState} {pt cs : List EF} {x0 x1 x2 x3 x4 : F} :
      SumRun deg pow n t s pt t' s1 → runK (readEFs (deg + 1)) s1 = some (cs, s2) →
      cs.headD 0 + sum cs = t' → runK (checkPow khash pow) s2 = some ((), s3) →
      runK (drawBases fuel 5) s3 = some ([x0, x1, x2, x3, x4], s4) →
      SumRun deg pow (n + 1) t s (pt ++ [⟨x0, x1, x2, x3, x4⟩])
        (evalUnivariate cs ⟨x0, x1, x2, x3, x4⟩) s4

/-- Before a round's challenge: the transcript's state is where it was. -/
theorem sum_chal {cd : Array UInt8} {m m1 m2 m3 : Machine} {st off len : Word} {s3 : KState}
    (hT1 : TStep m m1 st) (hT2 : TStep m1 m2 st) (hT3 : TStep m2 m3 st)
    (ht3 : TRel cd m3 st off len s3) :
    m3.load st = m.load st ∧ KRel m3 (m.load st) s3 ∧
      Held m3 (m.load st) st.toNat (st.toNat + 32) := by
  have e3 : m3.load st = m.load st := hT3.ptr.trans (hT2.ptr.trans hT1.ptr)
  have hK3 := ht3.chal
  have hh3 := ht3.held
  rw [e3] at hK3 hh3
  exact ⟨e3, hK3, le_trans (by omega) hh3.1, fun i a b => hh3.2 i a (by omega)⟩

/-- A round of a sumcheck in the memory: the point's array, held since the function began, is
there after the round's polynomial is read, the proof of work checked and the challenge drawn
and put in the array; so is the polynomial. -/
theorem sum_round {cd : Array UInt8} {m m1 m2 m3 m4 : Machine} {st off len n : Word}
    {s3 s4 : KState} {pt es : List EF} {fuel : ℕ} {x0 x1 x2 x3 x4 : F}
    (hst : st.toNat + 64 ≤ free m) (hF64 : free m + 32 + 32 * n.toNat < 2 ^ 64)
    (hT1 : TStep m m1 st) (hH1 : Held m1 (m.load st) (free m) (free m + 32 + 32 * n.toNat))
    (hn1 : m1.load (m.load 64#256) = n) (hel1 : Elems m1 (m.load 64#256) (pt.map packed))
    (hlt : pt.length < n.toNat) (hT2 : TStep m1 m2 st)
    (hA2 : Arr m2 (m1.load 64#256) (es.map packed))
    (hH2 : Held m2 (m1.load st) (free m1) (free m1 + 32 + 32 * es.length))
    (ht3 : TRel cd m3 st off len s3) (hT3 : TStep m2 m3 st)
    (hdraw : runK (drawBases fuel 5) s3 = some ([x0, x1, x2, x3, x4], s4))
    (hK4 : KRel m4 (m.load st) s4) (hS4 : Step m3 m4 (m.load st)) :
    m4.load (m.load 64#256) = n ∧ ∀ m5,
      m5 = m4.store (m.load 64#256 + BitVec.ofNat 256 pt.length <<< 5 + 32#256)
        (packed ⟨x0, x1, x2, x3, x4⟩) →
      TRel cd m5 st off len s4 ∧ TStep m m5 st ∧
      Held m5 (m.load st) (free m) (free m + 32 + 32 * n.toNat) ∧ m5.load (m.load 64#256) = n ∧
      Elems m5 (m.load 64#256) ((pt ++ [(⟨x0, x1, x2, x3, x4⟩ : EF)]).map packed) ∧
      Arr m5 (m1.load 64#256) (es.map packed) ∧
      m5.load (m.load 64#256 + BitVec.ofNat 256 pt.length <<< 5 + 32#256) =
        packed ⟨x0, x1, x2, x3, x4⟩ := by
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e1 : m1.load st = m.load st := hT1.ptr
  have e2 : m2.load st = m.load st := hT2.ptr.trans e1
  have e3 : m3.load st = m.load st := hT3.ptr.trans e2
  have hP1le := hH1.1
  have hfm1 : free m1 = (m1.load 64#256).toNat := rfl
  obtain ⟨hP2, bP2⟩ := (Keeps.of_tstep 0 0 hT2).2 _ _ (by rw [e1]; exact hH1)
    (Or.inr (by omega)) (Or.inr (Nat.zero_le _))
  rw [e1] at hP2
  obtain ⟨hP3, bP3⟩ := (Keeps.of_tstep 0 0 hT3).2 _ _ (by rw [e2]; exact hP2)
    (Or.inr (by omega)) (Or.inr (Nat.zero_le _))
  rw [e2] at hP3
  obtain ⟨hE3, bE3⟩ := (Keeps.of_tstep 0 0 hT3).2 _ _ (by rw [e2, ← e1]; exact hH2)
    (Or.inr (by omega)) (Or.inr (Nat.zero_le _))
  rw [e2] at hE3
  obtain ⟨ht4, hT4⟩ := ht3.keep (by rw [e3]; exact hK4) (by rw [e3]; exact hS4)
    (drawBases_same fuel 5 hdraw)
  have e4 : m4.load st = m.load st := hT4.ptr.trans e3
  obtain ⟨hP4, bP4⟩ := hP3.step hS4
  obtain ⟨hE4, bE4⟩ := hE3.step hS4
  have hn4 : m4.load (m.load 64#256) = n :=
    (load_kept fun i a b => (bP4 i (by omega) (by omega)).trans
      ((bP3 i (by omega) (by omega)).trans (bP2 i (by omega) (by omega)))).trans hn1
  refine ⟨hn4, fun m5 hm5 => ?_⟩
  subst hm5
  have hq := elem_toNat (p := m.load 64#256) (j := pt.length) (by omega)
  have hqh : Held m4 (m.load st)
      (m.load 64#256 + BitVec.ofNat 256 pt.length <<< 5 + 32#256).toNat
      ((m.load 64#256 + BitVec.ofNat 256 pt.length <<< 5 + 32#256).toNat + 32) :=
    ⟨le_trans (by omega) hP4.1, fun i a b => hP4.2 i (by omega) (by omega)⟩
  obtain ⟨_, hfree5, hI5⟩ := hK4.store_held (packed ⟨x0, x1, x2, x3, x4⟩) hqh (Nat.le_refl _)
    (Nat.le_refl _)
  refine ⟨ht4.store _ (by rw [e4]; exact hqh) (Or.inr (by omega)),
    (((hT1.trans hT2).trans hT3).trans hT4).store _ hK4 hqh (by omega) (by omega),
    hP4.same hfree5 hI5, (Machine.load_store_ne _ _ (by omega)).trans hn4, fun j hj => ?_,
    hA2.same fun i a b => (Machine.byte_store_ne _ _ (by omega)).trans
      ((bE4 i (by omega) (by rw [List.length_map] at b; exact b)).trans
        (bE3 i (by omega) (by rw [List.length_map] at b; exact b))),
    Machine.load_store _ _ _⟩
  rw [List.length_map, List.length_append, List.length_singleton] at hj
  have hqj := elem_toNat (p := m.load 64#256) (j := j) (by omega)
  rw [List.map_append]
  by_cases hji : j = pt.length
  · rw [hji, Machine.load_store,
      List.getD_append_right (List.map packed pt) _ 0 pt.length (by rw [List.length_map]),
      List.length_map, Nat.sub_self, List.map_cons, List.map_nil, List.getD_cons_zero]
  · rw [List.getD_append _ _ _ _ (by rw [List.length_map]; omega),
      ← hel1 j (by rw [List.length_map]; omega)]
    refine (Machine.load_store_ne _ _ ?_).trans (load_kept fun i a b =>
      (bP4 i ?_ ?_).trans ((bP3 i ?_ ?_).trans (bP2 i ?_ ?_)))
    all_goals omega

set_option maxHeartbeats 1600000 in
/-- `sumcheck` with a proof of work, of polynomials of three coefficients: the rounds as the Lean
verifier runs them, the point in a new array, the last claim. -/
theorem fun_sumcheck_40851_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st off len target n pow : Word} {s : KState} {t : EF} {Q : List Word → Machine → Prop}
    (ht : TRel env.calldata m st off len s) (htg : target = packed t)
    (h : ∀ m' pt t' s', SumRun 2 pow.toNat n.toNat t s pt t' s' → pt.length = n.toNat →
      TRel env.calldata m' st off len s' → TStep m m' st →
      Arr m' (m.load 64#256) (pt.map packed) →
      Held m' (m.load st) (free m) (free m + 32 + 32 * n.toNat) →
      Q [m.load 64#256, packed t'] m') :
    SCall R env fun_sumcheck_40851 [st, off, len, target, n, pow] m Q := by
  subst htg
  have hr := ht.chal
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  have hheld := ht.held
  refine SCall.intro ?_
  simp only [fun_sumcheck_40851, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  refine allocate_zero_spec henv hcd (by omega) fun m0 hF hF64 => ?_
  rw [one_one]
  intro w hw
  subst hw
  obtain ⟨hK0, hS0, hH0⟩ := Fresh.held hr hF
  obtain ⟨ht0, hT0⟩ := ht.keep hK0 hS0 (Same.refl s)
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hFf := hF.free
  have hnlt := n.isLt
  yul_run using henv
  all_goals yul_vars
  · rename_i w1 w2 hz h1 h2
    subst h1 h2
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    subst hz
    exact h m0 [] t s (SumRun.zero t s) rfl ht0 hT0
      ⟨by rw [hF.len]; rfl, by rw [List.length_map, List.length_nil]; omega,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hH0
  · rename_i w1 h1 w2 h2 hz
    subst h1 h2
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    refine SExecs.loop ?_
    refine STurns.inv (fun l m1 => ∃ (k : ℕ) (pt : List EF) (t' : EF) (s1 : KState)
        (w9 w10 w11 : Word),
        l = [st, off, len, packed t', n, pow, m.load 64#256, 0, BitVec.ofNat 256 k, w9, w10, w11] ∧
        k ≤ n.toNat ∧ pt.length = k ∧ SumRun 2 pow.toNat k t s pt t' s1 ∧
        TRel env.calldata m1 st off len s1 ∧ TStep m m1 st ∧
        Held m1 (m.load st) (free m) (free m + 32 + 32 * n.toNat) ∧
        m1.load (m.load 64#256) = n ∧ Elems m1 (m.load 64#256) (pt.map packed)) ?_ ?_
    · exact ⟨0, [], t, s, 0, 0, 0, rfl, Nat.zero_le _, rfl, SumRun.zero t s, ht0, hT0, hH0, hF.len,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    rintro l m1 ⟨k, pt, t', s1, w9, w10, w11, rfl, hk, hpl, hrun, ht1, hT1, hH1, hn1, hel1⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i w hz hw
      subst hw
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hz
      have hkn : k = n.toNat := by omega
      subst hkn
      exact h m1 pt t' s1 hrun hpl ht1 hT1
        ⟨by rw [hn1, List.length_map, hpl], by rw [List.length_map, hpl]; omega, hel1⟩ hH1
    · rename_i hlt
      rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hlt
      refine fun_readExtension_spec henv hcd ht1 fun m2 es s2 hrd hlen2 ht2 hT2 hA2 hH2 => ?_
      rw [one_one]
      intro w hw
      subst hw
      have hlen3 : es.length = 3 := hlen2
      have hld : ∀ j, j < 3 → m2.load (m1.load 64#256 + BitVec.ofNat 256 j <<< 5 + 32#256) =
          packed (es.getD j 0) := fun j hj => by
        rw [hA2.2.2 j (by rw [List.length_map]; omega),
          List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map,
          List.getD_eq_getElem _ _ (by omega)]
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
      rw [one_one]
      yul_run using henv
      yul_vars
      rename_i _ _ w10 h10 w11a h11a w11 h11
      subst h10 h11a h11
      have e0 : m2.load (m1.load 64#256 + 32#256) = packed (es.getD 0 0 + sum (es.take 0)) := by
        have := hld 0 (by omega)
        rw [elemAddr] at this
        rw [List.take_zero, show sum [] = (0 : EF) from rfl, add_zero]
        exact this
      rw [e0]
      refine SExecs.loop ?_
      refine STurns.inv (fun l m' => ∃ (j : ℕ), m2 = m' ∧ j ≤ 3 ∧
        l = [st, off, len, packed t', n, pow, m.load 64#256, 0, BitVec.ofNat 256 k, m1.load 64#256,
          packed (es.getD 0 0 + sum (es.take j)), BitVec.ofNat 256 j]) ?_ ?_
      · exact ⟨0, rfl, by omega, rfl⟩
      rintro l m' ⟨j, rfl, hj, rfl⟩
      have hE : (m2.load (m1.load 64#256)).toNat = 3 := by
        rw [hA2.1, List.length_map, hlen3]
      yul_run using henv
      · rename_i hc _
        exact absurd hc (by decide)
      · yul_vars
        rename_i _ _ hbrk heq
        rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
          BitVec.toNat_ofNat, hE, Nat.mod_eq_of_lt (by omega)] at hbrk
        have hj3 : j = 3 := by omega
        subst hj3
        rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
          List.take_of_length_le (by omega)] at heq
        have hsum : es.headD 0 + sum es = t' := by
          rw [show es.headD 0 = es.getD 0 0 from by cases es <;> rfl]
          exact packed_inj heq
        refine fun_checkPow_spec henv hcd ht2 fun m3 s3 hpw ht3 hT3 => ?_
        yul_run using henv
        yul_vars
        obtain ⟨e3, hK3, hh3⟩ := sum_chal hT1 hT2 hT3 ht3
        refine fun_sample_spec henv e3 hK3 hh3
          fun m4 fuel x0 x1 x2 x3 x4 s4 hdraw hK4 hS4 => ?_
        rw [one_one]
        subst hpl
        obtain ⟨hn4, hfin⟩ := sum_round hheld.1 (by omega) hT1 hH1 hn1 hel1 hlt hT2 hA2
          (by rw [hlen2]; exact hH2) ht3 hT3 hdraw hK4 hS4
        yul_run using henv
        yul_vars
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        yul_run using henv
        yul_vars
        obtain ⟨ht5, hT5, hP5, hn5, hel5, hA5, e5q⟩ := hfin _ rfl
        generalize m4.store (m.load 64#256 + BitVec.ofNat 256 pt.length <<< 5 + 32#256)
          (packed ⟨x0, x1, x2, x3, x4⟩) = m5 at *
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _
        yul_run using henv
        yul_vars
        rw [e5q]
        refine fun_hornerFrom_b_spec henv hA5 rfl ?_
        rw [one_one]
        intro w hw
        subst hw
        yul_run using henv
        yul_vars
        rename_i w8 h8
        subst h8
        exact fun _ => ⟨pt.length + 1, pt ++ [⟨x0, x1, x2, x3, x4⟩], _, s4, _, _, _,
          by rw [BitVec.ofNat_add], Nat.succ_le_of_lt hlt,
          by rw [List.length_append, List.length_singleton],
          SumRun.succ hrun hrd hsum hpw hdraw, ht5, hT5, hP5, hn5, hel5⟩
      · yul_vars
        rename_i _ _ hlt2
        rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
          BitVec.lt_def, BitVec.toNat_ofNat, hE, Nat.mod_eq_of_lt (by omega)] at hlt2
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _
        yul_run using henv
        yul_vars
        rw [hld j hlt2]
        refine usr_addLanes_spec ?_
        rw [one_one]
        intro w hw
        subst hw
        yul_run using henv
        yul_vars
        rename_i w11 h11
        subst h11
        refine fun _ => ⟨j + 1, trivial, by omega, ?_⟩
        rw [addW_packed, sum_take_succ (by omega), add_assoc, BitVec.ofNat_add]

set_option maxHeartbeats 1600000 in
/-- `sumcheck` with no proof of work, of polynomials of three coefficients. -/
theorem fun_sumcheck_b_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st off len target n : Word} {s : KState} {t : EF} {Q : List Word → Machine → Prop}
    (ht : TRel env.calldata m st off len s) (htg : target = packed t)
    (h : ∀ m' pt t' s', SumRun 2 0 n.toNat t s pt t' s' → pt.length = n.toNat →
      TRel env.calldata m' st off len s' → TStep m m' st →
      Arr m' (m.load 64#256) (pt.map packed) →
      Held m' (m.load st) (free m) (free m + 32 + 32 * n.toNat) →
      Q [m.load 64#256, packed t'] m') :
    SCall R env fun_sumcheck_b [st, off, len, target, n] m Q := by
  subst htg
  have hr := ht.chal
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  have hheld := ht.held
  refine SCall.intro ?_
  simp only [fun_sumcheck_b, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  refine allocate_zero_spec henv hcd (by omega) fun m0 hF hF64 => ?_
  rw [one_one]
  intro w hw
  subst hw
  obtain ⟨hK0, hS0, hH0⟩ := Fresh.held hr hF
  obtain ⟨ht0, hT0⟩ := ht.keep hK0 hS0 (Same.refl s)
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hFf := hF.free
  have hnlt := n.isLt
  yul_run using henv
  all_goals yul_vars
  · rename_i w1 w2 hz h1 h2
    subst h1 h2
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    subst hz
    exact h m0 [] t s (SumRun.zero t s) rfl ht0 hT0
      ⟨by rw [hF.len]; rfl, by rw [List.length_map, List.length_nil]; omega,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hH0
  · rename_i w1 h1 w2 h2 hz
    subst h1 h2
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    refine SExecs.loop ?_
    refine STurns.inv (fun l m1 => ∃ (k : ℕ) (pt : List EF) (t' : EF) (s1 : KState)
        (w9 w10 w11 : Word),
        l = [st, off, len, packed t', n, m.load 64#256, 0, BitVec.ofNat 256 k, w9, w10, w11] ∧
        k ≤ n.toNat ∧ pt.length = k ∧ SumRun 2 0 k t s pt t' s1 ∧
        TRel env.calldata m1 st off len s1 ∧ TStep m m1 st ∧
        Held m1 (m.load st) (free m) (free m + 32 + 32 * n.toNat) ∧
        m1.load (m.load 64#256) = n ∧ Elems m1 (m.load 64#256) (pt.map packed)) ?_ ?_
    · exact ⟨0, [], t, s, 0, 0, 0, rfl, Nat.zero_le _, rfl, SumRun.zero t s, ht0, hT0, hH0, hF.len,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    rintro l m1 ⟨k, pt, t', s1, w9, w10, w11, rfl, hk, hpl, hrun, ht1, hT1, hH1, hn1, hel1⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i w hz hw
      subst hw
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hz
      have hkn : k = n.toNat := by omega
      subst hkn
      exact h m1 pt t' s1 hrun hpl ht1 hT1
        ⟨by rw [hn1, List.length_map, hpl], by rw [List.length_map, hpl]; omega, hel1⟩ hH1
    · rename_i hlt
      rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hlt
      refine fun_readExtension_spec henv hcd ht1 fun m2 es s2 hrd hlen2 ht2 hT2 hA2 hH2 => ?_
      rw [one_one]
      intro w hw
      subst hw
      have hlen3 : es.length = 3 := hlen2
      have hld : ∀ j, j < 3 → m2.load (m1.load 64#256 + BitVec.ofNat 256 j <<< 5 + 32#256) =
          packed (es.getD j 0) := fun j hj => by
        rw [hA2.2.2 j (by rw [List.length_map]; omega),
          List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map,
          List.getD_eq_getElem _ _ (by omega)]
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
      rw [one_one]
      yul_run using henv
      yul_vars
      rename_i _ _ w10 h10 w11a h11a w11 h11
      subst h10 h11a h11
      have e0 : m2.load (m1.load 64#256 + 32#256) = packed (es.getD 0 0 + sum (es.take 0)) := by
        have := hld 0 (by omega)
        rw [elemAddr] at this
        rw [List.take_zero, show sum [] = (0 : EF) from rfl, add_zero]
        exact this
      rw [e0]
      refine SExecs.loop ?_
      refine STurns.inv (fun l m' => ∃ (j : ℕ), m2 = m' ∧ j ≤ 3 ∧
        l = [st, off, len, packed t', n, m.load 64#256, 0, BitVec.ofNat 256 k, m1.load 64#256,
          packed (es.getD 0 0 + sum (es.take j)), BitVec.ofNat 256 j]) ?_ ?_
      · exact ⟨0, rfl, by omega, rfl⟩
      rintro l m' ⟨j, rfl, hj, rfl⟩
      have hE : (m2.load (m1.load 64#256)).toNat = 3 := by
        rw [hA2.1, List.length_map, hlen3]
      yul_run using henv
      · rename_i hc _
        exact absurd hc (by decide)
      · yul_vars
        rename_i _ _ hbrk heq
        rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
          BitVec.toNat_ofNat, hE, Nat.mod_eq_of_lt (by omega)] at hbrk
        have hj3 : j = 3 := by omega
        subst hj3
        rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
          List.take_of_length_le (by omega)] at heq
        have hsum : es.headD 0 + sum es = t' := by
          rw [show es.headD 0 = es.getD 0 0 from by cases es <;> rfl]
          exact packed_inj heq
        obtain ⟨m3, s3, hm3, hs3⟩ : ∃ m3 s3, m3 = m2 ∧ s3 = s2 := ⟨m2, s2, rfl, rfl⟩
        have hpw : runK (checkPow khash 0) s2 = some ((), s3) := by rw [hs3]; rfl
        have ht3 : TRel env.calldata m3 st off len s3 := by rw [hm3, hs3]; exact ht2
        have hT3 : TStep m2 m3 st := by rw [hm3]; exact TStep.refl m2 st
        rw [← hm3]
        obtain ⟨e3, hK3, hh3⟩ := sum_chal hT1 hT2 hT3 ht3
        refine fun_sample_spec henv e3 hK3 hh3
          fun m4 fuel x0 x1 x2 x3 x4 s4 hdraw hK4 hS4 => ?_
        rw [one_one]
        subst hpl
        obtain ⟨hn4, hfin⟩ := sum_round hheld.1 (by omega) hT1 hH1 hn1 hel1 hlt hT2 hA2
          (by rw [hlen2]; exact hH2) ht3 hT3 hdraw hK4 hS4
        yul_run using henv
        yul_vars
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        yul_run using henv
        yul_vars
        obtain ⟨ht5, hT5, hP5, hn5, hel5, hA5, e5q⟩ := hfin _ rfl
        generalize m4.store (m.load 64#256 + BitVec.ofNat 256 pt.length <<< 5 + 32#256)
          (packed ⟨x0, x1, x2, x3, x4⟩) = m5 at *
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _
        yul_run using henv
        yul_vars
        rw [e5q]
        refine fun_hornerFrom_b_spec henv hA5 rfl ?_
        rw [one_one]
        intro w hw
        subst hw
        yul_run using henv
        yul_vars
        rename_i w8 h8
        subst h8
        exact fun _ => ⟨pt.length + 1, pt ++ [⟨x0, x1, x2, x3, x4⟩], _, s4, _, _, _,
          by rw [BitVec.ofNat_add], Nat.succ_le_of_lt hlt,
          by rw [List.length_append, List.length_singleton],
          SumRun.succ hrun hrd hsum hpw hdraw, ht5, hT5, hP5, hn5, hel5⟩
      · yul_vars
        rename_i _ _ hlt2
        rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
          BitVec.lt_def, BitVec.toNat_ofNat, hE, Nat.mod_eq_of_lt (by omega)] at hlt2
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _
        yul_run using henv
        yul_vars
        rw [hld j hlt2]
        refine usr_addLanes_spec ?_
        rw [one_one]
        intro w hw
        subst hw
        yul_run using henv
        yul_vars
        rename_i w11 h11
        subst h11
        refine fun _ => ⟨j + 1, trivial, by omega, ?_⟩
        rw [addW_packed, sum_take_succ (by omega), add_assoc, BitVec.ofNat_add]

set_option maxHeartbeats 1600000 in
/-- `sumcheck` of the claims' contract: no proof of work, polynomials of twelve coefficients, the
first claim zero. -/
theorem fun_sumcheck_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st off len n : Word} {s : KState} {Q : List Word → Machine → Prop}
    (ht : TRel env.calldata m st off len s)
    (h : ∀ m' pt t' s', SumRun 11 0 n.toNat 0 s pt t' s' → pt.length = n.toNat →
      TRel env.calldata m' st off len s' → TStep m m' st →
      Arr m' (m.load 64#256) (pt.map packed) →
      Held m' (m.load st) (free m) (free m + 32 + 32 * n.toNat) →
      Q [m.load 64#256, packed t'] m') :
    SCall R env fun_sumcheck [st, off, len, n] m Q := by
  have hr := ht.chal
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  have hheld := ht.held
  refine SCall.intro ?_
  simp only [fun_sumcheck, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  rename_i wt hwt
  subst hwt
  refine allocate_zero_spec henv hcd (by omega) fun m0 hF hF64 => ?_
  rw [one_one]
  intro w hw
  subst hw
  obtain ⟨hK0, hS0, hH0⟩ := Fresh.held hr hF
  obtain ⟨ht0, hT0⟩ := ht.keep hK0 hS0 (Same.refl s)
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hFf := hF.free
  have hnlt := n.isLt
  yul_run using henv
  all_goals yul_vars
  · rename_i w1 w2 h2 hz h1
    subst h1 h2
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    subst hz
    rw [← packed_zero]
    exact h m0 [] 0 s (SumRun.zero 0 s) rfl ht0 hT0
      ⟨by rw [hF.len]; rfl, by rw [List.length_map, List.length_nil]; omega,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hH0
  · rename_i w1 h1 w2 h2 hz
    subst h1 h2
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    refine SExecs.loop ?_
    refine STurns.inv (fun l m1 => ∃ (k : ℕ) (pt : List EF) (t' : EF) (s1 : KState)
        (w9 w10 w11 : Word),
        l = [st, off, len, n, m.load 64#256, 0, packed t', BitVec.ofNat 256 k, w9, w10, w11] ∧
        k ≤ n.toNat ∧ pt.length = k ∧ SumRun 11 0 k 0 s pt t' s1 ∧
        TRel env.calldata m1 st off len s1 ∧ TStep m m1 st ∧
        Held m1 (m.load st) (free m) (free m + 32 + 32 * n.toNat) ∧
        m1.load (m.load 64#256) = n ∧ Elems m1 (m.load 64#256) (pt.map packed)) ?_ ?_
    · exact ⟨0, [], 0, s, 0, 0, 0, by rw [packed_zero], Nat.zero_le _, rfl, SumRun.zero 0 s, ht0, hT0, hH0, hF.len,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    rintro l m1 ⟨k, pt, t', s1, w9, w10, w11, rfl, hk, hpl, hrun, ht1, hT1, hH1, hn1, hel1⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i w hz hw
      subst hw
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hz
      have hkn : k = n.toNat := by omega
      subst hkn
      exact h m1 pt t' s1 hrun hpl ht1 hT1
        ⟨by rw [hn1, List.length_map, hpl], by rw [List.length_map, hpl]; omega, hel1⟩ hH1
    · rename_i hlt
      rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hlt
      refine fun_readExtension_spec henv hcd ht1 fun m2 es s2 hrd hlen2 ht2 hT2 hA2 hH2 => ?_
      rw [one_one]
      intro w hw
      subst hw
      have hlen3 : es.length = 12 := hlen2
      have hld : ∀ j, j < 12 → m2.load (m1.load 64#256 + BitVec.ofNat 256 j <<< 5 + 32#256) =
          packed (es.getD j 0) := fun j hj => by
        rw [hA2.2.2 j (by rw [List.length_map]; omega),
          List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map,
          List.getD_eq_getElem _ _ (by omega)]
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
      rw [one_one]
      yul_run using henv
      yul_vars
      rename_i _ _ w10 h10 w11a h11a w11 h11
      subst h10 h11a h11
      have e0 : m2.load (m1.load 64#256 + 32#256) = packed (es.getD 0 0 + sum (es.take 0)) := by
        have := hld 0 (by omega)
        rw [elemAddr] at this
        rw [List.take_zero, show sum [] = (0 : EF) from rfl, add_zero]
        exact this
      rw [e0]
      refine SExecs.loop ?_
      refine STurns.inv (fun l m' => ∃ (j : ℕ), m2 = m' ∧ j ≤ 12 ∧
        l = [st, off, len, n, m.load 64#256, 0, packed t', BitVec.ofNat 256 k, m1.load 64#256,
          packed (es.getD 0 0 + sum (es.take j)), BitVec.ofNat 256 j]) ?_ ?_
      · exact ⟨0, rfl, by omega, rfl⟩
      rintro l m' ⟨j, rfl, hj, rfl⟩
      have hE : (m2.load (m1.load 64#256)).toNat = 12 := by
        rw [hA2.1, List.length_map, hlen3]
      yul_run using henv
      · rename_i hc _
        exact absurd hc (by decide)
      · yul_vars
        rename_i _ _ hbrk heq
        rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
          BitVec.toNat_ofNat, hE, Nat.mod_eq_of_lt (by omega)] at hbrk
        have hj3 : j = 12 := by omega
        subst hj3
        rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
          List.take_of_length_le (by omega)] at heq
        have hsum : es.headD 0 + sum es = t' := by
          rw [show es.headD 0 = es.getD 0 0 from by cases es <;> rfl]
          exact packed_inj heq
        obtain ⟨m3, s3, hm3, hs3⟩ : ∃ m3 s3, m3 = m2 ∧ s3 = s2 := ⟨m2, s2, rfl, rfl⟩
        have hpw : runK (checkPow khash 0) s2 = some ((), s3) := by rw [hs3]; rfl
        have ht3 : TRel env.calldata m3 st off len s3 := by rw [hm3, hs3]; exact ht2
        have hT3 : TStep m2 m3 st := by rw [hm3]; exact TStep.refl m2 st
        rw [← hm3]
        obtain ⟨e3, hK3, hh3⟩ := sum_chal hT1 hT2 hT3 ht3
        refine fun_sample_b_spec henv e3 hK3 hh3
          fun m4 fuel x0 x1 x2 x3 x4 s4 hdraw hK4 hS4 => ?_
        rw [one_one]
        subst hpl
        obtain ⟨hn4, hfin⟩ := sum_round hheld.1 (by omega) hT1 hH1 hn1 hel1 hlt hT2 hA2
          (by rw [hlen2]; exact hH2) ht3 hT3 hdraw hK4 hS4
        yul_run using henv
        yul_vars
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        yul_run using henv
        yul_vars
        obtain ⟨ht5, hT5, hP5, hn5, hel5, hA5, e5q⟩ := hfin _ rfl
        generalize m4.store (m.load 64#256 + BitVec.ofNat 256 pt.length <<< 5 + 32#256)
          (packed ⟨x0, x1, x2, x3, x4⟩) = m5 at *
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _
        yul_run using henv
        yul_vars
        rw [e5q]
        refine fun_hornerFrom_b_spec henv hA5 rfl ?_
        rw [one_one]
        intro w hw
        subst hw
        yul_run using henv
        yul_vars
        rename_i w8 h8
        subst h8
        exact fun _ => ⟨pt.length + 1, pt ++ [⟨x0, x1, x2, x3, x4⟩], _, s4, _, _, _,
          by rw [BitVec.ofNat_add], Nat.succ_le_of_lt hlt,
          by rw [List.length_append, List.length_singleton],
          SumRun.succ hrun hrd hsum hpw hdraw, ht5, hT5, hP5, hn5, hel5⟩
      · yul_vars
        rename_i _ _ hlt2
        rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
          BitVec.lt_def, BitVec.toNat_ofNat, hE, Nat.mod_eq_of_lt (by omega)] at hlt2
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _
        yul_run using henv
        yul_vars
        rw [hld j hlt2]
        refine usr_addLanes_spec ?_
        rw [one_one]
        intro w hw
        subst hw
        yul_run using henv
        yul_vars
        rename_i w11 h11
        subst h11
        refine fun _ => ⟨j + 1, trivial, by omega, ?_⟩
        rw [addW_packed, sum_take_succ (by omega), add_assoc, BitVec.ofNat_add]

end ZkEvm
