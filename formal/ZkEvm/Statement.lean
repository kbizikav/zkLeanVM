module

public import ZkEvm.Quintic

@[expose] public section

/-!
# WHIR's statements

A statement is a point, selectors, values and whether it is about the next row. The contracts'
`statementCommon` is the factor of a statement's weight that its values share: `eq` of its point
and the end of the folding point, or the next-row polynomial there (the Lean verifier's `eqPoly`
and `nextMle`, as `roundWeights` uses them). `Stat` is a statement in the memory; `dense` makes one
of a single value, and `validInitialStatements` checks the shape of a list of them.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The verifier's product is the list's. -/
theorem prod_list (l : List EF) : prod l = l.prod := List.prod_eq_foldl.symm

/-- One more factor. -/
theorem prod_snoc (l : List EF) (x : EF) : prod (l ++ [x]) = prod l * x := by
  unfold prod
  rw [List.foldl_append]
  rfl

/-- The running values of the next-row polynomial after `i` coordinates: the sum, the product of
the `eq` factors, the product of the `x y`. -/
def nextAt (xs ys : List EF) : ℕ → EF × EF × EF
  | 0 => (0, 1, 1)
  | i + 1 =>
    ((xs.getD i 0) * (1 - ys.getD i 0) * (nextAt xs ys i).1 +
        (nextAt xs ys i).2.1 * (1 - xs.getD i 0) * ys.getD i 0,
      (nextAt xs ys i).2.1 * (xs.getD i 0 * ys.getD i 0 + (1 - xs.getD i 0) * (1 - ys.getD i 0)),
      (nextAt xs ys i).2.2 * (xs.getD i 0 * ys.getD i 0))

/-- The running values are the verifier's fold over the first `i` pairs. -/
theorem nextAt_take (xs ys : List EF) : ∀ i, i ≤ xs.length → i ≤ ys.length →
    nextAt xs ys i = (((List.zip xs ys).take i).foldl
      (fun (acc : EF × EF) (xy : EF × EF) =>
        (xy.1 * (1 - xy.2) * acc.1 + acc.2 * (1 - xy.1) * xy.2,
          acc.2 * (xy.1 * xy.2 + (1 - xy.1) * (1 - xy.2)))) (0, 1) |>.1,
      ((List.zip xs ys).take i).foldl
      (fun (acc : EF × EF) (xy : EF × EF) =>
        (xy.1 * (1 - xy.2) * acc.1 + acc.2 * (1 - xy.1) * xy.2,
          acc.2 * (xy.1 * xy.2 + (1 - xy.1) * (1 - xy.2)))) (0, 1) |>.2,
      prod ((List.zipWith (· * ·) xs ys).take i)) := by
  intro i
  induction i with
  | zero => intro _ _; rfl
  | succ i ih =>
    intro h1 h2
    have hz : i < (List.zip xs ys).length := by rw [List.length_zip]; omega
    have hw : i < (List.zipWith (· * ·) xs ys).length := by rw [List.length_zipWith]; omega
    rw [nextAt, ih (by omega) (by omega), List.take_succ_eq_append_getElem hz,
      List.take_succ_eq_append_getElem hw, List.foldl_append, prod_snoc, List.getElem_zip,
      List.getElem_zipWith, List.getD_eq_getElem _ _ (by omega : i < xs.length),
      List.getD_eq_getElem _ _ (by omega : i < ys.length)]
    rfl

/-- At the end they give the next-row polynomial. -/
theorem nextAt_full (xs ys : List EF) (h : xs.length = ys.length) :
    (nextAt xs ys xs.length).1 + (nextAt xs ys xs.length).2.2 = nextMle xs ys := by
  rw [nextAt_take xs ys xs.length (le_refl _) (by omega),
    List.take_of_length_le (by rw [List.length_zip]; omega),
    List.take_of_length_le (by rw [List.length_zipWith]; omega), prod_list,
    ← List.prod_mul_prod_eq_prod_zipWith_of_length_eq _ _ h]
  show _ = _ + prod (xs ++ ys)
  rw [prod_list, List.prod_append]

/-- The product of the `eq` factors of the first `k` coordinates. -/
theorem eqPoly_take (xs ys : List EF) {k : ℕ} (h1 : k < xs.length) (h2 : k < ys.length) :
    prod ((List.zipWith (fun x y => x * y + (1 - x) * (1 - y)) xs ys).take (k + 1)) =
      prod ((List.zipWith (fun x y => x * y + (1 - x) * (1 - y)) xs ys).take k) *
        (xs.getD k 0 * ys.getD k 0 + (1 - xs.getD k 0) * (1 - ys.getD k 0)) := by
  rw [List.take_succ_eq_append_getElem (by rw [List.length_zipWith]; omega), prod_snoc,
    List.getElem_zipWith, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]

set_option maxHeartbeats 1000000 in
/-- `statementCommon`: for a statement whose point is `xs` and a folding point `ys`, `eq` of `xs`
and the last coordinates of `ys`, or the next-row polynomial there if the statement is about the
next row. It reverts if the statement's point is longer. -/
theorem fun_statementCommon_spec (henv : env.self.funs = funs)
    (hcd : env.calldata.size < 2 ^ 256) (hf : 128 ≤ free m) {st point pP isNext : Word}
    {xs ys : List EF} {Q : List Word → Machine → Prop}
    (hpP : m.load (st + 32#256) = pP) (hnx : m.load (st + 128#256) = isNext)
    (hX : Arr m pP (xs.map packed)) (hY : Arr m point (ys.map packed))
    (hst : 96 ≤ st.toNat ∧ st.toNat + 160 ≤ free m)
    (hxp : 96 ≤ pP.toNat ∧ pP.toNat + 32 + 32 * xs.length ≤ free m)
    (hyp : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * ys.length ≤ free m)
    (h : xs.length ≤ ys.length → ∀ m', free m ≤ free m' →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [packed (if isNext = 0 then eqPoly xs (ys.drop (ys.length - xs.length))
        else nextMle xs (ys.drop (ys.length - xs.length)))] m') :
    SCall R env fun_statementCommon [st, point] m Q := by
  obtain ⟨hxl, hxf, hxe⟩ := hX
  obtain ⟨hyl, hyf, hye⟩ := hY
  rw [List.length_map] at hxl hxf hyl hyf
  refine SCall.intro ?_
  simp only [fun_statementCommon, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  rename_i w2 h2 w3 w4 _ h3 h4 _ _
  subst h2 h3 h4
  rw [hpP]
  refine checked_sub_spec fun hsub => ?_
  rw [one_one]
  intro w5 h5
  rw [hxl, hyl] at hsub
  have t5 : w5.toNat = ys.length - xs.length := by
    rw [h5, BitVec.toNat_sub, hxl, hyl]
    have := (m.load point).isLt
    omega
  have e5 : w5 = BitVec.ofNat 256 (ys.length - xs.length) := by
    rw [← t5, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear h5 t5
  subst e5
  have hfm : free m = (m.load 64#256).toNat := rfl
  yul_run using henv
  all_goals yul_vars
  · rename_i w6 _ hnz _ h6 _
    subst h6
    rw [hpP]
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, hnx] at hnz
    refine fun_slice_spec henv hcd hf
      ⟨by rw [List.length_map]; exact hyl, by rw [List.length_map]; exact hyf, hye⟩
      (by rw [List.length_map]; exact hyp) fun hsl m1 hS hfr hf64 hk1 => ?_
    rw [ofNat_toNat_lt (by omega), hxl] at hS
    rw [hxl] at hfr
    rw [one_one]
    intro w7 h7
    subst h7
    have hpl : m1.load pP = m.load pP := load_kept fun i h1 h2 => hk1 i (by omega) (by omega)
    yul_run using henv
    yul_vars
    rename_i w6 a8 w5 a7 w4 w3 a6 w2 w1 a5 w0 a4 a3 a2 a1 xx a0
    subst a8 a7 a6 a5 a4 a2 a0
    have hdl : (ys.drop (ys.length - xs.length)).length = xs.length := by
      rw [List.length_drop]
      omega
    have ez : List.take xs.length (List.drop (ys.length - xs.length) (List.map packed ys)) =
        (ys.drop (ys.length - xs.length)).map packed := by
      rw [List.map_drop]
      exact List.take_of_length_le (by rw [List.length_drop, List.length_map]; omega)
    rw [ez] at hS
    have hX1 : Arr m1 pP (xs.map packed) :=
      Arr.same (m := m) ⟨by rw [List.length_map]; exact hxl, by rw [List.length_map]; exact hxf, hxe⟩
        fun i h1 h2 => hk1 i (by rw [List.length_map] at h2; omega) (by omega)
    have hxk1 : ∀ k, k < xs.length → m1.load (pP + BitVec.ofNat 256 k <<< 5 + 32#256) =
        packed (xs.getD k 0) := fun k hk => by
      rw [elemAddr]
      exact hX1.at hk
    have hzk1 : ∀ k, k < xs.length → m1.load (m.load 64#256 + BitVec.ofNat 256 k <<< 5 + 32#256) =
        packed ((ys.drop (ys.length - xs.length)).getD k 0) := fun k hk => by
      rw [elemAddr]
      exact hS.at (by omega)
    have hxl1 : (m1.load pP).toNat = xs.length := by rw [hpl]; exact hxl
    refine SExecs.loop ?_
    refine STurns.inv (fun l m' => ∃ (k : ℕ) (sa ea pa : EF) (x13 x14 x15 x16 x17 : Word),
      l = [st, point, 0#256, m.load point, st + 32#256,
        BitVec.ofNat 256 (ys.length - xs.length), pP, m.load 64#256, packed sa, m1.load pP,
        packed ea, packed pa, BitVec.ofNat 256 k, x13, x14, x15, x16, x17, 0, 0, 0, 0, 0] ∧
      nextAt xs (ys.drop (ys.length - xs.length)) k = (sa, ea, pa) ∧ k ≤ xs.length ∧ m' = m1) ?_ ?_
    · exact ⟨0, 0, 1, 1, 0, 0, 0, 0, 0, by rw [packed_zero, packed_one], rfl, Nat.zero_le _, rfl⟩
    rintro l m2 ⟨k, sa, ea, pa, x13, x14, x15, x16, x17, rfl, hN, hkn, rfl⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i hc
      exact absurd hc (by decide)
    · rename_i _ hbr
      rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not,
        BitVec.lt_def, hxl1, ofNat_toNat_lt (by omega)] at hbr
      have hke : k = xs.length := by omega
      subst hke
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      intro w2 h2
      subst h2
      yul_run using henv
      have e := nextAt_full xs (ys.drop (ys.length - xs.length)) hdl.symm
      rw [hN] at e
      have := h hsub m2 (by omega) hk1
      rw [ite_eq_right hnz, ← e] at this
      exact this
    · rename_i _ hlt
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
        BitVec.lt_def, hxl1, ofNat_toNat_lt (by omega)] at hlt
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _ w13 h13
      rw [hxk1 k hlt] at h13
      subst h13
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      rw [hzk1 k hlt]
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      intro w14 h14
      subst h14
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      rw [hxk1 k hlt]
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      intro w15 h15
      subst h15
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      rw [hzk1 k hlt]
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      intro w16 h16
      subst h16
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      intro w17 h17
      subst h17
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      intro w8 h8
      subst h8
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      refine usr_subLanes_48210_spec ?_
      rw [one_one, ← packed_one, subW_packed]
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      intro w10 h10
      subst h10
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      intro w11 h11
      subst h11
      yul_run using henv
      yul_vars
      rename_i wk hwk
      rw [← BitVec.ofNat_add] at hwk
      subst hwk
      refine fun _ => ⟨k + 1, _, _, _, _, _, _, _, _, rfl, ?_, by omega, trivial⟩
      rw [nextAt, hN]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show _ = _
        ring
      · show _ = _
        ring
      · rfl
  · rename_i wp w2 h2 _ hnz _ hp _ hz
    subst h2 hp
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      hnx] at hnz
    rw [hpP, bool_ne_zero, decide_eq_true_iff] at hz
    have hx0 : xs = [] := List.length_eq_zero_iff.mp (by rw [← hxl, hz]; rfl)
    subst hx0
    have := h (Nat.zero_le _) m (le_refl _) (fun _ _ _ => rfl)
    rw [ite_eq_left hnz] at this
    rw [← packed_one]
    exact this
  · rename_i wp _ hnz _ hp _ hne
    subst hp
    rw [hpP] at hne ⊢
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      hnx] at hnz
    rw [bool_eq_zero, decide_eq_false_iff_not] at hne
    have hx0 : 0 < xs.length := by
      rcases Nat.eq_zero_or_pos xs.length with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hxl, h0]; rfl)) hne
      · exact h0
    have hxk : ∀ k, k < xs.length → m.load (pP + BitVec.ofNat 256 k <<< 5 + 32#256) =
        packed (xs.getD k 0) := fun k hk => by
      rw [hxe k (by rw [List.length_map]; exact hk), getD_map_packed hk]
    have hyk : ∀ k, k < ys.length → m.load (point + BitVec.ofNat 256 k <<< 5 + 32#256) =
        packed (ys.getD k 0) := fun k hk => by
      rw [hye k (by rw [List.length_map]; exact hk), getD_map_packed hk]
    refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
    rw [one_one]
    intro _ w19 h19
    have e0 : m.load (pP + 32#256) = packed (xs.getD 0 0) := by
      have := hxk 0 hx0
      rw [elemAddr] at this
      exact this
    rw [e0] at h19
    subst h19
    yul_run using henv
    yul_vars
    refine index_dyn_spec fun _ => ?_
    rw [one_one]
    intro _
    rw [hyk _ (by omega)]
    yul_run using henv
    yul_vars
    refine fun_eq_spec ?_
    rw [one_one, eqW_packed]
    intro w2 h2
    subst h2
    yul_run using henv
    yul_vars
    rename_i w20 h20
    subst h20
    have hdl : (ys.drop (ys.length - xs.length)).length = xs.length := by
      rw [List.length_drop]
      omega
    have hstep : ∀ k, k < xs.length → prod ((List.zipWith (fun x y => x * y + (1 - x) * (1 - y)) xs
        (ys.drop (ys.length - xs.length))).take k) *
        (xs.getD k 0 * ys.getD (ys.length - xs.length + k) 0 +
          (1 - xs.getD k 0) * (1 - ys.getD (ys.length - xs.length + k) 0)) =
        prod ((List.zipWith (fun x y => x * y + (1 - x) * (1 - y)) xs
        (ys.drop (ys.length - xs.length))).take (k + 1)) := fun k hk => by
      rw [eqPoly_take xs _ hk (by omega), getD_drop']
    have hinit := hstep 0 hx0
    rw [show prod ((List.zipWith (fun x y => x * y + (1 - x) * (1 - y)) xs
        (ys.drop (ys.length - xs.length))).take 0) = 1 from rfl, one_mul, Nat.add_zero] at hinit
    rw [hinit]
    refine SExecs.loop ?_
    refine STurns.inv (fun l m' => ∃ (k : ℕ) (x21 x22 : Word),
      l = [st, point, packed (prod ((List.zipWith (fun x y => x * y + (1 - x) * (1 - y)) xs
        (ys.drop (ys.length - xs.length))).take k)), m.load point, st + 32#256,
        BitVec.ofNat 256 (ys.length - xs.length), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, pP,
        packed (xs.getD 0 0), BitVec.ofNat 256 k, x21, x22] ∧ 1 ≤ k ∧ k ≤ xs.length ∧ m' = m)
      ?_ ?_
    · exact ⟨1, 0, 0, rfl, le_refl _, hx0, rfl⟩
    rintro l m1 ⟨k, x21, x22, rfl, hk1, hkn, rfl⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i hc
      exact absurd hc (by decide)
    · rename_i w21 _ h21 _ hbr
      subst h21
      rw [hpP, bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not,
        BitVec.lt_def, hxl, ofNat_toNat_lt (by omega)] at hbr
      have hke : k = xs.length := by omega
      subst hke
      have := h hsub m1 (le_refl _) (fun _ _ _ => rfl)
      rw [ite_eq_left hnz] at this
      rw [List.take_of_length_le (by rw [List.length_zipWith, hdl]; omega)]
      exact this
    · rename_i w21 _ h21 _ hlt
      subst h21
      rw [hpP] at hlt ⊢
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
        BitVec.lt_def, hxl, ofNat_toNat_lt (by omega)] at hlt
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _ w22 h22
      rw [hxk k hlt] at h22
      subst h22
      yul_run using henv
      yul_vars
      refine checked_add_spec fun _ => ?_
      rw [one_one, ← BitVec.ofNat_add]
      yul_run using henv
      yul_vars
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      rw [hyk _ (by omega)]
      yul_run using henv
      yul_vars
      refine fun_eq_spec ?_
      rw [one_one, eqW_packed]
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed, hstep k hlt]
      intro w2 h2
      subst h2
      yul_run using henv
      yul_vars
      rename_i wk hwk
      rw [← BitVec.ofNat_add] at hwk
      subst hwk
      exact fun _ => ⟨k + 1, pP, packed (xs.getD k 0), rfl, by omega, by omega, trivial⟩

/-! ## Statements in the memory -/

/-- A new statement: no variables, the three arrays empty, not about the next row. -/
theorem allocate_Statement_spec (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', m'.load (m.load 64#256) = 0#256 → m'.load (m.load 64#256 + 32#256) = 96#256 →
      m'.load (m.load 64#256 + 64#256) = 96#256 → m'.load (m.load 64#256 + 96#256) = 96#256 →
      m'.load (m.load 64#256 + 128#256) = 0#256 →
      free m' = free m + 160 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_struct_struct_Statement [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_struct_struct_Statement, Nat.reduceSub,
    List.reduceReplicate, List.nil_append]
  yul_run using henv
  yul_vars
  refine finalize_allocation_47808_spec fun h1 h2 => ?_
  yul_run
  yul_vars
  rename_i _ p hp w hw _ _ _ _ _
  subst hw hp
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have e64 := toNat_addLit (a := m.load 64#256) (k := 64) (by omega)
  have e96 := toNat_addLit (a := m.load 64#256) (k := 96) (by omega)
  have e128 := toNat_addLit (a := m.load 64#256) (k := 128) (by omega)
  have hfree : free ((((((m.store (64#256) (m.load 64#256 + 160#256)).store (m.load 64#256)
      0#256).store (m.load 64#256 + 32#256) 96#256).store (m.load 64#256 + 64#256) 96#256).store
      (m.load 64#256 + 96#256) 96#256).store (m.load 64#256 + 128#256) 0#256) = free m + 160 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store, h1, hfm]
  refine h _ ?_ ?_ ?_ ?_ (Machine.load_store _ _ _) hfree (by rw [hfree]; omega)
    fun i hi hn => ?_
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

/-- `new uint256[](1)`, as the compiler writes it in place. -/
theorem fresh1 {M : Machine} {cd : Array UInt8} (hcd : cd.size < 2 ^ 256) (hf : 128 ≤ free M)
    (hA : (M.load 64#256 + (64#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat ≤ 18446744073709551615)
    (hB : (M.load 64#256).toNat ≤ (M.load 64#256 + (64#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat) :
    Fresh M (((M.store (64#256) (M.load 64#256 + (64#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256))).store
      (M.load 64#256) 1#256).write (M.load 64#256 + 32#256).toNat
      (readBytes cd (BitVec.ofNat 256 cd.size).toNat (64#256 + 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat)) 1#256 ∧
    free M + 32 + 32 * 1 < 2 ^ 64 := by
  have e64 : (1#256 <<< 5 + 32#256 : Word) = 64#256 := by decide
  have hfr := alloc_fresh (m := M) (n := 1#256) hcd hf (by decide)
    (by rw [e64]; exact Nat.lt_succ_of_le hA) (by rw [e64]; exact hB)
  rw [e64, show (1#256 : Word).toNat = 1 from rfl] at hfr
  exact hfr

/-- What a statement holds: its number of variables, its point's place, its point, selectors and
values, and whether it is about the next row. -/
structure StD where
  /-- The number of variables. -/
  n : Word
  /-- Where the point is. -/
  pP : Word
  /-- The point. -/
  pts : List Word
  /-- The selectors. -/
  sels : List Word
  /-- The values. -/
  vals : List Word
  /-- Whether it is about the next row. -/
  nx : Word

/-- A statement in the memory. -/
structure Stat (m : Machine) (st : Word) (d : StD) : Prop where
  vars : m.load st = d.n
  pt : m.load (st + 32#256) = d.pP
  ptA : Arr m d.pP d.pts
  selA : Arr m (m.load (st + 64#256)) d.sels
  valA : Arr m (m.load (st + 96#256)) d.vals
  next : m.load (st + 128#256) = d.nx
  inb : 96 ≤ st.toNat ∧ st.toNat + 160 ≤ free m
  ptb : 96 ≤ d.pP.toNat ∧ d.pP.toNat + 32 + 32 * d.pts.length ≤ free m
  selb : 96 ≤ (m.load (st + 64#256)).toNat ∧
    (m.load (st + 64#256)).toNat + 32 + 32 * d.sels.length ≤ free m
  valb : 96 ≤ (m.load (st + 96#256)).toNat ∧
    (m.load (st + 96#256)).toNat + 32 + 32 * d.vals.length ≤ free m

/-- `dense`: a new statement of one value, with the selector `0`. -/
theorem fun_dense_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {n point value : Word} {pts : List Word}
    {Q : List Word → Machine → Prop} (hP : Arr m point pts)
    (hpb : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * pts.length ≤ free m)
    (h : ∀ m', Stat m' (m.load 64#256) ⟨n, point, pts, [0], [value], 0⟩ → free m' = free m + 288 →
      free m' < 2 ^ 64 → (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [m.load 64#256] m') :
    SCall R env fun_dense [n, point, value] m Q := by
  refine SCall.intro ?_
  simp only [fun_dense, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  refine allocate_Statement_spec henv hf fun ma a0 a32 a64 a96 a128 afr aflt ak => ?_
  rw [one_one]
  intro st hst
  subst hst
  yul_run using henv
  yul_vars
  rename_i w4 h4 w3 h3 w2 h2 w1 h1 w0 _ _ _ h0
  subst h4 h3 h2 h1 h0
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have e64 := toNat_addLit (a := m.load 64#256) (k := 64) (by omega)
  have e96 := toNat_addLit (a := m.load 64#256) (k := 96) (by omega)
  have e128 := toNat_addLit (a := m.load 64#256) (k := 128) (by omega)
  have b0 : ((ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point).load
      (m.load 64#256) = n := by
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  have b32 : ((ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point).load
      (m.load 64#256 + 32#256) = point := Machine.load_store _ _ _
  have b128 : ((ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point).load
      (m.load 64#256 + 128#256) = 0#256 := by
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), a128]
  have bfr : free ((ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point) =
      free m + 160 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
    exact afr
  have bk : ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) →
      ((ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point).byte i = m.byte i :=
    fun i hi hn => by
      rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
      exact ak i hi hn
  clear a0 a32 a64 a96 a128 afr ak
  generalize (ma.store (m.load 64#256) n).store (m.load 64#256 + 32#256) point = mb at *
  refine finalize_allocation_spec fun hA hB => ?_
  yul_run using henv
  yul_vars
  rename_i w7 w8 _ h7 _ _ _ h8
  subst h7 h8
  obtain ⟨F1, F1lt⟩ := fresh1 hcd (by omega : 128 ≤ free mb) hA hB
  have t1 : (mb.load 64#256).toNat = free m + 160 := bfr
  have F1f := F1.free
  have F1l := F1.len
  have F1z := F1.zero
  have F1k := F1.kept
  rw [show (1#256 : Word).toNat = 1 from rfl] at F1f F1z
  clear F1 hA hB
  generalize ((mb.store (64#256) _).store (mb.load 64#256) 1#256).write _ _ = mc at *
  generalize hp1 : mb.load 64#256 = p1 at *
  have p32 := toNat_addLit (a := p1) (k := 32) (by omega)
  have d0 : (mc.store (m.load 64#256 + 64#256) p1).load (m.load 64#256) = n := by
    rw [Machine.load_store_ne _ _ (by omega),
      load_kept fun i h1 h2 => F1k i (by omega) (by omega)]
    exact b0
  have d32 : (mc.store (m.load 64#256 + 64#256) p1).load (m.load 64#256 + 32#256) = point := by
    rw [Machine.load_store_ne _ _ (by omega),
      load_kept fun i h1 h2 => F1k i (by omega) (by omega)]
    exact b32
  have d64 : (mc.store (m.load 64#256 + 64#256) p1).load (m.load 64#256 + 64#256) = p1 :=
    Machine.load_store _ _ _
  have d128 : (mc.store (m.load 64#256 + 64#256) p1).load (m.load 64#256 + 128#256) = 0#256 := by
    rw [Machine.load_store_ne _ _ (by omega),
      load_kept fun i h1 h2 => F1k i (by omega) (by omega)]
    exact b128
  have dl : (mc.store (m.load 64#256 + 64#256) p1).load p1 = 1#256 := by
    rw [Machine.load_store_ne _ _ (by omega)]
    exact F1l
  have de : (mc.store (m.load 64#256 + 64#256) p1).load (p1 + 32#256) = 0#256 := by
    rw [Machine.load_store_ne _ _ (by omega)]
    exact load_zero fun i hi => F1z _ (by omega) (by omega)
  have dfr : free (mc.store (m.load 64#256 + 64#256) p1) = free m + 224 := by
    rw [free, Machine.load_store_ne _ _ (by omega)]
    show free mc = _
    omega
  have dk : ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) →
      (mc.store (m.load 64#256 + 64#256) p1).byte i = m.byte i := fun i hi hn => by
    rw [Machine.byte_store_ne _ _ (by omega), F1k i (by omega) hn]
    exact bk i hi hn
  clear F1f F1l F1z F1k b0 b32 b128 bfr bk
  generalize mc.store (m.load 64#256 + 64#256) p1 = md at *
  refine finalize_allocation_spec fun hA hB => ?_
  yul_run using henv
  yul_vars
  refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
  rw [one_one]
  intro _
  yul_run using henv
  yul_vars
  obtain ⟨F2, F2lt⟩ := fresh1 hcd (by omega : 128 ≤ free md) hA hB
  have t2 : (md.load 64#256).toNat = free m + 224 := dfr
  have F2f := F2.free
  have F2l := F2.len
  have F2k := F2.kept
  rw [show (1#256 : Word).toNat = 1 from rfl] at F2f
  clear F2 hA hB
  generalize ((md.store (64#256) _).store (md.load 64#256) 1#256).write _ _ = me at *
  generalize hp2 : md.load 64#256 = p2 at *
  have q32 := toNat_addLit (a := p2) (k := 32) (by omega)
  have hfe : free me = free m + 288 := by omega
  have gk : ∀ i, i < free md → ¬(64 ≤ i ∧ i < 96) →
      ¬((m.load 64#256).toNat + 96 ≤ i ∧ i < (m.load 64#256).toNat + 128) →
      ((me.store (m.load 64#256 + 96#256) p2).store (p2 + 32#256) value).byte i = md.byte i :=
    fun i hi hn _ => by
      rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
      exact F2k i hi hn
  have g64 : ((me.store (m.load 64#256 + 96#256) p2).store (p2 + 32#256) value).load
      (m.load 64#256 + 64#256) = p1 := by
    rw [load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega)]
    exact d64
  have g96 : ((me.store (m.load 64#256 + 96#256) p2).store (p2 + 32#256) value).load
      (m.load 64#256 + 96#256) = p2 := by
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  have gfr : free ((me.store (m.load 64#256 + 96#256) p2).store (p2 + 32#256) value) =
      free m + 288 := by
    rw [free, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
    exact hfe
  refine h _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ gfr (by rw [gfr]; omega) fun i hi hn => ?_
  · rw [load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega)]
    exact d0
  · rw [load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega)]
    exact d32
  · show Arr _ point pts
    exact Arr.same hP fun i h1 h2 => by
      rw [gk i (by omega) (by omega) (by omega)]
      exact dk i (by omega) (by omega)
  · rw [g64]
    refine ⟨?_, by rw [List.length_singleton]; omega, fun j hj => ?_⟩
    · rw [load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega), dl]
      rfl
    · rw [List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [elemAddr, show p1 + BitVec.ofNat 256 (32 * 0 + 32) = p1 + 32#256 from rfl,
        load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega)]
      exact de
  · rw [g96]
    refine ⟨?_, by rw [List.length_singleton]; omega, fun j hj => ?_⟩
    · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), F2l]
      rfl
    · rw [List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [elemAddr]
      exact Machine.load_store _ _ _
  · rw [load_kept fun i h1 h2 => gk i (by omega) (by omega) (by omega)]
    exact d128
  · rw [gfr]
    omega
  · show 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * pts.length ≤ _
    rw [gfr]
    omega
  · show _ ∧ _ + 32 + 32 * [(0 : Word)].length ≤ _
    rw [g64, gfr, List.length_singleton]
    omega
  · show _ ∧ _ + 32 + 32 * [value].length ≤ _
    rw [g96, gfr, List.length_singleton]
    omega
  · rw [gk i (by omega) hn (by omega)]
    exact dk i hi hn

/-- A flag that is zero. -/
theorem zero_eq_bool {b : Bool} : (0 : Word) = Evm.bool b ↔ b = false := by
  rw [eq_comm]
  exact bool_eq_zero

/-- What `validInitialStatements` asks of a statement. -/
def StD.Valid (d : StD) (nv : Word) : Prop :=
  d.n = nv ∧ d.pts.length ≤ nv.toNat ∧ d.vals ≠ [] ∧
    d.sels.length = d.vals.length ∧ nv.toNat - d.pts.length < 256 ∧
    ∀ s ∈ d.sels, s.toNat < 2 ^ (nv.toNat - d.pts.length)

set_option maxHeartbeats 2000000 in
/-- `validInitialStatements`: it gives a nonzero word only if there is a statement and each has
the given number of variables, a point no longer than that, a value, as many selectors as values,
and selectors that fit the variables its point leaves. -/
theorem fun_validInitialStatements_spec (henv : env.self.funs = funs) {sts nv : Word}
    {ps : List Word} {ds : List StD} {Q : List Word → Machine → Prop}
    (hA : Arr m sts ps) (hS : List.Forall₂ (Stat m) ps ds)
    (h : ∀ b, (b ≠ 0 → ds ≠ [] ∧ ∀ d ∈ ds, d.Valid nv) → Q [b] m) :
    SCall R env fun_validInitialStatements [sts, nv] m Q := by
  obtain ⟨hl, hlf, he⟩ := hA
  have hlen := hS.length_eq
  have h0 : Q [0#256] m := h 0 fun hn => absurd rfl hn
  refine SCall.intro ?_
  simp only [fun_validInitialStatements, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  all_goals yul_vars
  · subst_vars
    exact h0
  rename_i w2 h2 w3 h3 _ hne
  subst h2 h3
  rw [bool_eq_zero, decide_eq_false_iff_not] at hne
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (k : ℕ) (x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Word),
    l = [sts, nv, 0, BitVec.ofNat 256 k, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] ∧
    k ≤ ps.length ∧ (∀ d ∈ ds.take k, d.Valid nv) ∧ m' = m) ?_ ?_
  · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, rfl, Nat.zero_le _, fun d hd => by simp at hd, rfl⟩
  rintro l m1 ⟨k, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, rfl, hk, hv, rfl⟩
  yul_run using henv
  all_goals yul_vars
  · rename_i hc _ _
    exact absurd hc (by decide)
  · rename_i w hw _ hbr
    subst hw
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not,
      BitVec.lt_def, hl, ofNat_toNat_lt (by omega)] at hbr
    have hke : k = ps.length := by omega
    subst hke
    refine h _ fun _ => ⟨fun hd => hne (BitVec.eq_of_toNat_eq ?_), ?_⟩
    · rw [hl, hlen, hd]
      rfl
    · rw [hlen, List.take_length] at hv
      exact hv
  rename_i _ hlt
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def, hl, ofNat_toNat_lt (by omega)] at hlt
  have hkd : k < ds.length := by omega
  obtain ⟨d, hd⟩ : ∃ d, ds[k] = d := ⟨_, rfl⟩
  have hSt : Stat m1 (ps.getD k 0) d := by
    rw [← hd, List.getD_eq_getElem _ _ hlt]
    exact hS.get hlt hkd
  have htk : ds.take (k + 1) = ds.take k ++ [d] := by
    rw [← hd]
    exact List.take_succ_eq_append_getElem hkd
  clear hd
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := hSt
  refine index_dyn_spec fun _ => ?_
  rw [one_one]
  intro _ w4 h4
  rw [he k hlt] at h4
  subst h4
  yul_run using henv
  all_goals yul_vars
  all_goals subst_vars
  any_goals (with_reducible exact h0)
  all_goals rename_i x2 x1 x0 a0
  all_goals simp only [bool_eq_zero, bool_ne_zero, zero_eq_bool, decide_eq_true_iff,
    decide_eq_false_iff_not, not_not, not_true_eq_false] at x2 x1 x0 a0
  all_goals try first
    | (with_reducible exact absurd x0 a0)
    | (with_reducible exact absurd x1 x0)
    | (with_reducible exact absurd x1 x2)
  rw [s2] at x1 ⊢
  have hpl := s3.1
  have hsl := s4.1
  have hvl := s5.1
  have f1 : d.n = nv := by rw [← s1]; exact x2
  have f2 : d.pts.length ≤ nv.toNat := by
    rw [BitVec.lt_def, hpl] at x1
    omega
  have f3 : d.vals ≠ [] := fun hd => x0 (BitVec.eq_of_toNat_eq (by rw [hvl, hd]; rfl))
  have f4 : d.sels.length = d.vals.length := by rw [← hsl, ← hvl, a0]
  refine checked_sub_spec fun _ => ?_
  rw [one_one]
  intro w10 h10
  have t10 : w10.toNat = nv.toNat - d.pts.length := by
    rw [h10, BitVec.toNat_sub, hpl]
    have := nv.isLt
    omega
  clear h10
  yul_run using henv
  all_goals yul_vars
  · rename_i w hw _
    subst hw
    exact h0
  rename_i w11 w12a h12a w12 h12 w13 hlt256 h11 h13
  subst h12a h12 h11 h13
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def, show (256#256 : Word).toNat = 256 from rfl] at hlt256
  have hN : (1#256 <<< w10.toNat : Word).toNat = 2 ^ (nv.toNat - d.pts.length) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
      Nat.one_mul, t10]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  generalize Evm.bool (decide (m1.load (ps.getD k 0) = nv)) = y5
  generalize Evm.bool (decide (nv < m1.load d.pP)) = y6
  generalize Evm.bool (decide (m1.load (m1.load (ps.getD k 0 + 96#256)) = 0)) = y7
  generalize m1.load (m1.load (ps.getD k 0 + 64#256)) = y9
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (j : ℕ) (y14 : Word),
    l = [sts, nv, 0, BitVec.ofNat 256 k, ps.getD k 0, y5, y6, y7, 0, y9, w10,
      1#256 <<< w10.toNat, BitVec.ofNat 256 j, ps.getD k 0 + 64#256, y14] ∧
    j ≤ d.sels.length ∧ (∀ s ∈ d.sels.take j, s.toNat < 2 ^ (nv.toNat - d.pts.length)) ∧
    m' = m1) ?_ ?_
  · exact ⟨0, x14, rfl, Nat.zero_le _, fun s hs => by simp at hs, rfl⟩
  rintro l m2 ⟨j, y14, rfl, hj, hsv, rfl⟩
  have hsb := s4.2.1
  yul_run using henv
  all_goals yul_vars
  · rename_i hc _ _
    exact absurd hc (by decide)
  · rename_i wS wk _ hS' _ hbr hwk
    subst hS' hwk
    rw [← BitVec.ofNat_add]
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      hsl, ofNat_toNat_lt (by omega)] at hbr
    have hje : j = d.sels.length := by omega
    subst hje
    rw [List.take_length] at hsv
    refine fun _ => ⟨k + 1, _, _, _, _, _, _, _, _, _, _, _, rfl, by omega, fun d' hd' => ?_,
      trivial⟩
    rw [htk, List.mem_append, List.mem_singleton] at hd'
    rcases hd' with hd' | rfl
    · exact hv d' hd'
    · exact ⟨f1, f2, f3, f4, by omega, hsv⟩
  rename_i wS _ hS' _ hlt2
  subst hS'
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def, hsl, ofNat_toNat_lt (by omega)] at hlt2
  refine index_dyn_spec fun _ => ?_
  rw [one_one]
  intro _
  rw [s4.2.2 j hlt2]
  yul_run using henv
  all_goals yul_vars
  · rename_i w hw
    subst hw
    exact h0
  · rename_i hok wj hwj
    subst hwj
    rw [← BitVec.ofNat_add]
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def, hN, List.getD_eq_getElem _ _ hlt2] at hok
    refine fun _ => ⟨j + 1, _, rfl, by omega, fun s hs => ?_, trivial⟩
    rw [List.take_succ_eq_append_getElem hlt2, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact hsv s hs
    · exact hok

/-- A word whose low four bits are zero. -/
theorem and15 {x : Word} (h : x &&& 15#256 = 0) : x.toNat % 16 = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (15#256 : Word).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at this
  exact this

/-- `interleavedSelectors`: it gives a nonzero word only for sixteen selectors
`f, f + 8, f + 1, f + 9, …, f + 7, f + 15` with `f` a multiple of sixteen. -/
theorem fun_interleavedSelectors_spec (henv : env.self.funs = funs) {p : Word} {ws : List Word}
    {Q : List Word → Machine → Prop} (hA : Arr m p ws)
    (h : ∀ b, (b ≠ 0 → ws.length = 16 ∧ (ws.getD 0 0).toNat % 16 = 0 ∧ ∀ i, i < 8 →
      (ws.getD (2 * i) 0).toNat = (ws.getD 0 0).toNat + i ∧
      (ws.getD (2 * i + 1) 0).toNat = (ws.getD 0 0).toNat + 8 + i) → Q [b] m) :
    SCall R env fun_interleavedSelectors [p] m Q := by
  obtain ⟨hl, hlf, he⟩ := hA
  have h0 : Q [0#256] m := h 0 fun hn => absurd rfl hn
  refine SCall.intro ?_
  simp only [fun_interleavedSelectors, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  all_goals yul_vars
  · rename_i w2 w3 _ h2 h3 hne
    subst h2 h3
    rw [bool_ne_zero, decide_eq_true_iff] at hne
    have h16 : ws.length = 16 := by rw [← hl, hne]; rfl
    have e0 : m.load (p + 32#256) = ws.getD 0 0 := by
      have := he 0 (by omega)
      rw [elemAddr] at this
      exact this
    refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
    rw [one_one]
    intro _ w hw
    rw [e0] at hw
    subst hw
    yul_run using henv
    all_goals yul_vars
    · rename_i w hw _
      subst hw
      exact h0
    rename_i w4a h4a w4 h4 h15
    subst h4a h4
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not]
      at h15
    have hm := and15 h15
    refine SExecs.loop ?_
    refine STurns.inv (fun l m' => ∃ (i : ℕ) (y1 y2 y3 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Word),
      l = [p, y1, y2, y3, BitVec.ofNat 256 i, x5, x6, x7, x8, x9, x10, x11, x12, x13] ∧ i ≤ 8 ∧
      (∀ j, j < i → (ws.getD (2 * j) 0).toNat = (ws.getD 0 0).toNat + j ∧
        (ws.getD (2 * j + 1) 0).toNat = (ws.getD 0 0).toNat + 8 + j) ∧ m' = m) ?_ ?_
    · exact ⟨0, _, _, _, _, _, _, _, _, _, _, _, _, rfl, by omega, fun j hj => by omega, rfl⟩
    rintro l m1 ⟨i, y1, y2, y3, x5, x6, x7, x8, x9, x10, x11, x12, x13, rfl, hi, hv, rfl⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i w hw hex
      subst hw
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
        show (8#256 : Word).toNat = 8 from rfl] at hex
      have hie : i = 8 := by omega
      subst hie
      exact h _ fun _ => ⟨h16, hm, hv⟩
    rename_i w5 w6 hlt h5 h6 hz6
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 from rfl] at hlt
    rw [shl1] at h5
    subst h5
    subst hz6
    clear h6
    refine index_dyn_spec fun _ => ?_
    rw [one_one]
    intro _ w7 h7
    rw [he (2 * i) (by omega)] at h7
    subst h7
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
    rw [one_one]
    intro _
    rw [e0]
    refine checked_add_spec fun hadd => ?_
    rw [one_one]
    rw [ofNat_toNat_lt (by omega)] at hadd
    yul_run using henv
    all_goals yul_vars
    · rename_i w8 w9 w6 h6 w10 h8 h9 hA h10 _
      subst h6 h8 h9
      rw [bool_ne_zero, decide_eq_true_iff] at hA
      rw [← BitVec.ofNat_add] at h10
      subst h10
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _ w11 h11
      rw [he (2 * i + 1) (by omega)] at h11
      subst h11
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
      rw [one_one]
      intro _ w12 h12
      rw [e0] at h12
      subst h12
      yul_run using henv
      yul_vars
      rename_i w13 h13 hno
      subst h13
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_add,
        show (8#256 : Word).toNat = 8 from rfl] at hno
      have t13 : (ws.getD 0 0 + 8#256).toNat = (ws.getD 0 0).toNat + 8 := by
        rw [BitVec.toNat_add, show (8#256 : Word).toNat = 8 from rfl]
        have := (ws.getD 0 0).isLt
        omega
      refine checked_add_spec fun hadd2 => ?_
      rw [one_one]
      rw [ofNat_toNat_lt (by omega), t13] at hadd2
      yul_run using henv
      all_goals yul_vars
      · rename_i w9 w hw _ _
        subst hw
        exact h0
      · rename_i w9 wi h9 hz9 hwi
        subst h9 hwi
        rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
          not_not] at hz9
        rw [← BitVec.ofNat_add]
        refine fun _ => ⟨i + 1, _, _, _, _, _, _, _, _, _, _, _, _, rfl, by omega,
          fun j hj => ?_, trivial⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hv j hj
        · exact ⟨by rw [hA, hadd], by rw [hz9, hadd2]⟩
    · rename_i w hw _ _ _ _
      subst hw
      exact h0
    · rename_i w8 w9 wi h8 h9 hz8 hz9 hwi
      subst h9
      rw [bool_eq_zero, decide_eq_false_iff_not] at hz9
      exact absurd hz8 hz9
  · rename_i w hw _ _ _ _ _
    subst hw
    exact h0
  · rename_i w2 w3 _ _ _ _ _ h2 h3 hz2 hz3
    subst h3
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz3
    exact absurd hz2 hz3

end ZkEvm
