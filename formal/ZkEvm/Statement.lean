module

public import ZkEvm.Quintic

@[expose] public section

/-!
# WHIR's statements

A statement is a point, selectors, values and whether it is about the next row. The contracts'
`statementCommon` is the factor of a statement's weight that its values share: `eq` of its point
and the end of the folding point, or the next-row polynomial there (the Lean verifier's `eqPoly`
and `nextMle`, as `roundWeights` uses them).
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

end ZkEvm
