module

public import ZkLeanVM.Whir.ZkRel
public import ZkLeanVM.Whir.ColsArk

@[expose] public section

/-!
# A code switch of the hiding opening, without the transcript

A code switch commits the folded message as a new oracle and a mask, then adds to the relation
the old oracle's out-of-domain answers and opened rows, combined with the powers of a challenge.

* `swPoly`: the polynomial a new message and a mask stand for: the message, then the mask's
  first coefficients. An answer is its value at the answer's point (`swVal`).
* `sw_fold`, `switch_rel`: the relation after the switch is the relation before it, plus the
  combination of the answers' errors; so but for as many challenges as answers, the new relation
  fails unless the old one holds and every answer is right (`switch_bad`).
* Out-of-domain points that separate polynomials (`psep`, `eq_of_psep`), and where the queries
  must fall: where the folded tree agrees with a candidate far from it (`cmiss`).
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Air Polynomial

/-! ## The polynomial of a message and a mask -/

/-- **The polynomial of a message and a mask**: the message's univariate polynomial, then the
mask's first `k` coefficients. -/
noncomputable def swPoly (m : ℕ) (T : List EF) (s : EF[X]) (k : ℕ) : EF[X] :=
  uni m T + X ^ (2 ^ m) * trn k s

theorem eval_swPoly {m : ℕ} {T : List EF} (hT : T.length = 2 ^ m) (s : EF[X]) (k : ℕ) (x : EF) :
    (swPoly m T s k).eval x
      = evalMultilinearByEvals T (expandFromUnivariate x m) + x ^ (2 ^ m) * (trn k s).eval x := by
  rw [swPoly, eval_add, eval_mul, eval_pow, eval_X, eval_uni m T x hT]

theorem coeff_swPoly (m : ℕ) (T : List EF) (s : EF[X]) (k i : ℕ) :
    (swPoly m T s k).coeff i
      = if i < 2 ^ m then (uni m T).coeff i
        else if i - 2 ^ m < k then s.coeff (i - 2 ^ m) else 0 := by
  have hpos := Nat.two_pow_pos m
  rw [swPoly, coeff_add, coeff_X_pow_mul', coeff_trn]
  by_cases h : i < 2 ^ m
  · simp [h, Nat.not_le.mpr h]
  · have := coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_uni_le m T) (show 2 ^ m - 1 < i by omega))
    simp [h, Nat.not_lt.mp h, this]

theorem degree_swPoly_lt (m : ℕ) (T : List EF) (s : EF[X]) (k : ℕ) :
    (swPoly m T s k).degree < (2 ^ m + k : ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_swPoly, ite_eq_right fun h' => absurd h' (by omega),
    ite_eq_right fun h' => absurd h' (by omega)]

/-- Equal with more of the masks' coefficients, equal with fewer. -/
theorem swPoly_mono {m k k' : ℕ} {T T' : List EF} {s s' : EF[X]} (hk : k' ≤ k)
    (h : swPoly m T s k = swPoly m T' s' k) : swPoly m T s k' = swPoly m T' s' k' := by
  ext i
  have e := congrArg (fun p => p.coeff i) h
  simp only [coeff_swPoly] at e ⊢
  by_cases h1 : i < 2 ^ m
  · simpa [h1] using e
  · by_cases h2 : i - 2 ^ m < k'
    · simpa [h1, h2, show i - 2 ^ m < k by omega] using e
    · simp [h1, h2]

/-- The message of the polynomial. -/
theorem unInv_swPoly {m : ℕ} {T : List EF} (hT : T.length = 2 ^ m) (s : EF[X]) (k : ℕ) :
    unInv m (swPoly m T s k) = T := by
  rw [unInv_congr m (q := uni m T) fun i hi => by rw [coeff_swPoly, ite_eq_left hi],
    unInv_uni m T hT]

theorem pdot_zero : ∀ u : List EF, pdot 0 u = 0
  | [] => rfl
  | a :: u => by rw [pdot, divX_zero, pdot_zero u]; simp

/-! ## The switch's loop -/

/-- **A step of the switch's loop**: an answer `(point, value, slots)` adds a term at the point,
the point's powers on the mask's first `slots` coefficients, and the value to the target, all
times the challenge's next power. The state: the mask's covector, the new terms, the target and
the power. -/
def swStep (m maskSlots skip : ℕ) (nu : EF) (s : List EF × List Term × EF × EF)
    (x : EF × EF × ℕ) : List EF × List Term × EF × EF :=
  (List.zipWith (· + ·) s.1
      (geometric (s.2.2.2 * x.1.pow (2 ^ m)) x.1 x.2.2 ++ List.replicate (maskSlots - x.2.2) 0),
    s.2.1 ++ [{ selector := 0, selectorVars := 0, point := expandFromUnivariate x.1 m,
                isNext := false, coeff := s.2.2.2, skip := skip }],
    s.2.2.1 + s.2.2.2 * x.2.1, s.2.2.2 * nu)

/-- **An answer, of a message and a mask**: the polynomial of the message and the mask's first
`slots` coefficients, at the answer's point. -/
noncomputable def swVal (m : ℕ) (T : List EF) (s : EF[X]) (x : EF × EF × ℕ) : EF :=
  (swPoly m T s x.2.2).eval x.1

theorem length_geometric (s x : EF) : ∀ n : ℕ, (geometric s x n).length = n
  | 0 => rfl
  | n + 1 => by rw [geometric, List.length_cons, length_geometric (s * x) x n]

/-- **The switch's loop**: the new terms against a table, the mask against its covector, less
the target, change by the combination of the answers' errors. -/
theorem sw_fold {m maskSlots skip : ℕ} (nu : EF) {T : List EF} (hT : T.length = 2 ^ m)
    (s : EF[X]) {ch : List EF} (hch : ch.length = skip) :
    ∀ (answers : List (EF × EF × ℕ)) (st : List EF × List Term × EF × EF),
      (∀ x ∈ answers, x.2.2 ≤ maskSlots) → st.1.length = maskSlots →
      ((answers.foldl (swStep m maskSlots skip nu) st).1.length = maskSlots) ∧
      (cubeSum m fun y => tW (answers.foldl (swStep m maskSlots skip nu) st).2.1 (ch ++ y)
          * evalMultilinearByEvals T y)
        + pdot s (answers.foldl (swStep m maskSlots skip nu) st).1
        - (answers.foldl (swStep m maskSlots skip nu) st).2.2.1
        = (cubeSum m fun y => tW st.2.1 (ch ++ y) * evalMultilinearByEvals T y)
          + pdot s st.1 - st.2.2.1
          + st.2.2.2 * evalUnivariate (answers.map fun x => swVal m T s x - x.2.1) nu
  | [], st, _, hl => ⟨hl, by simp [evalUnivariate]⟩
  | x :: answers, st, hs, hl => by
    have hx := hs x List.mem_cons_self
    have hg : (geometric (st.2.2.2 * x.1.pow (2 ^ m)) x.1 x.2.2
        ++ List.replicate (maskSlots - x.2.2) 0).length = maskSlots := by
      rw [List.length_append, length_geometric, List.length_replicate]; omega
    obtain ⟨hl', ih⟩ := sw_fold nu hT s hch answers (swStep m maskSlots skip nu st x)
      (fun y hy => hs y (List.mem_cons_of_mem _ hy)) (by
        show (List.zipWith _ _ _).length = _
        rw [List.length_zipWith, hl, hg, Nat.min_self])
    refine ⟨hl', ?_⟩
    rw [List.foldl_cons, ih]
    have hterm : (cubeSum m fun y => tW (swStep m maskSlots skip nu st x).2.1 (ch ++ y)
          * evalMultilinearByEvals T y)
        = (cubeSum m fun y => tW st.2.1 (ch ++ y) * evalMultilinearByEvals T y)
          + st.2.2.2 * evalMultilinearByEvals T (expandFromUnivariate x.1 m) := by
      rw [evalML_eq_cubeSum (expandFromUnivariate x.1 m) T, length_expand, ← cubeSum_mul_left,
        ← cubeSum_add]
      refine cubeSum_congr fun y _ _ => ?_
      show tW (st.2.1 ++ [_]) (ch ++ y) * _ = _
      rw [tW_append]
      simp only [tW, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Term.evaluate, ← hch, List.drop_left, List.drop_zero, Bool.false_eq_true, ↓reduceIte,
        eqAtIndex, List.range_zero, List.map_nil, prod_eq, List.prod_nil]
      ring
    have hpd : pdot s (swStep m maskSlots skip nu st x).1
        = pdot s st.1 + st.2.2.2 * (x.1 ^ (2 ^ m) * (trn x.2.2 s).eval x.1) := by
      show pdot s (List.zipWith _ _ _) = _
      rw [pdot_zipWith_add s _ _ (by rw [hl, hg]), pdot_append_zeros, pdot_geometric, EF_pow_eq]
      ring
    have hsw : (swStep m maskSlots skip nu st x).2.2.1 = st.2.2.1 + st.2.2.2 * x.2.1 := rfl
    have hco : (swStep m maskSlots skip nu st x).2.2.2 = st.2.2.2 * nu := rfl
    rw [hterm, hpd, hsw, hco]
    simp only [List.map_cons, evalUnivariate, List.foldr_cons, swVal, eval_swPoly hT]
    ring

/-- **The relation a switch leaves**: the answers' terms, the mask's covector, the target. -/
def swRel (rel : Relation) (sw : List EF × List Term × EF × EF) : Relation :=
  { target := sw.2.2.1, terms := rel.terms ++ sw.2.1, masks := rel.masks ++ [sw.1],
    challenges := rel.challenges }

/-- **The relation after a switch**, of a table and masks: the relation before it and the
answers' errors, combined with the challenge's powers. -/
theorem switch_rel {m maskSlots : ℕ} (nu : EF) {T : List EF} (hT : T.length = 2 ^ m)
    (rel : Relation) {ξ : List EF[X]} (hξ : rel.masks.length ≤ ξ.length)
    (answers : List (EF × EF × ℕ)) (hs : ∀ x ∈ answers, x.2.2 ≤ maskSlots) :
    RelAt m (swRel rel (answers.foldl (swStep m maskSlots rel.challenges.length nu)
        (List.replicate maskSlots 0, [], rel.target, nu))) T ξ
      ↔ evalUnivariate
        (((cubeSum m fun y => tW rel.terms (rel.challenges ++ y) * evalMultilinearByEvals T y)
            + mdot ξ rel.masks - rel.target)
          :: answers.map fun x => swVal m T (ξ.getD rel.masks.length 0) x - x.2.1) nu = 0 := by
  obtain ⟨_, h⟩ := sw_fold (maskSlots := maskSlots) nu hT (ξ.getD rel.masks.length 0)
    (ch := rel.challenges) rfl answers (List.replicate maskSlots 0, [], rel.target, nu) hs
    (by simp)
  have h0 : (cubeSum m fun y => tW ([] : List Term) (rel.challenges ++ y)
      * evalMultilinearByEvals T y) = 0 := by simp [tW, cubeSum_zero]
  dsimp only at h
  rw [h0, pdot_replicate_zero] at h
  unfold RelAt swRel
  dsimp only
  have hm : mdot ξ (rel.masks ++ [(answers.foldl (swStep m maskSlots rel.challenges.length nu)
        (List.replicate maskSlots 0, [], rel.target, nu)).1])
      = mdot ξ rel.masks + pdot (ξ.getD rel.masks.length 0)
        (answers.foldl (swStep m maskSlots rel.challenges.length nu)
          (List.replicate maskSlots 0, [], rel.target, nu)).1 := by
    rw [mdot_append _ _ _ hξ]
    congr 1
    cases hd : ξ.drop rel.masks.length with
    | nil =>
      have : ξ.length ≤ rel.masks.length := List.drop_eq_nil_iff.mp hd
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
      simp only [mdot, Option.getD_none, pdot_zero]
    | cons p ps =>
      have : ξ.getD rel.masks.length 0 = p := by
        have := congrArg (fun l => l.getD 0 0) hd
        simpa [List.getD_eq_getElem?_getD] using this
      rw [this, mdot, mdot_nil_right, add_zero]
  rw [hm]
  have hsum : (cubeSum m fun y =>
      tW (rel.terms ++ (answers.foldl (swStep m maskSlots rel.challenges.length nu)
        (List.replicate maskSlots 0, [], rel.target, nu)).2.1) (rel.challenges ++ y)
        * evalMultilinearByEvals T y)
      = (cubeSum m fun y => tW rel.terms (rel.challenges ++ y) * evalMultilinearByEvals T y)
        + cubeSum m fun y =>
          tW (answers.foldl (swStep m maskSlots rel.challenges.length nu)
            (List.replicate maskSlots 0, [], rel.target, nu)).2.1 (rel.challenges ++ y)
            * evalMultilinearByEvals T y := by
    rw [← cubeSum_add]
    refine cubeSum_congr fun y _ _ => ?_
    rw [tW_append]
    ring
  rw [hsum]
  simp only [evalUnivariate, List.foldr_cons] at h ⊢
  constructor
  · intro e
    linear_combination e - h
  · intro e
    linear_combination e + h

/-- **The switch's challenge.** But for as many challenges as answers, the relation after the
switch fails of a table and masks, unless the relation before it holds and every answer is the
value of their polynomial. -/
theorem switch_bad {m maskSlots : ℕ} {T : List EF} (hT : T.length = 2 ^ m) (rel : Relation)
    {ξ : List EF[X]} (hξ : rel.masks.length ≤ ξ.length) (answers : List (EF × EF × ℕ))
    (hs : ∀ x ∈ answers, x.2.2 ≤ maskSlots)
    (hne : ¬ (RelAt m rel T ξ
      ∧ ∀ x ∈ answers, swVal m T (ξ.getD rel.masks.length 0) x = x.2.1)) :
    ∃ S : Finset EF, S.card ≤ answers.length ∧ ∀ nu ∉ S,
      ¬ RelAt m (swRel rel (answers.foldl (swStep m maskSlots rel.challenges.length nu)
        (List.replicate maskSlots 0, [], rel.target, nu))) T ξ := by
  set L := ((cubeSum m fun y => tW rel.terms (rel.challenges ++ y) * evalMultilinearByEvals T y)
      + mdot ξ rel.masks - rel.target)
    :: answers.map fun x => swVal m T (ξ.getD rel.masks.length 0) x - x.2.1 with hL
  have hLne : L ≠ List.replicate L.length 0 := by
    intro e
    apply hne
    have hall : ∀ a ∈ L, a = 0 := fun a ha => by
      rw [e] at ha
      exact (List.mem_replicate.mp ha).2
    refine ⟨sub_eq_zero.mp (hall _ List.mem_cons_self), fun x hx => sub_eq_zero.mp
      (hall _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))⟩
  refine ⟨coeffsBad L (List.replicate L.length 0),
    card_coeffsBad_le (by simp [hL]) (by simp [hL]), fun nu hnu hrel => ?_⟩
  have := evalUnivariate_ne (by simp) hLne hnu
  rw [evalUnivariate_replicate_zero] at this
  exact this ((switch_rel nu hT rel hξ answers hs).mp hrel)

/-! ## Points that separate polynomials -/

open Classical in
/-- The points two different polynomials agree at. -/
noncomputable def psep (G G' : EF[X]) : Finset EF :=
  if G ≠ G' then (G - G').roots.toFinset else ∅

theorem card_psep_le {D : ℕ} {G G' : EF[X]} (hG : G.degree < D) (hG' : G'.degree < D) :
    (psep G G').card ≤ D - 1 := by
  unfold psep
  split
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_le_of_degree_lt_nat (lt_of_le_of_lt (degree_sub_le _ _) (max_lt hG hG'))))
  · simp

theorem not_mem_psep {G G' : EF[X]} (hne : G ≠ G') {x : EF} (hx : x ∉ psep G G') :
    G.eval x ≠ G'.eval x := by
  rw [psep, ite_eq_left hne, Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne), IsRoot.def,
    eval_sub, sub_eq_zero] at hx
  exact hx

/-- Points that separate the polynomials of a list leave one that takes given values at them. -/
theorem eq_of_psep {ι : Type} (g : ι → EF[X]) {cl : List ι} {pts : List EF}
    (hpw : cl.Pairwise fun c c' => ∃ x ∈ pts, x ∉ psep (g c) (g c')) {c c' : ι}
    (hc : c ∈ cl) (hc' : c' ∈ cl) (hag : ∀ x ∈ pts, (g c).eval x = (g c').eval x) :
    g c = g c' := by
  by_contra hne
  have hor : (∃ x ∈ pts, x ∉ psep (g c) (g c')) ∨ (∃ x ∈ pts, x ∉ psep (g c') (g c)) := by
    induction cl with
    | nil => exact absurd hc List.not_mem_nil
    | cons A cl ih =>
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hc with rfl | hct
      · rcases List.mem_cons.mp hc' with rfl | hct'
        · exact absurd rfl hne
        · exact Or.inl (hpw.1 _ hct')
      · rcases List.mem_cons.mp hc' with rfl | hct'
        · exact Or.inr (hpw.1 _ hct)
        · exact ih hpw.2 hct hct'
  rcases hor with ⟨x, hx, hxs⟩ | ⟨x, hx, hxs⟩
  · exact not_mem_psep hne hxs (hag x hx)
  · exact not_mem_psep (Ne.symm hne) hxs (hag x hx).symm

/-! ## The queries of a candidate far from the folded tree -/

open Classical in
/-- **Where the queries must fall**: where the folded tree agrees with a candidate far from it,
if there is one. -/
noncomputable def cmiss (N D : ℕ) (xs : ℕ → EF) (a : ℕ) (u : ℕ → List EF)
    (C : EF[X] → Prop) : Finset ℕ :=
  if h : ∃ Q, C Q ∧ ¬ CClose N D 1 xs a u [Q] then CAgr N xs u [Classical.choose h] else ∅

theorem card_cmiss_le {N D a : ℕ} {xs : ℕ → EF} {u : ℕ → List EF} {C : EF[X] → Prop}
    (hC : ∀ Q, C Q → Q.degree < D) : (cmiss N D xs a u C).card ≤ a - 1 := by
  unfold cmiss
  split
  · next h =>
    have hs := Classical.choose_spec h
    have : ¬ a ≤ (CAgr N xs u [Classical.choose h]).card := fun hle =>
      hs.2 ⟨rfl, fun p hp => by rw [List.mem_singleton.mp hp]; exact hC _ hs.1, hle⟩
    omega
  · simp

theorem cmiss_eq {N D a : ℕ} {xs : ℕ → EF} {u : ℕ → List EF} {C : EF[X] → Prop}
    (huniq : ∀ Q Q', C Q → C Q' → Q = Q') {Q : EF[X]} (hQ : C Q)
    (hfar : ¬ CClose N D 1 xs a u [Q]) : cmiss N D xs a u C = CAgr N xs u [Q] := by
  unfold cmiss
  split
  · next h => rw [huniq _ _ (Classical.choose_spec h).1 hQ]
  · next h => exact absurd ⟨Q, hQ, hfar⟩ h

/-- A row of one cell is a column's where the cell is the column's value. -/
theorem mem_CAgr_single {N : ℕ} {xs : ℕ → EF} {u : ℕ → List EF} {Q : EF[X]} {j : ℕ} {c : EF}
    (hj : j < N) (hu : u j = [c]) : j ∈ CAgr N xs u [Q] ↔ c = Q.eval (xs j) := by
  rw [mem_CAgr, hu]
  simp [colLeaf, hj]

end ZkLeanVM.Whir
