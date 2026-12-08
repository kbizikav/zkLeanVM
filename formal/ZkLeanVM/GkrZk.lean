module

public import ZkLeanVM.PadsRun
public import ZkStatement.Verifier.Logup

@[expose] public section

/-!
# The masked GKR for a sum of fractions

`verifyGkrQuotientZk` opens the top layer's 32 fractions on a line and checks that the numerator
of their sum over the product of the denominators is zero; no denominator is tested. Each layer's
sumcheck is masked, and its four evaluations are opened on a line.

`zk_gkr_sound`: if the checks hold, no challenge is bad and the claims handed on are the values of
the numerators' and the denominators' extensions, then the numerator of the sum of all the
fractions over the product of all the denominators (`numer`) is zero.
-/

namespace ZkLeanVM

open ZkStatement ZkStatement.Verifier Finset Polynomial ZkLeanVM.Air

/-! ## The numerator of a sum of fractions -/

/-- `Σ_i n_i Π_{j ≠ i} d_j`: the numerator of the sum of the fractions `n_i / d_i` over the product
of the denominators. -/
def numer : List EF → List EF → EF
  | n :: N, d :: D => n * D.prod + d * numer N D
  | _, _ => 0

/-- Adding neighbouring fractions keeps the numerator, and the product of the denominators. -/
theorem numer_up : ∀ N D : List EF, N.length = D.length → D.length % 2 = 0 →
    numer (upNum N D) (upDen D) = numer N D ∧ (upDen D).prod = D.prod
  | [], [], _, _ => by simp [upNum, upDen, numer]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | [_], [_], _, h => by simp at h
  | [_], _ :: _ :: _, h, _ => by simp at h
  | _ :: _ :: _, [_], h, _ => by simp at h
  | n₁ :: n₂ :: ns, d₁ :: d₂ :: ds, hlen, heven => by
    obtain ⟨ih₁, ih₂⟩ := numer_up ns ds (by simpa using hlen)
      (by simp only [List.length_cons] at heven; omega)
    simp only [upNum, upDen, numer, List.prod_cons, ih₁, ih₂]
    exact ⟨by ring, by ring⟩

theorem numer_iterate_up (m k : ℕ) : ∀ {t : List EF × List EF}, t.1.length = 2 ^ (k + m) →
    t.2.length = 2 ^ (k + m) → numer (up^[m] t).1 (up^[m] t).2 = numer t.1 t.2 := by
  induction m with
  | zero => intro t _ _; rfl
  | succ m ih =>
    intro t h₁ h₂
    rw [Function.iterate_succ_apply]
    have hpow : 2 ^ (k + (m + 1)) = 2 * 2 ^ (k + m) := by rw [← add_assoc, pow_succ, mul_comm]
    rw [hpow] at h₁ h₂
    rw [ih (t := up t) (by rw [up, length_upNum (h₁.trans h₂.symm)]; omega)
      (by rw [up, length_upDen]; omega)]
    exact (numer_up t.1 t.2 (h₁.trans h₂.symm) (by omega)).1

theorem filterMap_zipIdx_keep (i : ℕ) : ∀ (l : List EF) (k : ℕ), (i < k ∨ k + l.length ≤ i) →
    ((l.zipIdx k).filterMap fun (x : EF × ℕ) => if x.2 = i then none else some x.1) = l
  | [], _, _ => rfl
  | d :: l, k, h => by
    have hk : k ≠ i := by simp only [List.length_cons] at h; omega
    rw [List.zipIdx_cons, List.filterMap_cons]
    simp only [hk, ↓reduceIte]
    rw [filterMap_zipIdx_keep i l (k + 1) (by simp only [List.length_cons] at h; omega)]

theorem topNumerator_aux : ∀ (N D P : List EF), N.length = D.length →
    ((N.zipIdx P.length).map fun (x : EF × ℕ) => x.1 * Verifier.prod
        ((P ++ D).zipIdx.filterMap fun (y : EF × ℕ) => if y.2 = x.2 then none else some y.1)).sum
      = P.prod * numer N D
  | [], [], _, _ => by simp [numer]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | n :: N, d :: D, P, h => by
    have ih := topNumerator_aux N D (P ++ [d]) (by simpa using h)
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append, List.prod_append, List.prod_singleton] at ih
    have hskip : ((P ++ d :: D).zipIdx.filterMap
        fun (y : EF × ℕ) => if y.2 = P.length then none else some y.1) = P ++ D := by
      rw [List.zipIdx_append, List.filterMap_append, List.zipIdx_cons, List.filterMap_cons,
        filterMap_zipIdx_keep P.length P 0 (Or.inr (by omega)),
        filterMap_zipIdx_keep P.length D _ (Or.inl (by omega))]
      simp
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, hskip, prod_eq, List.prod_append,
      numer]
    ring

/-- **`topNumerator` is the numerator**, of the numerators then as many denominators. -/
theorem topNumerator_eq {N D : List EF} (h : N.length = D.length) :
    topNumerator (N ++ D) = numer N D := by
  have aux := topNumerator_aux N D [] h
  simp only [List.length_nil, List.nil_append, List.prod_nil, one_mul] at aux
  have hhalf : (N ++ D).length / 2 = N.length := by rw [List.length_append, h]; omega
  rw [← aux, topNumerator]
  simp only [hhalf, List.take_left', List.drop_left', sum_eq]

/-- **The numerator of the cells' fractions is the bus's**: `busSum` of the cells that are not
padding. -/
theorem numer_eq_busSum (gamma : EF) (beta : List EF) : ∀ real : List (EF × List EF),
    numer (real.map (·.1)) (real.map fun c => gamma - evalMultilinearByEvals c.2 beta)
      = Logup.busSum (fun i : Fin real.length => real[i].1) (fun i => real[i].2) gamma beta
  | [] => by simp [numer, Logup.busSum]
  | c :: real => by
    have ih := numer_eq_busSum gamma beta real
    have hprod : (real.map fun c => gamma - evalMultilinearByEvals c.2 beta).prod
        = ∏ j : Fin real.length, (gamma - evalMultilinearByEvals real[j].2 beta) :=
      (Fin.prod_univ_fun_getElem real _).symm
    have h0 : (univ.erase (0 : Fin (real.length + 1)))
        = (univ : Finset (Fin real.length)).map (Fin.succEmb _) := by
      ext j
      simp [Fin.exists_succ_eq]
    have hs : ∀ i : Fin real.length, (univ.erase i.succ)
        = insert (0 : Fin (real.length + 1)) ((univ.erase i).map (Fin.succEmb _)) := by
      intro i
      ext j
      cases j using Fin.cases with
      | zero => simp [Fin.succ_ne_zero, eq_comm]
      | succ j => simp
    rw [List.map_cons, List.map_cons, numer, ih, hprod]
    show _ = ∑ i : Fin (real.length + 1), (c :: real)[i].1
      * ∏ j ∈ univ.erase i, (gamma - evalMultilinearByEvals (c :: real)[j].2 beta)
    rw [Fin.sum_univ_succ, h0, Finset.prod_map, Logup.busSum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs i, Finset.prod_insert (by simp [Fin.succ_ne_zero, eq_comm]), Finset.prod_map]
    simp only [Fin.getElem_fin, Fin.val_succ, Fin.val_zero, List.getElem_cons_succ,
      List.getElem_cons_zero, Fin.coe_succEmb]
    ring

/-! ## A line's image, as a function of its challenge -/

variable (pad : ℕ → EF)

/-- The image of a line's check as a function of the challenge, were the hidden values `v`: the
check on `v + T m` less the hidden polynomial at `T`. It is written before the challenge is
drawn. -/
def lineImage (direction coefficients : ℕ) (f : List EF → EF) (sent v : List EF) (T : EF) : EF :=
  f (v.zipIdx.map fun x => x.1 + T * pad (direction + x.2))
    - Verifier.dotProduct (lineHidden pad coefficients sent) ((powers T (sent.length + 1)).drop 1)

theorem dotProduct_zeros : ∀ (a L : List EF), (∀ x ∈ L, x = 0) → Verifier.dotProduct a L = 0
  | [], L, _ => dotProduct_nil_left L
  | _ :: _, [], _ => dotProduct_nil_right _
  | a :: as, x :: L, h => by
    rw [dotProduct_cons, h x List.mem_cons_self,
      dotProduct_zeros as L fun y hy => h y (List.mem_cons_of_mem _ hy)]
    ring

/-- At zero, the image is the check on the hidden values. -/
theorem lineImage_zero (direction coefficients : ℕ) (f : List EF → EF) (sent v : List EF) :
    lineImage pad direction coefficients f sent v 0 = f v := by
  have hv : (v.zipIdx.map fun x => x.1 + 0 * pad (direction + x.2)) = v :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [lineImage, hv, dotProduct_zeros, sub_zero]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  simp [powers, EF_pow_eq]

/-- **The form of a line's image is the image at the challenge**, the forms of the values
standing for `v`. -/
theorem padEval_lineImage_of (direction coefficients : ℕ) (f : List EF → EF) (sent : List EF)
    (t : EF) (w v : List EF)
    (hv : (lineForms direction coefficients sent.length f sent t w).1.map (padEval pad) = v) :
    padEval pad (lineForms direction coefficients sent.length f sent t w).2
      = lineImage pad direction coefficients f sent v t := by
  rw [padEval_lineValues] at hv
  have hw : (v.zipIdx.map fun x => x.1 + t * pad (direction + x.2)) = w := by
    subst hv
    exact List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [padEval_lineImage, lineImage, hw]

/-! ## A masked layer -/

/-- What one masked layer reads and draws: the batching challenge, the masked sumcheck's
challenge, value, polynomials and challenges, the line's coefficients, challenge and values, the
last challenge; and the pads it spends, the mask's from `first` and the line's from
`direction`. -/
structure ZkGkrLayer where
  alpha : EF
  eps : EF
  value : EF
  rounds : List (List EF × EF)
  sent : List EF
  t : EF
  w : List EF
  beta : EF
  first : ℕ
  direction : ℕ

/-- The check a layer's line opens: the summand's factor, of the four evaluations. -/
def layerCheck (alpha : EF) (v : List EF) : EF :=
  alpha * v.getD 2 0 * v.getD 3 0 + (v.getD 0 0 * v.getD 3 0 + v.getD 1 0 * v.getD 2 0)

/-- The four evaluations the layer's forms stand for. -/
def ZkGkrLayer.vals (L : ZkGkrLayer) : List EF :=
  L.w.zipIdx.map fun x => x.1 - L.t * pad (L.direction + x.2)

/-- The plain layer the masked one stands for. -/
def ZkGkrLayer.plain (L : ZkGkrLayer) : GkrLayer :=
  ⟨L.alpha, L.rounds, (L.vals pad).getD 0 0, (L.vals pad).getD 1 0, (L.vals pad).getD 2 0,
    (L.vals pad).getD 3 0, L.beta⟩

/-- The point and the claims a layer hands on. -/
def zkLayerNext (L : ZkGkrLayer) : List EF × EF × EF :=
  (sumcheckPoint L.rounds ++ [L.beta],
    (1 - L.beta) * (L.plain pad).nl + L.beta * (L.plain pad).nr,
    (1 - L.beta) * (L.plain pad).dl + L.beta * (L.plain pad).dr)

/-- The last value of the layer's sumcheck, unmasked. -/
def ZkGkrLayer.summand (L : ZkGkrLayer) : EF :=
  L.eps⁻¹ * ((sumcheckClaim L.value L.rounds).getD 0 - maskFn pad L.first 3 (L.rounds.map (·.2)))

/-- **A masked layer's checks**, from the claims `cn` and `cd` at `point`: the masked sumcheck's,
and the two forms that must vanish. -/
def ZkLayerOk (point : List EF) (cn cd : EF) (L : ZkGkrLayer) : Prop :=
  L.eps ≠ 0 ∧ L.rounds.length = point.length ∧ L.w.length = 4 ∧ L.sent.length = 2
    ∧ (sumcheckClaim L.value L.rounds).isSome
    ∧ L.eps * (cn + L.alpha * cd) + cubeSum point.length (maskFn pad L.first 3) - L.value = 0
    ∧ L.summand pad - eqPoly point (sumcheckPoint L.rounds)
        * (layerCheck L.alpha L.w - Verifier.dotProduct
            (lineHidden pad (L.direction + 4) L.sent) ((powers L.t (L.sent.length + 1)).drop 1))
      = 0

/-- The four evaluations a layer's line is to open. -/
def trueFour (N D s : List EF) : List EF :=
  [evalMultilinearByEvals N (s ++ [0]), evalMultilinearByEvals N (s ++ [1]),
    evalMultilinearByEvals D (s ++ [0]), evalMultilinearByEvals D (s ++ [1])]

/-- No challenge of the layer is bad, `N` and `D` the tables of the layer below: the batching
challenge, the masked sumcheck's, the line's, the last. -/
def ZkLayerAvoids (N D point : List EF) (cn cd : EF) (L : ZkGkrLayer) : Prop :=
  L.alpha ∉ affineBad cn cd (evalMultilinearByEvals (upNum N D) point)
      (evalMultilinearByEvals (upDen D) point)
    ∧ SumcheckAvoids 3
      (fun x => L.eps * layerSummand N D point L.alpha x + maskFn pad L.first 3 x.reverse) []
      L.rounds
    ∧ L.t ∉ lineBad (fun T => eqPoly point (sumcheckPoint L.rounds)
        * lineImage pad L.direction (L.direction + 4) (layerCheck L.alpha) L.sent
          (trueFour N D (sumcheckPoint L.rounds)) T) (L.summand pad)
    ∧ L.beta ∉ gkrBetaBad N D (L.plain pad)

/-- If the line through the four evaluations read meets the right one at `beta`, they are the
right ones, `beta` not being bad. -/
theorem gkr_four_eq {N D : List EF} {L : GkrLayer} (hβ : L.beta ∉ gkrBetaBad N D L)
    (heq : ((1 - L.beta) * L.nl + L.beta * L.nr, (1 - L.beta) * L.dl + L.beta * L.dr)
      = (evalMultilinearByEvals N (sumcheckPoint L.rounds ++ [L.beta]),
        evalMultilinearByEvals D (sumcheckPoint L.rounds ++ [L.beta]))) :
    (L.nl, L.nr) = (evalMultilinearByEvals N (sumcheckPoint L.rounds ++ [0]),
        evalMultilinearByEvals N (sumcheckPoint L.rounds ++ [1]))
      ∧ (L.dl, L.dr) = (evalMultilinearByEvals D (sumcheckPoint L.rounds ++ [0]),
        evalMultilinearByEvals D (sumcheckPoint L.rounds ++ [1])) := by
  by_contra hfour
  rw [evalML_snoc_affine N, evalML_snoc_affine D] at heq
  unfold gkrBetaBad at hβ
  dsimp only at hβ
  simp only [Prod.mk.injEq] at heq
  split at hβ
  · next hn =>
    refine affine_ne (x := L.beta) ?_ hβ (by linear_combination heq.1)
    intro hpair
    simp only [Prod.mk.injEq] at hpair
    exact hn (by rw [Prod.mk.injEq]; exact ⟨hpair.1, by linear_combination hpair.1 + hpair.2⟩)
  · next hn =>
    have hd : (L.dl, L.dr) ≠ (evalMultilinearByEvals D (sumcheckPoint L.rounds ++ [0]),
        evalMultilinearByEvals D (sumcheckPoint L.rounds ++ [1])) :=
      fun hd => hfour ⟨not_not.mp hn, hd⟩
    refine affine_ne (x := L.beta) ?_ hβ (by linear_combination heq.2)
    intro hpair
    simp only [Prod.mk.injEq] at hpair
    exact hd (by rw [Prod.mk.injEq]; exact ⟨hpair.1, by linear_combination hpair.1 + hpair.2⟩)

/-- **One masked layer is sound.** Wrong claims one layer up yield wrong claims on the layer
below, unless a challenge is bad. -/
theorem zk_gkr_layer_sound {N D point : List EF} (h : N.length = D.length) {cn cd : EF}
    {L : ZkGkrLayer}
    (hne : (cn, cd)
      ≠ (evalMultilinearByEvals (upNum N D) point, evalMultilinearByEvals (upDen D) point))
    (hok : ZkLayerOk pad point cn cd L) (hav : ZkLayerAvoids pad N D point cn cd L) :
    ((zkLayerNext pad L).2.1, (zkLayerNext pad L).2.2)
      ≠ (evalMultilinearByEvals N (zkLayerNext pad L).1,
        evalMultilinearByEvals D (zkLayerNext pad L).1) := by
  obtain ⟨heps, hlen, hw, -, hsome, hrel, hline⟩ := hok
  obtain ⟨hα, hsc, ht, hβ⟩ := hav
  obtain ⟨last, hlast⟩ := Option.isSome_iff_exists.mp hsome
  -- the batched claim is wrong, so the unmasked last value of the sumcheck is
  have hbatch := affine_ne hne hα
  rw [← cubeSum_layerSummand h point L.alpha] at hbatch
  have hsum := zk_sumcheck_sound (F := fun x => layerSummand N D point L.alpha x.reverse)
    (degLE_layerSummand N D point L.alpha).reverse (le_refl 3) pad heps hrel hlast hlen
    (by simpa only [List.reverse_reverse] using hsc)
    (by rw [cubeSum_reverse]; exact hbatch)
  intro heq
  -- the four evaluations are the right ones
  obtain ⟨hn, hd⟩ := gkr_four_eq (L := L.plain pad) hβ heq
  have hvlen : (L.vals pad).length = 4 := by simp [ZkGkrLayer.vals, hw]
  obtain ⟨a, b, c, d, hvals⟩ : ∃ a b c d, L.vals pad = [a, b, c, d] := by
    match L.vals pad, hvlen with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  simp only [ZkGkrLayer.plain, hvals, List.getD_cons_zero, List.getD_cons_succ,
    Prod.mk.injEq] at hn hd
  have hv : L.vals pad = trueFour N D (sumcheckPoint L.rounds) := by
    rw [hvals, trueFour, hn.1, hn.2, hd.1, hd.2]
  -- so the line's check is on the right ones, and the challenge of the line is bad
  apply hsum
  have hS : L.summand pad
      = L.eps⁻¹ * (last - maskFn pad L.first 3 (L.rounds.map (·.2))) := by
    rw [ZkGkrLayer.summand, hlast, Option.getD_some]
  have himage := padEval_lineImage_of pad L.direction (L.direction + 4) (layerCheck L.alpha)
    L.sent L.t L.w _ ((padEval_lineValues pad _ _ _ _ _ _ _).trans hv)
  rw [padEval_lineImage] at himage
  rw [himage] at hline
  rw [← hS, line_sound ht (sub_eq_zero.mp hline), lineImage_zero]
  simp only [layerSummand, layerCheck, trueFour, sumcheckPoint, List.getD_cons_zero,
    List.getD_cons_succ]
  ring

/-! ## The layers -/

/-- The masked layers' checks, top to bottom, from the claims `cn` and `cd` at `point`: the last
point and the claims there are `out`. -/
def ZkGkrOk : (point : List EF) → (cn cd : EF) → List ZkGkrLayer → List EF × EF × EF → Prop
  | point, cn, cd, [], out => out = (point, cn, cd)
  | point, cn, cd, L :: rest, out =>
    ZkLayerOk pad point cn cd L
      ∧ ZkGkrOk (zkLayerNext pad L).1 (zkLayerNext pad L).2.1 (zkLayerNext pad L).2.2 rest out

/-- No challenge of any layer is bad, `t` the tables of the bottom layer. -/
def ZkGkrAvoids (t : List EF × List EF) :
    (point : List EF) → (cn cd : EF) → List ZkGkrLayer → Prop
  | _, _, _, [] => True
  | point, cn, cd, L :: rest =>
    ZkLayerAvoids pad (up^[rest.length] t).1 (up^[rest.length] t).2 point cn cd L
      ∧ ZkGkrAvoids t (zkLayerNext pad L).1 (zkLayerNext pad L).2.1 (zkLayerNext pad L).2.2 rest

/-- **The masked layers are sound.** Wrong claims on the top layer yield wrong claims on the
bottom one, unless a challenge is bad. -/
theorem zkGkrOk_sound {t : List EF × List EF} (ht : t.1.length = t.2.length) :
    ∀ (layers : List ZkGkrLayer) (point : List EF) (cn cd : EF) (out : List EF × EF × EF),
      (cn, cd) ≠ (evalMultilinearByEvals (up^[layers.length] t).1 point,
        evalMultilinearByEvals (up^[layers.length] t).2 point) →
      ZkGkrOk pad point cn cd layers out → ZkGkrAvoids pad t point cn cd layers →
      (out.2.1, out.2.2) ≠ (evalMultilinearByEvals t.1 out.1, evalMultilinearByEvals t.2 out.1)
  | [], point, cn, cd, out, hne, hok, _ => by
    obtain rfl : out = (point, cn, cd) := hok
    exact hne
  | L :: rest, point, cn, cd, out, hne, hok, hav => by
    rw [List.length_cons, Function.iterate_succ_apply'] at hne
    have hstep := zk_gkr_layer_sound pad (length_iterate_up_eq rest.length ht) hne hok.1 hav.1
    exact zkGkrOk_sound ht rest _ _ _ out hstep hok.2 hav.2

theorem length_zkGkrOk : ∀ (layers : List ZkGkrLayer) {point : List EF} {cn cd : EF}
    {out : List EF × EF × EF}, ZkGkrOk pad point cn cd layers out →
    out.1.length = point.length + layers.length
  | [], point, cn, cd, out, h => by
    obtain rfl : out = (point, cn, cd) := h
    rfl
  | L :: rest, point, cn, cd, out, h => by
    rw [length_zkGkrOk rest h.2, List.length_cons]
    simp only [zkLayerNext, sumcheckPoint, List.length_append, List.length_reverse,
      List.length_map, List.length_singleton, h.1.2.1]
    ring

/-! ## The protocol -/

/-- What the masked GKR verifier reads and draws: the top line's coefficients, challenge and
values, the pads of its direction, the point, and the layers. -/
structure ZkGkrTranscript where
  sent : List EF
  t : EF
  w : List EF
  direction : ℕ
  point : List EF
  layers : List ZkGkrLayer

/-- The 64 values the top line's forms stand for: 32 numerators, then 32 denominators. -/
def ZkGkrTranscript.vals (τ : ZkGkrTranscript) : List EF :=
  τ.w.zipIdx.map fun x => x.1 - τ.t * pad (τ.direction + x.2)

/-- The form of the top layer's numerator, which must vanish. -/
def ZkGkrTranscript.top (τ : ZkGkrTranscript) : EF :=
  topNumerator τ.w - Verifier.dotProduct (lineHidden pad (τ.direction + 64) τ.sent)
    ((powers τ.t (τ.sent.length + 1)).drop 1)

/-- **The masked GKR verifier's checks** (`verifyGkrQuotientZk`), but that the top numerator
vanishes: the last point and the claims there are `out`. -/
def ZkGkrTranscript.Ok (τ : ZkGkrTranscript) (out : List EF × EF × EF) : Prop :=
  τ.w.length = 64 ∧ τ.sent.length = 32 ∧ τ.point.length = 5
    ∧ ZkGkrOk pad τ.point (evalMultilinearByEvals ((τ.vals pad).take 32) τ.point)
      (evalMultilinearByEvals ((τ.vals pad).drop 32) τ.point) τ.layers out

/-- No challenge is bad, `t` the fractions' numerators and denominators: no coordinate of the
first point hides a wrong top layer, no layer's challenge is bad, and the top line's challenge
is not. -/
def ZkGkrTranscript.Avoids (t : List EF × List EF) (τ : ZkGkrTranscript) : Prop :=
  (if (τ.vals pad).take 32 ≠ (up^[τ.layers.length] t).1 then
      MleAvoids ((τ.vals pad).take 32) (up^[τ.layers.length] t).1 τ.point
    else if (τ.vals pad).drop 32 ≠ (up^[τ.layers.length] t).2 then
      MleAvoids ((τ.vals pad).drop 32) (up^[τ.layers.length] t).2 τ.point
    else True)
    ∧ ZkGkrAvoids pad t τ.point (evalMultilinearByEvals ((τ.vals pad).take 32) τ.point)
      (evalMultilinearByEvals ((τ.vals pad).drop 32) τ.point) τ.layers
    ∧ τ.t ∉ lineBad (lineImage pad τ.direction (τ.direction + 64) topNumerator τ.sent
      ((up^[τ.layers.length] t).1 ++ (up^[τ.layers.length] t).2)) 0

/-- **The masked GKR for a sum of fractions is sound.** If the checks hold, the top numerator's
form vanishes, no challenge is bad, and the two claims handed on are the values at the last point
of the extensions of the numerators `t.1` and the denominators `t.2`, then the numerator of the
sum of the fractions over the product of the denominators is zero. No denominator need be
nonzero. -/
theorem zk_gkr_sound {t : List EF × List EF} {τ : ZkGkrTranscript}
    (hN : t.1.length = 2 ^ (τ.point.length + τ.layers.length))
    (hD : t.2.length = 2 ^ (τ.point.length + τ.layers.length))
    {out : List EF × EF × EF} (hok : τ.Ok pad out) (htop : τ.top pad = 0)
    (hav : τ.Avoids pad t)
    (hnum : out.2.1 = evalMultilinearByEvals t.1 out.1)
    (hden : out.2.2 = evalMultilinearByEvals t.2 out.1) :
    numer t.1 t.2 = 0 := by
  obtain ⟨hw, -, hpoint, hlayers⟩ := hok
  obtain ⟨havTop, havLayers, havLine⟩ := hav
  obtain ⟨htopN, htopD⟩ := length_iterate_up τ.layers.length τ.point.length hN hD
  have hvlen : (τ.vals pad).length = 64 := by simp [ZkGkrTranscript.vals, hw]
  have hpow : 2 ^ τ.point.length = 32 := by rw [hpoint]; rfl
  -- the top layer opened is the right one: otherwise the claims handed on would be wrong
  have hright : (τ.vals pad).take 32 = (up^[τ.layers.length] t).1
      ∧ (τ.vals pad).drop 32 = (up^[τ.layers.length] t).2 := by
    by_contra hwrong
    have hne : (evalMultilinearByEvals ((τ.vals pad).take 32) τ.point,
          evalMultilinearByEvals ((τ.vals pad).drop 32) τ.point)
        ≠ (evalMultilinearByEvals (up^[τ.layers.length] t).1 τ.point,
          evalMultilinearByEvals (up^[τ.layers.length] t).2 τ.point) := by
      intro heq
      simp only [Prod.mk.injEq] at heq
      split at havTop
      · next h₁ =>
        exact evalML_ne (by rw [List.length_take, hvlen, hpow]; rfl) htopN h₁ havTop heq.1
      · next h₁ =>
        split at havTop
        · next h₂ =>
          exact evalML_ne (by rw [List.length_drop, hvlen, hpow]) htopD h₂ havTop heq.2
        · next h₂ => exact hwrong ⟨not_not.mp h₁, not_not.mp h₂⟩
    exact zkGkrOk_sound pad (hN.trans hD.symm) τ.layers τ.point _ _ out hne hlayers havLayers
      (by rw [hnum, hden])
  have hvals : τ.vals pad = (up^[τ.layers.length] t).1 ++ (up^[τ.layers.length] t).2 := by
    rw [← hright.1, ← hright.2, List.take_append_drop]
  -- so the top numerator is that of the right fractions at the line's challenge, hence at zero
  have himage := padEval_lineImage_of pad τ.direction (τ.direction + 64) topNumerator τ.sent τ.t
    τ.w _ ((padEval_lineValues pad _ _ _ _ _ _ _).trans hvals)
  rw [padEval_lineImage] at himage
  have hzero := line_sound havLine (htop.symm.trans himage)
  rw [lineImage_zero, topNumerator_eq (htopN.trans htopD.symm),
    numer_iterate_up τ.layers.length τ.point.length hN hD] at hzero
  exact hzero.symm

/-! ## The verifier's code -/

theorem sum_zip_left (g : Affine → EF) : ∀ (a : List EF) (forms : List Affine),
    ((List.zip a forms).map fun p => p.1 * g p.2).sum = Verifier.dotProduct a (forms.map g)
  | [], forms => by simp [dotProduct_nil_left]
  | _ :: _, [] => by simp [dotProduct_nil_right]
  | x :: a, f :: forms => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zip_left g a forms, List.map_cons,
      dotProduct_cons]

/-- The form of a table's extension at a point stands for the extension of the forms' values. -/
theorem padEval_atPoint (point : List EF) (forms : List Affine)
    (h : forms.length = 2 ^ point.length) :
    padEval pad (Affine.combine (List.zip (evalEq point) forms))
      = evalMultilinearByEvals (forms.map (padEval pad)) point := by
  rw [padEval_combine, sum_zip_left, dotProduct_evalEq _ _ (by simpa using h)]

theorem padEval_getD (forms : List Affine) (j : ℕ) :
    padEval pad (forms.getD j (Affine.const 0)) = (forms.map (padEval pad)).getD j 0 := by
  have := List.getD_map (f := padEval pad) (l := forms) (d := Affine.const 0) (n := j)
  rw [padEval_const] at this
  exact this.symm

variable {m : Type → Type} [Monad m] [MonadSupport m] (π : List F → m (List F)) (hπ : PermWF π)

include hπ in
/-- **The masked GKR verifier's code makes the masked GKR's checks.** If `verifyGkrQuotientZk`
returns, it read and drew a transcript `τ` and added checks to the ledger such that, on any pads,
the form it returns first stands for the top numerator, and, the checks added holding, the
checks of `τ` hold with the point returned and the values of the two forms returned. -/
theorem retZ_verifyGkrQuotientZk {nVars : ℕ} {l l' : Ledger} {s s' : State}
    {out : Affine × List EF × Affine × Affine}
    (h : RetZ (verifyGkrQuotientZk π nVars) l s out l' s') (hs : WF s) :
    WF s' ∧ ∃ (τ : ZkGkrTranscript) (rels : List Affine), l'.relations = l.relations ++ rels
      ∧ τ.point.length + τ.layers.length = max 5 nVars ∧ out.2.1.length = max 5 nVars
      ∧ ∀ pad : ℕ → EF, padEval pad out.1 = τ.top pad
        ∧ ((∀ r ∈ rels, padEval pad r = 0) →
          τ.Ok pad (out.2.1, padEval pad out.2.2.1, padEval pad out.2.2.2)) := by
  -- one layer, on the running point, the forms of the claims, and the ledger
  let Step : ℕ → (List EF × Affine × Affine) × Ledger → (List EF × Affine × Affine) × Ledger
      → Prop := fun k r r' =>
    r.1.1.length = k → r'.1.1.length = k + 1 ∧ ∃ (L : ZkGkrLayer) (rels : List Affine),
      r'.2.relations = r.2.relations ++ rels ∧ ∀ pad : ℕ → EF,
        (r'.1.1, padEval pad r'.1.2.1, padEval pad r'.1.2.2) = zkLayerNext pad L
          ∧ ((∀ x ∈ rels, padEval pad x = 0) →
            ZkLayerOk pad r.1.1 (padEval pad r.1.2.1) (padEval pad r.1.2.2) L)
  have hsteps : ∀ (n k : ℕ) (r r' : (List EF × Affine × Affine) × Ledger),
      IterOn Step (List.range' k n) r r' → r.1.1.length = k →
      ∃ (layers : List ZkGkrLayer) (rels : List Affine), layers.length = n
        ∧ r'.1.1.length = k + n ∧ r'.2.relations = r.2.relations ++ rels
        ∧ ∀ pad : ℕ → EF, (∀ x ∈ rels, padEval pad x = 0) →
          ZkGkrOk pad r.1.1 (padEval pad r.1.2.1) (padEval pad r.1.2.2) layers
            (r'.1.1, padEval pad r'.1.2.1, padEval pad r'.1.2.2) := by
    intro n
    induction n with
    | zero =>
      intro k r r' hiter hk
      cases hiter
      exact ⟨[], [], rfl, hk, by simp, fun pad _ => rfl⟩
    | succ n ih =>
      intro k r r' hiter hk
      rw [List.range'_succ] at hiter
      cases hiter with
      | cons hstep hrest =>
        obtain ⟨hk', L, rels₁, hrels₁, hL⟩ := hstep hk
        obtain ⟨layers, rels₂, hn, hlen, hrels₂, hlayers⟩ := ih _ _ _ hrest hk'
        refine ⟨L :: layers, rels₁ ++ rels₂, by simp [hn], by omega,
          by rw [hrels₂, hrels₁, List.append_assoc], fun pad hzero => ?_⟩
        have h1 := (hL pad).2 fun x hx => hzero x (List.mem_append_left _ hx)
        have h2 := hlayers pad fun x hx => hzero x (List.mem_append_right _ hx)
        refine ⟨h1, ?_⟩
        rw [← (hL pad).1]
        exact h2
  unfold verifyGkrQuotientZk at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', retZ_bind, retZ_lift, retZ_pure] at h
  obtain ⟨⟨forms, numerator⟩, l₁, s₁, hline, point, _, s₂, ⟨hpoint, rfl⟩, r, l₃, s₃, hloop, rfl,
    rfl, rfl⟩ := h
  obtain ⟨hs₁, hrel₁, sent, t, w, hsent, hw, hforms⟩ := retZ_line π hπ hline hs
  obtain ⟨hpointLen, hs₂⟩ := ret_sampleEFs π hπ hpoint hs₁
  obtain ⟨hs', hiter⟩ := retZ_forIn_list _ WF Step (fun k r lk sk r' lk' sk' hsk hbody => by
    simp only [retZ_bind, retZ_lift, retZ_pure, retZ_assertZero, ret_bind] at hbody
    obtain ⟨alpha, la, _, ⟨⟨_, sa, hdup, halpha⟩, hla⟩, ⟨scPoint, summand⟩, l₁, s₂, hsc,
      ⟨inner, constraint⟩, l₂, s₃, hln, beta, lb, _, ⟨hbeta, hlb⟩, _, _, _, ⟨rfl, rfl⟩, rfl, rfl,
      rfl⟩ := hbody
    subst hla hlb
    have hs₁ := ret_sampleEF π hπ halpha (ret_observe π hπ hdup)
    obtain ⟨hs₂, eps, value, last, rounds, hk0, heps, hrounds, -, hclaim, hout, hrel⟩ :=
      retZ_zkSumcheck π hπ hsc hs₁
    obtain ⟨hs₃, hrel₂, sent, t, w, hsent, hw, hforms⟩ := retZ_line π hπ hln hs₂
    simp only [Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    obtain rfl : inner = _ := congrArg Prod.fst hforms
    obtain rfl : constraint = _ := congrArg Prod.snd hforms
    refine ⟨ret_sampleEF π hπ hbeta hs₃, _, rfl, fun hk => ⟨by simp [hrounds],
      ⟨alpha, eps, value, rounds, sent, t, w, beta, la.next, l₁.next⟩, _,
      by simp only [hrel₂, hrel, List.append_assoc]; rfl,
      fun pad => ⟨?_, fun hzero => ?_⟩⟩⟩
    · -- the claims handed on
      simp only [zkLayerNext, ZkGkrLayer.plain, ZkGkrLayer.vals, padEval_combine, padEval_getD,
        padEval_lineValues, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        sumcheckPoint]
    · -- the layer's checks
      have hA := hzero _ (List.mem_cons_self)
      have hB := hzero _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [padEval_combine, padEval_maskSum pad la.next 3 hk0, padEval_const, padEval_unmask,
        padEval_lineImage, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hA hB
      refine ⟨heps, hrounds.trans hk.symm, hw, hsent, by simp [hclaim], ?_, ?_⟩
      · rw [hk]
        linear_combination hA
      · simp only [ZkGkrLayer.summand, layerCheck, hclaim, Option.getD_some, sumcheckPoint]
        linear_combination hB)
    _ _ _ _ _ _ _ hs₂ hloop
  obtain ⟨layers, rels, hlayers, hrlen, hrels, hok⟩ := hsteps _ _ _ _ hiter hpointLen
  obtain rfl : forms = _ := congrArg Prod.fst hforms
  obtain rfl : numerator = _ := congrArg Prod.snd hforms
  refine ⟨hs', ⟨sent, t, w, l.next, point, layers⟩, rels, by rw [hrels, hrel₁], ?_, ?_,
    fun pad => ⟨padEval_lineImage pad l.next (l.next + 64) topNumerator sent t w,
      fun hzero => ⟨hw, hsent, hpointLen, ?_⟩⟩⟩
  · simp only [hpointLen, hlayers, Std.Legacy.Range.size]
    omega
  · simp only [hrlen, Std.Legacy.Range.size]
    omega
  · have := hok pad hzero
    have hlen : ∀ fs : List Affine, fs.length = 32 → fs.length = 2 ^ point.length :=
      fun fs h => by rw [h, hpointLen]; rfl
    dsimp only at this ⊢
    rw [padEval_atPoint pad point _ (hlen _ (by simp [lineForms, hw])),
      padEval_atPoint pad point _ (hlen _ (by simp [lineForms, hw])), List.map_take,
      List.map_drop, padEval_lineValues] at this
    exact this

end ZkLeanVM
