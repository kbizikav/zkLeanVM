module

public import LeanVM.Sumcheck

@[expose] public section

/-!
# The GKR for a sum of fractions

`verifyGkrQuotient` (`LeanVMStatement/Verifier/Logup.lean`) checks that `2^n` fractions
`N[i] / D[i]` add up to a value it computes. Neighbouring fractions are added, layer by layer
(`up`), down to 32, which the proof gives in full; the verifier adds those, and reduces their
multilinear extensions at a random point, one layer at a time, to the extensions of `N` and `D`
at one point: by a sumcheck of

  `N_k(x) + α D_k(x) = Σ_y eq(x, y) (α D(y,0) D(y,1) + N(y,0) D(y,1) + N(y,1) D(y,0))`

(`N`, `D` the layer below), then a line through the two points `(y, 0)` and `(y, 1)`.

Here: the verifier's checks as a function of what it reads and draws (`gkrVerify`), the bad
challenges of each draw (`GkrTranscript.Avoids`; at most one for `α`, `β` and each coordinate of
the first point, at most three for a sumcheck challenge), and

* `gkr_sound`: if the checks pass, no challenge is bad, and the two claims handed on are the
  values of the extensions of `N` and `D`, then no `D[i]` is zero and the fractions add up to
  the value computed.
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier Polynomial

/-! ## Two affine functions agree at one point at most -/

/-- Where `a + x b` and `a' + x b'` agree, if the two functions differ. -/
def affineBad (a b a' b' : EF) : Finset EF := if b = b' then ∅ else {(a' - a) / (b - b')}

theorem card_affineBad_le (a b a' b' : EF) : (affineBad a b a' b').card ≤ 1 := by
  unfold affineBad
  split <;> simp

theorem affine_ne {a b a' b' x : EF} (h : (a, b) ≠ (a', b')) (hx : x ∉ affineBad a b a' b') :
    a + x * b ≠ a' + x * b' := by
  unfold affineBad at hx
  intro heq
  split at hx
  · next hb =>
    subst hb
    exact h (by rw [add_right_cancel heq])
  · next hb =>
    apply hx
    rw [Finset.mem_singleton, eq_div_iff (sub_ne_zero.mpr hb)]
    linear_combination heq

/-! ## A layer -/

/-- The numerators one layer up: `n₁/d₁ + n₂/d₂ = (n₁ d₂ + n₂ d₁) / (d₁ d₂)`. -/
def upNum : List EF → List EF → List EF
  | n₁ :: n₂ :: ns, d₁ :: d₂ :: ds => (n₁ * d₂ + n₂ * d₁) :: upNum ns ds
  | _, _ => []

/-- The denominators one layer up. -/
def upDen : List EF → List EF
  | d₁ :: d₂ :: ds => d₁ * d₂ :: upDen ds
  | _ => []

/-- The tables one layer up. -/
def up (t : List EF × List EF) : List EF × List EF := (upNum t.1 t.2, upDen t.2)

theorem upDen_eq : ∀ D : List EF,
    upDen D = List.zipWith (· * ·) (foldPairs 0 D) (foldPairs 1 D)
  | [] => rfl
  | [_] => by simp [upDen, foldPairs]
  | d₁ :: d₂ :: ds => by
    simp only [upDen, foldPairs, List.zipWith_cons_cons, ← upDen_eq ds, List.cons.injEq, and_true]
    ring

theorem upNum_eq : ∀ N D : List EF,
    upNum N D = List.zipWith (fun a b => 1 * a + 1 * b)
      (List.zipWith (· * ·) (foldPairs 0 N) (foldPairs 1 D))
      (List.zipWith (· * ·) (foldPairs 1 N) (foldPairs 0 D))
  | [], _ => by simp [upNum, foldPairs]
  | [_], [] => by simp [upNum, foldPairs]
  | [_], [_] => by simp [upNum, foldPairs]
  | [_], _ :: _ :: _ => by simp [upNum, foldPairs]
  | _ :: _ :: _, [] => by simp [upNum, foldPairs]
  | _ :: _ :: _, [_] => by simp [upNum, foldPairs]
  | n₁ :: n₂ :: ns, d₁ :: d₂ :: ds => by
    simp only [upNum, foldPairs, List.zipWith_cons_cons, ← upNum_eq ns ds, List.cons.injEq,
      and_true]
    ring

theorem length_upDen (D : List EF) : (upDen D).length = D.length / 2 := by
  simp [upDen_eq, length_foldPairs]

theorem length_upNum {N D : List EF} (h : N.length = D.length) :
    (upNum N D).length = N.length / 2 := by
  simp [upNum_eq, length_foldPairs, h]

theorem evalML_snoc_affine (T s : List EF) (b : EF) :
    evalMultilinearByEvals T (s ++ [b])
      = (1 - b) * evalMultilinearByEvals T (s ++ [0]) + b * evalMultilinearByEvals T (s ++ [1]) := by
  rw [evalML_snoc, evalML_snoc, evalML_snoc, evalML_foldPairs]

/-- On the cube, the denominators one layer up are the products of the two below. -/
theorem evalML_upDen {y : List EF} (hy : IsBool y) (D : List EF) :
    evalMultilinearByEvals (upDen D) y
      = evalMultilinearByEvals D (y ++ [0]) * evalMultilinearByEvals D (y ++ [1]) := by
  rw [upDen_eq, evalML_mul hy, evalML_snoc, evalML_snoc]

/-- On the cube, the numerators one layer up are those of the sum of the two fractions below. -/
theorem evalML_upNum {y : List EF} (hy : IsBool y) {N D : List EF} (h : N.length = D.length) :
    evalMultilinearByEvals (upNum N D) y
      = evalMultilinearByEvals N (y ++ [0]) * evalMultilinearByEvals D (y ++ [1])
        + evalMultilinearByEvals N (y ++ [1]) * evalMultilinearByEvals D (y ++ [0]) := by
  rw [upNum_eq, evalML_zipWith 1 1 y _ _ (by simp [length_foldPairs, h]), evalML_mul hy,
    evalML_mul hy, evalML_snoc, evalML_snoc, evalML_snoc, evalML_snoc]
  ring

/-- The summand of a layer's sumcheck, `N` and `D` the tables of the layer below. -/
def layerSummand (N D point : List EF) (alpha : EF) (y : List EF) : EF :=
  eqPoly point y
    * (alpha * evalMultilinearByEvals D (y ++ [0]) * evalMultilinearByEvals D (y ++ [1])
      + evalMultilinearByEvals N (y ++ [0]) * evalMultilinearByEvals D (y ++ [1])
      + evalMultilinearByEvals N (y ++ [1]) * evalMultilinearByEvals D (y ++ [0]))

theorem degLE_layerSummand (N D point : List EF) (alpha : EF) :
    DegLE 3 (layerSummand N D point alpha) :=
  (degLE_eqPoly point).mul
    ((((DegLE.const_mul alpha ((degLE_evalML D).append [0])).mul ((degLE_evalML D).append [1])).add
      (((degLE_evalML N).append [0]).mul ((degLE_evalML D).append [1]))).add
      (((degLE_evalML N).append [1]).mul ((degLE_evalML D).append [0])))

/-- **The layer identity**: the sum of the summand is the batched claim one layer up. -/
theorem cubeSum_layerSummand {N D : List EF} (h : N.length = D.length) (point : List EF)
    (alpha : EF) :
    cubeSum point.length (layerSummand N D point alpha)
      = evalMultilinearByEvals (upNum N D) point
        + alpha * evalMultilinearByEvals (upDen D) point := by
  rw [evalML_eq_cubeSum point (upNum N D), evalML_eq_cubeSum point (upDen D), ← cubeSum_mul_left,
    ← cubeSum_add]
  apply cubeSum_congr
  intro y hy _
  rw [evalML_upNum hy h, evalML_upDen hy, layerSummand]
  ring

/-- What one layer reads and draws: the batching challenge, the sumcheck's polynomials and
challenges, the four evaluations, the line's challenge. -/
structure GkrLayer where
  alpha : EF
  rounds : List (List EF × EF)
  nl : EF
  nr : EF
  dl : EF
  dr : EF
  beta : EF

/-- One layer of the verifier's checks, from the claims `claimNum` and `claimDen` at `point`:
the next point and the claims there. -/
def gkrLayerClaims (point : List EF) (claimNum claimDen : EF) (L : GkrLayer) :
    Option (List EF × EF × EF) :=
  if L.rounds.length = point.length then
    match sumcheckClaim (claimNum + L.alpha * claimDen) L.rounds with
    | none => none
    | some value =>
      if value = eqPoly point (sumcheckPoint L.rounds)
          * (L.alpha * L.dl * L.dr + L.nl * L.dr + L.nr * L.dl) then
        some (sumcheckPoint L.rounds ++ [L.beta], (1 - L.beta) * L.nl + L.beta * L.nr,
          (1 - L.beta) * L.dl + L.beta * L.dr)
      else none
  else none

/-- The bad challenges of a layer's line: where the line through the evaluations read meets the
line through the right ones, if the two differ. -/
def gkrBetaBad (N D : List EF) (L : GkrLayer) : Finset EF :=
  let s := sumcheckPoint L.rounds
  if (L.nl, L.nr) ≠ (evalMultilinearByEvals N (s ++ [0]), evalMultilinearByEvals N (s ++ [1])) then
    affineBad L.nl (L.nr - L.nl) (evalMultilinearByEvals N (s ++ [0]))
      (evalMultilinearByEvals N (s ++ [1]) - evalMultilinearByEvals N (s ++ [0]))
  else
    affineBad L.dl (L.dr - L.dl) (evalMultilinearByEvals D (s ++ [0]))
      (evalMultilinearByEvals D (s ++ [1]) - evalMultilinearByEvals D (s ++ [0]))

theorem card_gkrBetaBad_le (N D : List EF) (L : GkrLayer) : (gkrBetaBad N D L).card ≤ 1 := by
  unfold gkrBetaBad
  dsimp only
  split <;> exact card_affineBad_le _ _ _ _

/-- No challenge of the layer is bad, `N` and `D` the tables of the layer below. -/
def GkrLayerAvoids (N D point : List EF) (claimNum claimDen : EF) (L : GkrLayer) : Prop :=
  L.alpha ∉ affineBad claimNum claimDen (evalMultilinearByEvals (upNum N D) point)
      (evalMultilinearByEvals (upDen D) point)
    ∧ SumcheckAvoids 3 (layerSummand N D point L.alpha) [] L.rounds
    ∧ L.beta ∉ gkrBetaBad N D L

/-- **One layer is sound.** Wrong claims one layer up yield wrong claims on the layer below,
unless a challenge is bad. -/
theorem gkr_layer_sound {N D point : List EF} (h : N.length = D.length) {claimNum claimDen : EF}
    {L : GkrLayer} {point' : List EF} {num' den' : EF}
    (hne : (claimNum, claimDen)
      ≠ (evalMultilinearByEvals (upNum N D) point, evalMultilinearByEvals (upDen D) point))
    (hclaims : gkrLayerClaims point claimNum claimDen L = some (point', num', den'))
    (hav : GkrLayerAvoids N D point claimNum claimDen L) :
    (num', den') ≠ (evalMultilinearByEvals N point', evalMultilinearByEvals D point') := by
  obtain ⟨hα, hsc, hβ⟩ := hav
  unfold gkrLayerClaims at hclaims
  split at hclaims
  case isFalse => simp at hclaims
  next hlen =>
  split at hclaims
  case h_1 => simp at hclaims
  next value hvalue =>
  split at hclaims
  case isFalse => simp at hclaims
  next hfinal =>
  simp only [Option.some.injEq, Prod.mk.injEq] at hclaims
  obtain ⟨rfl, rfl, rfl⟩ := hclaims
  -- the batched claim is wrong, so the sumcheck's last claim is
  have hbatch := affine_ne hne hα
  rw [← cubeSum_layerSummand h point L.alpha, ← hlen] at hbatch
  have hvalue' := sumcheck_sound (degLE_layerSummand N D point L.alpha) L.rounds [] _ value
    (by simpa using hbatch) hvalue hsc
  rw [List.append_nil] at hvalue'
  -- so one of the four evaluations read is wrong
  have hfour : ¬ ((L.nl, L.nr) = (evalMultilinearByEvals N (sumcheckPoint L.rounds ++ [0]),
        evalMultilinearByEvals N (sumcheckPoint L.rounds ++ [1]))
      ∧ (L.dl, L.dr) = (evalMultilinearByEvals D (sumcheckPoint L.rounds ++ [0]),
        evalMultilinearByEvals D (sumcheckPoint L.rounds ++ [1]))) := by
    rintro ⟨hn, hd⟩
    simp only [Prod.mk.injEq] at hn hd
    apply hvalue'
    rw [hfinal, layerSummand, ← hn.1, ← hn.2, ← hd.1, ← hd.2]
  -- and the line through them misses the right one at `beta`
  rw [evalML_snoc_affine N, evalML_snoc_affine D]
  unfold gkrBetaBad at hβ
  dsimp only at hβ
  intro heq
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

/-! ## The layers -/

theorem length_up {t : List EF × List EF} (h : t.1.length = t.2.length) :
    (up t).1.length = (up t).2.length := by
  simp [up, length_upNum h, length_upDen, h]

theorem length_iterate_up_eq (m : ℕ) {t : List EF × List EF} (h : t.1.length = t.2.length) :
    (up^[m] t).1.length = (up^[m] t).2.length := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply']; exact length_up ih

theorem length_iterate_up (m k : ℕ) : ∀ {t : List EF × List EF}, t.1.length = 2 ^ (k + m) →
    t.2.length = 2 ^ (k + m) → (up^[m] t).1.length = 2 ^ k ∧ (up^[m] t).2.length = 2 ^ k := by
  induction m with
  | zero => intro t h₁ h₂; exact ⟨h₁, h₂⟩
  | succ m ih =>
    intro t h₁ h₂
    rw [Function.iterate_succ_apply]
    have hpow : 2 ^ (k + (m + 1)) = 2 * 2 ^ (k + m) := by rw [← add_assoc, pow_succ, mul_comm]
    rw [hpow] at h₁ h₂
    refine ih ?_ ?_
    · rw [up, length_upNum (h₁.trans h₂.symm)]; omega
    · rw [up, length_upDen]; omega

/-- The verifier's checks over the layers, top to bottom: the last point and the claims there. -/
def gkrClaims (point : List EF) (claimNum claimDen : EF) :
    List GkrLayer → Option (List EF × EF × EF)
  | [] => some (point, claimNum, claimDen)
  | L :: rest =>
    match gkrLayerClaims point claimNum claimDen L with
    | none => none
    | some (p, n, d) => gkrClaims p n d rest

/-- No challenge of any layer is bad, `t` the tables of the bottom layer. -/
def GkrAvoids (t : List EF × List EF) :
    (point : List EF) → (claimNum claimDen : EF) → List GkrLayer → Prop
  | _, _, _, [] => True
  | point, claimNum, claimDen, L :: rest =>
    GkrLayerAvoids (up^[rest.length] t).1 (up^[rest.length] t).2 point claimNum claimDen L
      ∧ ∀ p n d, gkrLayerClaims point claimNum claimDen L = some (p, n, d) →
        GkrAvoids t p n d rest

/-- **The layers are sound.** Wrong claims on the top layer yield wrong claims on the bottom
one, unless a challenge is bad. -/
theorem gkrClaims_sound {t : List EF × List EF} (ht : t.1.length = t.2.length) :
    ∀ (layers : List GkrLayer) (point : List EF) (claimNum claimDen : EF) (point' : List EF)
      (num' den' : EF),
      (claimNum, claimDen) ≠ (evalMultilinearByEvals (up^[layers.length] t).1 point,
        evalMultilinearByEvals (up^[layers.length] t).2 point) →
      gkrClaims point claimNum claimDen layers = some (point', num', den') →
      GkrAvoids t point claimNum claimDen layers →
      (num', den') ≠ (evalMultilinearByEvals t.1 point', evalMultilinearByEvals t.2 point')
  | [], point, claimNum, claimDen, point', num', den', hne, hclaims, _ => by
    simp only [gkrClaims, Option.some.injEq, Prod.mk.injEq] at hclaims
    obtain ⟨rfl, rfl, rfl⟩ := hclaims
    exact hne
  | L :: rest, point, claimNum, claimDen, point', num', den', hne, hclaims, hav => by
    simp only [gkrClaims] at hclaims
    split at hclaims
    · simp at hclaims
    · next p n d hlayer =>
      rw [List.length_cons, Function.iterate_succ_apply'] at hne
      have hstep := gkr_layer_sound (length_iterate_up_eq rest.length ht) hne hlayer hav.1
      exact gkrClaims_sound ht rest p n d point' num' den' hstep hclaims (hav.2 p n d hlayer)

/-! ## The sum of the fractions -/

/-- The sum of the fractions `nums[i] / dens[i]`, as the verifier computes it. -/
def fracSum (nums dens : List EF) : EF :=
  Verifier.sum (List.zipWith (fun n d => n * d.inv) nums dens)

theorem fracSum_cons (n d : EF) (nums dens : List EF) :
    fracSum (n :: nums) (d :: dens) = n * d⁻¹ + fracSum nums dens := by
  simp [fracSum, sum_eq, EF_inv_eq]

/-- Adding neighbouring fractions keeps the sum, and a zero denominator below gives one above. -/
theorem fracSum_up : ∀ N D : List EF, N.length = D.length → D.length % 2 = 0 →
    (∀ d ∈ upDen D, d ≠ 0) → (∀ d ∈ D, d ≠ 0) ∧ fracSum (upNum N D) (upDen D) = fracSum N D
  | [], [], _, _, _ => by simp [upNum, upDen]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | [_], [_], _, h, _ => by simp at h
  | [_], _ :: _ :: _, h, _, _ => by simp at h
  | _ :: _ :: _, [_], h, _, _ => by simp at h
  | n₁ :: n₂ :: ns, d₁ :: d₂ :: ds, hlen, heven, hden => by
    simp only [upDen, List.mem_cons, forall_eq_or_imp] at hden
    obtain ⟨hd, hrest⟩ := hden
    obtain ⟨hd₁, hd₂⟩ := mul_ne_zero_iff.mp hd
    obtain ⟨ih₁, ih₂⟩ := fracSum_up ns ds (by simpa using hlen)
      (by simp only [List.length_cons] at heven; omega) hrest
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hd₁, hd₂, ih₁⟩
    · rw [upNum, upDen, fracSum_cons, fracSum_cons, fracSum_cons, ih₂]
      field_simp
      ring

theorem fracSum_iterate_up (m k : ℕ) : ∀ {t : List EF × List EF}, t.1.length = 2 ^ (k + m) →
    t.2.length = 2 ^ (k + m) → (∀ d ∈ (up^[m] t).2, d ≠ 0) →
    (∀ d ∈ t.2, d ≠ 0) ∧ fracSum (up^[m] t).1 (up^[m] t).2 = fracSum t.1 t.2 := by
  induction m with
  | zero => intro t _ _ h; exact ⟨h, rfl⟩
  | succ m ih =>
    intro t h₁ h₂ hden
    rw [Function.iterate_succ_apply] at hden ⊢
    have hpow : 2 ^ (k + (m + 1)) = 2 * 2 ^ (k + m) := by rw [← add_assoc, pow_succ, mul_comm]
    rw [hpow] at h₁ h₂
    obtain ⟨ihden, ihsum⟩ := ih (t := up t)
      (by rw [up, length_upNum (h₁.trans h₂.symm)]; omega) (by rw [up, length_upDen]; omega) hden
    obtain ⟨hden', hsum'⟩ := fracSum_up t.1 t.2 (h₁.trans h₂.symm) (by omega) ihden
    exact ⟨hden', ihsum.trans hsum'⟩

/-! ## The protocol -/

/-- What the GKR verifier reads and draws: the top layer's fractions, the point they are
evaluated at, and the layers. -/
structure GkrTranscript where
  nums : List EF
  dens : List EF
  point : List EF
  layers : List GkrLayer

/-- **The GKR verifier's checks** (`verifyGkrQuotient`): the sum of the top layer's fractions,
none with a zero denominator, the last point and the claims of the numerators' and denominators'
extensions there. -/
def gkrVerify (τ : GkrTranscript) : Option (EF × List EF × EF × EF) :=
  if τ.nums.length = 2 ^ τ.point.length ∧ τ.dens.length = 2 ^ τ.point.length
      ∧ ∀ d ∈ τ.dens, d ≠ 0 then
    match gkrClaims τ.point (evalMultilinearByEvals τ.nums τ.point)
        (evalMultilinearByEvals τ.dens τ.point) τ.layers with
    | none => none
    | some (p, n, d) => some (fracSum τ.nums τ.dens, p, n, d)
  else none

theorem length_gkrLayerClaims {point : List EF} {claimNum claimDen : EF} {L : GkrLayer}
    {out : List EF × EF × EF} (h : gkrLayerClaims point claimNum claimDen L = some out) :
    out.1.length = point.length + 1 := by
  unfold gkrLayerClaims at h
  split at h
  case isFalse => simp at h
  next hlen =>
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h
        rw [← h]
        simp [sumcheckPoint, hlen]
      · simp at h

theorem length_gkrClaims : ∀ (layers : List GkrLayer) {point : List EF} {claimNum claimDen : EF}
    {out : List EF × EF × EF}, gkrClaims point claimNum claimDen layers = some out →
    out.1.length = point.length + layers.length
  | [], point, claimNum, claimDen, out, h => by
    simp only [gkrClaims, Option.some.injEq] at h
    rw [← h]
    rfl
  | L :: rest, point, claimNum, claimDen, out, h => by
    unfold gkrClaims at h
    split at h
    · simp at h
    · next p n d hL =>
      rw [length_gkrClaims rest h, length_gkrLayerClaims hL, List.length_cons]
      ring

/-- The point the GKR hands on has a coordinate for each variable of the fractions' table. -/
theorem length_gkrVerify {τ : GkrTranscript} {quotient : EF} {point : List EF}
    {claimNum claimDen : EF} (h : gkrVerify τ = some (quotient, point, claimNum, claimDen)) :
    point.length = τ.point.length + τ.layers.length := by
  unfold gkrVerify at h
  split at h
  case isFalse => simp at h
  next =>
    split at h
    · simp at h
    · next p n d hclaims =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, _, _⟩ := h
      exact length_gkrClaims τ.layers hclaims

/-- No challenge is bad, `t` the fractions' numerators and denominators: no coordinate of the
first point hides a wrong top layer, and no layer's challenge is bad. -/
def GkrTranscript.Avoids (t : List EF × List EF) (τ : GkrTranscript) : Prop :=
  (if τ.nums ≠ (up^[τ.layers.length] t).1 then
      MleAvoids τ.nums (up^[τ.layers.length] t).1 τ.point
    else if τ.dens ≠ (up^[τ.layers.length] t).2 then
      MleAvoids τ.dens (up^[τ.layers.length] t).2 τ.point
    else True)
    ∧ GkrAvoids t τ.point (evalMultilinearByEvals τ.nums τ.point)
      (evalMultilinearByEvals τ.dens τ.point) τ.layers

/-- **The GKR for a sum of fractions is sound.** If the checks pass, no challenge is bad, and
the two claims handed on are the values at the last point of the extensions of the numerators
`t.1` and the denominators `t.2`, then no denominator is zero and the fractions add up to the
value the verifier computed. -/
theorem gkr_sound {t : List EF × List EF} {τ : GkrTranscript}
    (hN : t.1.length = 2 ^ (τ.point.length + τ.layers.length))
    (hD : t.2.length = 2 ^ (τ.point.length + τ.layers.length))
    {quotient : EF} {point : List EF} {claimNum claimDen : EF}
    (hverify : gkrVerify τ = some (quotient, point, claimNum, claimDen))
    (hav : τ.Avoids t)
    (hnum : claimNum = evalMultilinearByEvals t.1 point)
    (hden : claimDen = evalMultilinearByEvals t.2 point) :
    (∀ d ∈ t.2, d ≠ 0) ∧ fracSum t.1 t.2 = quotient := by
  unfold gkrVerify at hverify
  split at hverify
  case isFalse => simp at hverify
  next hshape =>
  obtain ⟨hnums, hdens, hnonzero⟩ := hshape
  split at hverify
  case h_1 => simp at hverify
  next p n d hclaims =>
  simp only [Option.some.injEq, Prod.mk.injEq] at hverify
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hverify
  obtain ⟨htopN, htopD⟩ := length_iterate_up τ.layers.length τ.point.length hN hD
  obtain ⟨havTop, havLayers⟩ := hav
  -- the top layer read is the right one: otherwise the claims handed on would be wrong
  have htop : τ.nums = (up^[τ.layers.length] t).1 ∧ τ.dens = (up^[τ.layers.length] t).2 := by
    by_contra hwrong
    have hne : (evalMultilinearByEvals τ.nums τ.point, evalMultilinearByEvals τ.dens τ.point)
        ≠ (evalMultilinearByEvals (up^[τ.layers.length] t).1 τ.point,
          evalMultilinearByEvals (up^[τ.layers.length] t).2 τ.point) := by
      intro heq
      simp only [Prod.mk.injEq] at heq
      split at havTop
      · next h₁ => exact evalML_ne hnums htopN h₁ havTop heq.1
      · next h₁ =>
        split at havTop
        · next h₂ => exact evalML_ne hdens htopD h₂ havTop heq.2
        · next h₂ => exact hwrong ⟨not_not.mp h₁, not_not.mp h₂⟩
    exact gkrClaims_sound (hN.trans hD.symm) τ.layers τ.point _ _ p n d hne hclaims havLayers
      (by rw [hnum, hden])
  rw [htop.1, htop.2]
  have hsum := fracSum_iterate_up τ.layers.length τ.point.length hN hD (htop.2 ▸ hnonzero)
  exact ⟨hsum.1, hsum.2.symm⟩

end LeanVM
