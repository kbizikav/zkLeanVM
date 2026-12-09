module

public import ZkLeanVM.Fs.Cand

@[expose] public section

/-!
# What the challenges of a masked proof have kept

The invariants of `Kept.lean`, for the masked GKR: between two layers (`GkrKeptZ`), within a
layer's masked sumcheck (`LayerKeptZ`), and after the challenge of a layer's line (`LineKeptZ`).
The pads are a function `pad`, fixed before the first challenge. Each challenge breaks an
invariant for few values, and at the end the invariants are the masked transcript's `Avoids`.
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup

section GkrKeptZ

variable (pad : ℕ → EF) (t : List EF × List EF) (fs : List (List EF → EF)) (m : ℕ)

/-- The point and the claims the masked layers read so far hand on. -/
def zkState (τ : ZkGkrTranscript) : List EF × EF × EF :=
  match τ.layers.getLast? with
  | some L => zkLayerNext pad L
  | none => (τ.point, evalMultilinearByEvals ((τ.vals pad).take 32) τ.point,
      evalMultilinearByEvals ((τ.vals pad).drop 32) τ.point)

theorem zkState_snoc (τ : ZkGkrTranscript) (L : ZkGkrLayer) :
    zkState pad { τ with layers := τ.layers ++ [L] } = zkLayerNext pad L := by
  simp [zkState]

/-- The layers' checks hand on what the last layer does. -/
theorem zkGkrOk_last : ∀ (layers : List ZkGkrLayer) {point : List EF} {cn cd : EF}
    {out : List EF × EF × EF}, ZkGkrOk pad point cn cd layers out →
    out = match layers.getLast? with
      | some L => zkLayerNext pad L
      | none => (point, cn, cd)
  | [], _, _, _, _, h => h
  | [_], _, _, _, _, h => h.2
  | _ :: L' :: rest, _, _, _, _, h => by
    rw [List.getLast?_cons_cons]
    exact zkGkrOk_last (L' :: rest) h.2

theorem zkState_of_ok {τ : ZkGkrTranscript} {out : List EF × EF × EF} (h : τ.Ok pad out) :
    out = zkState pad τ :=
  zkGkrOk_last pad τ.layers h.2.2.2

/-- No challenge of the layers so far is bad. -/
def LayersKeptZ (τ : ZkGkrTranscript) : Prop :=
  ∀ rest, τ.layers.length + rest.length = m →
    ZkGkrAvoids pad t (zkState pad τ).1 (zkState pad τ).2.1 (zkState pad τ).2.2 rest →
    ZkGkrAvoids pad t τ.point (evalMultilinearByEvals ((τ.vals pad).take 32) τ.point)
      (evalMultilinearByEvals ((τ.vals pad).drop 32) τ.point) (τ.layers ++ rest)

/-- **No challenge of the masked GKR so far is bad**, between two layers: for the fractions `t`,
and, after the last layer, for each of the functions `fs` of the point it hands on. -/
def GkrKeptZ (τ : ZkGkrTranscript) : Prop :=
  τ.point.length = 5
    ∧ ((τ.vals pad).take 32 ≠ (up^[m] t).1 →
      MleAvoids ((τ.vals pad).take 32) (up^[m] t).1 τ.point)
    ∧ ((τ.vals pad).take 32 = (up^[m] t).1 → (τ.vals pad).drop 32 ≠ (up^[m] t).2 →
      MleAvoids ((τ.vals pad).drop 32) (up^[m] t).2 τ.point)
    ∧ τ.t ∉ lineBad (lineImage pad τ.direction (τ.direction + 64) topNumerator τ.sent
      ((up^[m] t).1 ++ (up^[m] t).2)) 0
    ∧ (zkState pad τ).1.length = 5 + τ.layers.length
    ∧ LayersKeptZ pad t m τ
    ∧ (τ.layers.length = m → ∀ f ∈ fs, DrawAvoids f (zkState pad τ).1 [] (drawOrder (m + 5)))

/-- **No challenge of the masked GKR so far is bad**, within a layer: after its first challenge
`alpha` and the rounds `pre` of its masked sumcheck, of challenge `eps` and mask from `first`. -/
def LayerKeptZ (τ : ZkGkrTranscript) (alpha eps : EF) (first : ℕ) (pre : List (List EF × EF)) :
    Prop :=
  GkrKeptZ pad t fs m τ
    ∧ alpha ∉ affineBad (zkState pad τ).2.1 (zkState pad τ).2.2
        (evalMultilinearByEvals (upNum (up^[m - τ.layers.length - 1] t).1
          (up^[m - τ.layers.length - 1] t).2) (zkState pad τ).1)
        (evalMultilinearByEvals (upDen (up^[m - τ.layers.length - 1] t).2) (zkState pad τ).1)
    ∧ SumcheckKept 3 (fun x => eps * layerSummand (up^[m - τ.layers.length - 1] t).1
          (up^[m - τ.layers.length - 1] t).2 (zkState pad τ).1 alpha x
        + maskFn pad first 3 x.reverse) (zkState pad τ).1.length pre
    ∧ (τ.layers.length + 1 = m → pre.length ≤ m + 4 → ∀ f ∈ fs,
        DrawKept f (drawOrder (m + 5)) (zOf (m + 4) pre) (drawnOf (m + 4) pre.length)
          (orderOf (m + 4) pre.length))

/-- **No challenge of the masked GKR so far is bad**, after the challenge `tt` of a layer's
line, of pads from `direction` and coefficients `sent`. -/
def LineKeptZ (τ : ZkGkrTranscript) (alpha eps value : EF) (first direction : ℕ)
    (rounds : List (List EF × EF)) (sent : List EF) (tt : EF) : Prop :=
  LayerKeptZ pad t fs m τ alpha eps first rounds
    ∧ rounds.length = (zkState pad τ).1.length
    ∧ tt ∉ lineBad (fun T => eqPoly (zkState pad τ).1 (sumcheckPoint rounds)
        * lineImage pad direction (direction + 4) (layerCheck alpha) sent
          (trueFour (up^[m - τ.layers.length - 1] t).1 (up^[m - τ.layers.length - 1] t).2
            (sumcheckPoint rounds)) T)
      (eps⁻¹ * ((sumcheckClaim value rounds).getD 0 - maskFn pad first 3 (rounds.map (·.2))))

variable {pad t fs m}

/-- The top line's challenge is bad for few values. -/
theorem topLine_step (direction : ℕ) {sent : List EF} (hsent : sent.length = 32)
    (ht₁ : t.1.length = 2 ^ (5 + m)) (ht₂ : t.2.length = 2 ^ (5 + m)) :
    ∃ S : Finset EF, S.card ≤ 32 ∧ ∀ tt ∉ S,
      tt ∉ lineBad (lineImage pad direction (direction + 64) topNumerator sent
        ((up^[m] t).1 ++ (up^[m] t).2)) 0 := by
  obtain ⟨hT₁, hT₂⟩ := length_iterate_up m 5 ht₁ ht₂
  have hv : ((up^[m] t).1 ++ (up^[m] t).2).length = 64 := by
    rw [List.length_append, hT₁, hT₂]
    rfl
  exact ⟨_, card_lineBad_le _ (polyDeg_lineImage pad direction (direction + 64) topNumerator sent
    _ (polyDeg_topNumerator (polyVec_line ((up^[m] t).1 ++ (up^[m] t).2).zipIdx (·.1)
      fun x => pad (direction + x.2)) fun c => by simp [hv]) hsent.le), fun _ h => h⟩

theorem gkrKeptZ_start (hm : 0 < m) {sent w point : List EF} {tt : EF} {direction : ℕ}
    (hl : point.length = 5)
    (hline : tt ∉ lineBad (lineImage pad direction (direction + 64) topNumerator sent
      ((up^[m] t).1 ++ (up^[m] t).2)) 0)
    (h : TopKept t m ((w.zipIdx.map fun x => x.1 - tt * pad (direction + x.2)).take 32)
      ((w.zipIdx.map fun x => x.1 - tt * pad (direction + x.2)).drop 32) point) :
    GkrKeptZ pad t fs m ⟨sent, tt, w, direction, point, []⟩ :=
  ⟨hl, fun hn => mleKept_done (h.2.2.1 hn), fun he hd => mleKept_done (h.2.2.2 he hd), hline, hl,
    fun _ _ H => H, fun h0 => absurd h0 (by
      simp only [List.length_nil]
      omega)⟩

theorem layerKeptZ_start {τ : ZkGkrTranscript} (h : GkrKeptZ pad t fs m τ) :
    ∃ S : Finset EF, S.card ≤ 1 ∧ ∀ alpha ∉ S, ∀ eps first, LayerKeptZ pad t fs m τ alpha eps first [] :=
  ⟨_, card_affineBad_le _ _ _ _, fun _ hα _ _ => ⟨h, hα, sumcheckKept_nil _ _ _,
    fun _ _ f _ => drawKept_nil f _ _⟩⟩

theorem layerKeptZ_round (hf : ∀ f ∈ fs, ∀ pre suf : List EF, ∃ a b : EF, ∀ c,
    f (pre ++ c :: suf) = a + b * c) {τ : ZkGkrTranscript} {alpha eps : EF} {first : ℕ}
    {pre : List (List EF × EF)} {coeffs : List EF} (h : LayerKeptZ pad t fs m τ alpha eps first pre)
    (hcoeffs : coeffs.length = 4) :
    ∃ S : Finset EF, S.card ≤ 3 + fs.length ∧
      ∀ c ∉ S, LayerKeptZ pad t fs m τ alpha eps first (pre ++ [(coeffs, c)]) := by
  obtain ⟨S, hS, hP⟩ := exists_bad_and
    (P := fun c => c ∉ sumcheckBad 3 (fun x => eps * layerSummand (up^[m - τ.layers.length - 1] t).1
        (up^[m - τ.layers.length - 1] t).2 (zkState pad τ).1 alpha x
      + maskFn pad first 3 x.reverse) ((zkState pad τ).1.length - pre.length - 1)
      (sumcheckPoint pre) coeffs) (b₁ := 3)
    ⟨_, card_sumcheckBad_le _ _ _ (by rw [hcoeffs]), fun _ h => h⟩
    (exists_bad_imp (H := τ.layers.length + 1 = m ∧ pre.length < m + 4) fun hH =>
      exists_bad_all fs 1 (fun f c => c ∉ drawBad f (zOf (m + 4) pre)
        (drawnOf (m + 4) pre.length) (m + 4 - pre.length - 1)) fun f hf' =>
        ⟨_, card_drawBad_le (hf f hf') _ (by rw [length_zOf hH.2.le]; omega)
          (not_mem_drawnOf hH.2), fun _ h => h⟩)
  refine ⟨S, by omega, fun c hc => ⟨h.1, h.2.1, sumcheckKept_snoc h.2.2.1 (hP c hc).1,
    fun hj hl f hf' => ?_⟩⟩
  rw [List.length_append, List.length_singleton] at hl ⊢
  exact drawKept_round (by omega) coeffs (h.2.2.2 hj (by omega) f hf')
    ((hP c hc).2 ⟨hj, by omega⟩ f hf')

theorem lineKeptZ_start {τ : ZkGkrTranscript} {alpha eps : EF} {first : ℕ}
    {rounds : List (List EF × EF)} (h : LayerKeptZ pad t fs m τ alpha eps first rounds)
    (hr : rounds.length = τ.point.length + τ.layers.length) (value : EF) (direction : ℕ)
    {sent : List EF} (hsent : sent.length = 2) :
    ∃ S : Finset EF, S.card ≤ 2 ∧
      ∀ tt ∉ S, LineKeptZ pad t fs m τ alpha eps value first direction rounds sent tt := by
  refine ⟨_, card_lineBad_le _ ?_, fun tt htt => ⟨h, by rw [hr, h.1.2.2.2.2.1, h.1.1], htt⟩⟩
  have := (PolyDeg.const (eqPoly (zkState pad τ).1 (sumcheckPoint rounds))).mul
    (polyDeg_lineImage pad direction (direction + 4) (layerCheck alpha) sent
      (trueFour (up^[m - τ.layers.length - 1] t).1 (up^[m - τ.layers.length - 1] t).2
        (sumcheckPoint rounds))
      (polyDeg_layerCheck alpha (polyVec_line (trueFour (up^[m - τ.layers.length - 1] t).1
        (up^[m - τ.layers.length - 1] t).2 (sumcheckPoint rounds)).zipIdx (·.1)
        fun x => pad (direction + x.2))) hsent.le)
  rwa [Nat.zero_add] at this

theorem gkrKeptZ_layer (hf : ∀ f ∈ fs, ∀ pre suf : List EF, ∃ a b : EF, ∀ c,
    f (pre ++ c :: suf) = a + b * c) {τ : ZkGkrTranscript} {alpha eps value : EF}
    {first direction : ℕ} {rounds : List (List EF × EF)} {sent : List EF} {tt : EF}
    (w : List EF)
    (h : LineKeptZ pad t fs m τ alpha eps value first direction rounds sent tt) :
    ∃ S : Finset EF, S.card ≤ 1 + fs.length ∧ ∀ beta ∉ S,
      GkrKeptZ pad t fs m { τ with layers := τ.layers ++
        [⟨alpha, eps, value, rounds, sent, tt, w, beta, first, direction⟩] } := by
  obtain ⟨S, hS, hP⟩ := exists_bad_and
    (P := fun beta => beta ∉ gkrBetaBad (up^[m - τ.layers.length - 1] t).1
      (up^[m - τ.layers.length - 1] t).2
      ((⟨alpha, eps, value, rounds, sent, tt, w, 0, first, direction⟩ : ZkGkrLayer).plain pad))
    ⟨_, card_gkrBetaBad_le _ _ _, fun _ h => h⟩
    (exists_bad_imp (H := τ.layers.length + 1 = m ∧ rounds.length = m + 4) fun hH =>
      exists_bad_all fs 1 (fun f beta => beta ∉ drawBad f (zOf (m + 4) rounds)
        (drawnOf (m + 4) rounds.length) (m + 4)) fun f hf' =>
        ⟨_, card_drawBad_le (hf f hf') _ (by rw [length_zOf hH.2.le]; omega)
          (by rw [hH.2]; exact not_mem_drawnOf_last _), fun _ h => h⟩)
  refine ⟨S, by omega, fun beta hc => ?_⟩
  obtain ⟨hβ, hdraw⟩ := hP beta hc
  obtain ⟨⟨⟨hpt, htop₁, htop₂, hline, hlen, hlayers, _⟩, hα, hsc, hdr⟩, hrl, htt⟩ := h
  have hst := zkState_snoc pad τ ⟨alpha, eps, value, rounds, sent, tt, w, beta, first, direction⟩
  refine ⟨hpt, htop₁, htop₂, hline, ?_, fun rest hl H => ?_, fun hlen' f hf' => ?_⟩
  · rw [hst]
    simp only [zkLayerNext, sumcheckPoint, List.length_append, List.length_reverse,
      List.length_map, List.length_singleton, hrl, hlen]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have hr : m - τ.layers.length - 1 = rest.length := by omega
    rw [hr] at hα hsc htt hβ
    rw [hst] at H
    have := hlayers (⟨alpha, eps, value, rounds, sent, tt, w, beta, first, direction⟩ :: rest)
      (by simp only [List.length_cons]; omega)
      ⟨⟨hα, sumcheckKept_done hsc hrl, htt, hβ⟩, H⟩
    show ZkGkrAvoids pad t τ.point _ _ ((τ.layers ++ [_]) ++ rest)
    rw [List.append_assoc]
    exact this
  · simp only [List.length_append, List.length_cons, List.length_nil] at hlen'
    have hk : rounds.length = m + 4 := by
      rw [hrl, hlen]
      omega
    rw [hst]
    exact drawKept_last hk (hdr hlen' hk.le f hf') (hdraw ⟨hlen', hk⟩ f hf')

/-- **No challenge of the whole masked GKR is bad**, for the fractions. -/
theorem gkrKeptZ_avoids {τ : ZkGkrTranscript} (h : GkrKeptZ pad t fs m τ)
    (hl : τ.layers.length = m) : τ.Avoids pad t := by
  unfold ZkGkrTranscript.Avoids
  rw [hl]
  refine ⟨?_, ?_, h.2.2.2.1⟩
  · split
    · next hn => exact h.2.1 hn
    · next hn =>
      split
      · next hd => exact h.2.2.1 (not_not.mp hn) hd
      · trivial
  · have := h.2.2.2.2.2.1 [] (by simpa using hl) trivial
    rwa [List.append_nil] at this

end GkrKeptZ
/-! ## A candidate, on its pads -/

section CandZ

open ZkLeanVM.Air ZkLeanVM.Vm

variable (bytecode : List F) (logMemory he hx hp : ℕ) (Pol : List EF)

/-- **No challenge of a masked run is bad for the polynomial on the pads**, each kept round by
round. -/
theorem good_of_kept_zk {pad : ℕ → EF} {publicInput : List F} {gamma alpha : EF} {beta : List EF}
    {claims : LogupClaims Affine} {τ : ZkGkrTranscript} {rounds : List (List EF × EF)}
    {pm : List EF} {cn cd : EF} {n D first direction : ℕ} {eps last t : EF} {sent w : List EF}
    (hbeta : beta.length = 4)
    (hz : claims.gkrPoint.length = candN bytecode logMemory he hx hp)
    (h5 : 5 ≤ candN bytecode logMemory he hx hp)
    (hγ : GammaOk (candReal bytecode logMemory he hx hp Pol) gamma)
    (hβ : BetaKept (candReal bytecode logMemory he hx hp Pol) gamma beta)
    (hgkr : GkrKeptZ pad (candT bytecode logMemory he hx hp Pol gamma beta)
      (candFs bytecode logMemory he hx hp Pol gamma beta)
      (candN bytecode logMemory he hx hp - 5) τ)
    (hl : τ.layers.length = candN bytecode logMemory he hx hp - 5)
    (hok : τ.Ok pad (claims.gkrPoint, cn, cd))
    (hα : alpha ∉ coeffsBad
      (claimed (LinearSem.pads pad) gamma claims.precompileNums claims.precompileDens tables 0)
      (actual (candW bytecode logMemory he hx hp Pol gamma beta).table claims.gkrPoint
        (evalEq beta) (wh3 he hx hp)))
    (hair : SumcheckKept D (fun pt => eps * summand
      (candW bytecode logMemory he hx hp Pol gamma beta).table claims.gkrPoint (evalEq beta)
      (powers alpha (tables.map (·.nConstraints)).sum) (wh3 he hx hp) 0 pt.reverse
        + maskFn pad first D pt.reverse) n rounds)
    (hrounds : rounds.length = n)
    (hline : t ∉ lineBad (lineImage pad direction (direction + w.length)
        (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
          (powers alpha (tables.map (·.nConstraints)).sum)) sent
        ((wh3 he hx hp).flatMap fun x =>
          flatAt ((candW bytecode logMemory he hx hp Pol gamma beta).table x.1.name) x.1
              (lastN (rounds.map (·.2)) x.2).reverse
            ++ nextAt ((candW bytecode logMemory he hx hp Pol gamma beta).table x.1.name) x.1
              (lastN (rounds.map (·.2)) x.2).reverse))
      (eps⁻¹ * (last - maskFn pad first D (rounds.map (·.2)))))
    (hpm : PmKept publicInput Pol pm) (hpml : pm.length = 3) :
    GoodZk pad τ gamma alpha beta logMemory bytecode (wh3 he hx hp) claims rounds D first
      direction eps last t sent w pm publicInput Pol := by
  unfold GoodZk
  dsimp only
  refine ⟨sumcheckKept_done hair hrounds, hline, hα, ?_, fun x hx' k h2 hk => ?_,
    bus_transport ?_ hγ hβ hbeta, ?_⟩
  · rw [hz]
    exact gkrKeptZ_avoids hgkr hl
  · have := hgkr.2.2.2.2.2.2 hl _
      (mem_candFs bytecode logMemory he hx hp Pol gamma beta hx' h2 hk)
    rw [← zkState_of_ok pad hok] at this
    rwa [show candN bytecode logMemory he hx hp - 5 + 5 = candN bytecode logMemory he hx hp by
      omega, ← hz] at this
  · rw [hz]
    exact candReal_eq bytecode logMemory he hx hp Pol gamma beta
  · rw [hpml]
    exact fun hne => mleKept_done (hpm hne)

end CandZ

end ZkLeanVM.Fs
