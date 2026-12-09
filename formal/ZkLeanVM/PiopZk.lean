module

public import ZkLeanVM.GkrZk
public import ZkLeanVM.Stacked

@[expose] public section

/-!
# The masked argument on committed polynomials is sound

The masked proof's version of `piop_sound`: LogUp by the masked GKR, the AIR's sumcheck masked and
its column evaluations opened on a line. The checks are forms that must vanish on the pads; they
do if the claim `finish` leaves is true (`finish_sound`).
-/

namespace ZkLeanVM

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air Finset Polynomial

/-! ## Computations that keep a relation between the states -/

section Keeps

set_option linter.overlappingInstances false

variable {n : Type → Type} [Monad n] [Alternative n] {σ : Type} [RetMonad n σ]

/-- Whatever `x` returns, the state it leaves is related to the one it started from. -/
def Keeps (R : σ → σ → Prop) {α : Type} (x : n α) : Prop :=
  ∀ s a s', RetMonad.ret x s a s' → R s s'

variable {R : σ → σ → Prop}

theorem Keeps.pure (hrefl : ∀ s, R s s) {α : Type} (a : α) :
    Keeps R (@Pure.pure n (@Applicative.toPure n Monad.toApplicative) α a) := by
  intro s b s' h
  rw [RetMonad.ret_pure] at h
  rw [h.2]
  exact hrefl s

theorem Keeps.bind (htrans : ∀ a b c, R a b → R b c → R a c) {α β : Type} {x : n α}
    {f : α → n β} (hx : Keeps R x) (hf : ∀ a, Keeps R (f a)) : Keeps R (x >>= f) := by
  intro s b s' h
  rw [RetMonad.ret_bind] at h
  obtain ⟨a, s₁, h1, h2⟩ := h
  exact htrans _ _ _ (hx _ _ _ h1) (hf a _ _ _ h2)

theorem Keeps.forIn (hrefl : ∀ s, R s s) (htrans : ∀ a b c, R a b → R b c → R a c)
    {β γ : Type} (f : γ → β → n (ForInStep β)) (hf : ∀ x r, Keeps R (f x r)) :
    ∀ (l : List γ) (init : β), Keeps R (forIn l init f)
  | [], init => by
    rw [List.forIn_nil]
    exact Keeps.pure hrefl init
  | x :: l, init => by
    rw [List.forIn_cons]
    refine Keeps.bind htrans (hf x init) fun r => ?_
    cases r with
    | done b => exact Keeps.pure hrefl b
    | yield b => exact Keeps.forIn hrefl htrans f hf l b

/-- **`logupClaims` keeps a relation between the states** that what it reads with keeps. -/
theorem keeps_logupClaims {V : Type} [LinearValue V] (hrefl : ∀ s, R s s)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hfail : ∀ {α : Type}, Keeps R (failure : n α))
    (next : ℕ → n (List V)) (hnext : ∀ k, Keeps R (next k))
    (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) (gkrPoint : List EF) :
    Keeps R (logupClaims next gamma beta betaEq logMemory bytecode tables gkrPoint) := by
  unfold logupClaims
  simp only [RetMonad.pure_eq, Std.Legacy.Range.forIn_eq_forIn_range']
  repeat' first
    | exact hnext _
    | exact Keeps.pure hrefl _
    | exact hfail
    | refine Keeps.bind htrans ?_ fun _ => ?_
    | refine Keeps.forIn hrefl htrans _ (fun _ _ => ?_) _ _
    | split

theorem Keeps.mapM (hrefl : ∀ s, R s s) (htrans : ∀ a b c, R a b → R b c → R a c)
    {α β : Type} (f : α → n β) (hf : ∀ a, Keeps R (f a)) (xs : List α) : Keeps R (xs.mapM f) := by
  have loop : ∀ (xs : List α) (acc : List β), Keeps R (List.mapM.loop f xs acc) := by
    intro xs
    induction xs with
    | nil => intro acc; exact Keeps.pure hrefl _
    | cons x xs ih => intro acc; exact Keeps.bind htrans (hf x) fun b => ih (b :: acc)
  exact loop xs []

/-- `mapM` returns as many values as it is given. -/
theorem length_mapM {α β : Type} (f : α → n β) (xs : List α) {s s' : σ} {l : List β}
    (h : RetMonad.ret (xs.mapM f) s l s') : l.length = xs.length := by
  have loop : ∀ (xs : List α) (acc : List β) (s : σ) (l : List β) (s' : σ),
      RetMonad.ret (List.mapM.loop f xs acc) s l s' → l.length = xs.length + acc.length := by
    intro xs
    induction xs with
    | nil =>
      intro acc s l s' h
      rw [((RetMonad.ret_pure (n := n) acc.reverse l s s').mp h).1]
      simp
    | cons x xs ih =>
      intro acc s l s' h
      obtain ⟨b, s₁, _, hrest⟩ :=
        (RetMonad.ret_bind (f x) (fun b => List.mapM.loop f xs (b :: acc)) s l s').mp h
      rw [ih (b :: acc) s₁ l s' hrest, List.length_cons, List.length_cons]
      omega
  simpa using loop xs [] s l s' h

end Keeps

/-! ## The masked LogUp verifier's code -/

/-- No check is added to the ledger. -/
def SameChecks (a b : Ledger × State) : Prop := b.1.relations = a.1.relations

theorem SameChecks.refl (a : Ledger × State) : SameChecks a a := rfl

theorem SameChecks.trans (a b c : Ledger × State) (h1 : SameChecks a b) (h2 : SameChecks b c) :
    SameChecks a c := Eq.trans h2 h1

/-- **What the masked LogUp verifier's checks establish**, `τ` the masked GKR transcript it read
and drew and `rels` the checks it added: on pads on which the checks hold, the top numerator of
`τ` vanishes and the checks of `τ` hold with, as the two claims handed on, the closed forms of
the values the forms read stand for. -/
def LogupOkZk (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) (claims : LogupClaims Affine) (τ : ZkGkrTranscript)
    (rels : List Affine) : Prop :=
  let lb := Nat.log2 bytecode.length - 4
  let lbPad := max lb (((sortTablesByHeight tables).head?.map (·.2)).getD 0)
  let sorted := sortTablesByHeight tables
  claims.gkrPoint.length = logupNVars logMemory lb tables
    ∧ claims.precompileNums.length = tables.length
    ∧ claims.precompileDens.length = tables.length
    ∧ List.Forall₂ Found tables claims.columnEvals
    ∧ τ.point.length + τ.layers.length = logupNVars logMemory lb tables
    ∧ ∀ pad : ℕ → EF, (∀ r ∈ rels, padEval pad r = 0) →
      τ.top pad = 0 ∧ τ.Ok pad (claims.gkrPoint,
        claimsNum (LinearSem.pads pad) claims.gkrPoint claims.gkrPoint.length logMemory lb
          (offsets sorted (2 ^ logMemory + 2 ^ lbPad)) tables claims,
        claimsDen (LinearSem.pads pad) gamma betaEq claims.gkrPoint claims.gkrPoint.length
          logMemory lb lbPad (sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad),
            offsets sorted (2 ^ logMemory + 2 ^ lbPad)) beta bytecode tables claims)

variable {m : Type → Type} [Monad m] [MonadSupport m] (π : List F → m (List F))

/-- **What the masked LogUp verifier's code does.** If `verifyLogupZk` returns, it read a masked
GKR transcript `τ` and added checks to the ledger such that, on pads on which they hold, the top
numerator of `τ` vanishes and the checks of `τ` hold with, as the two claims handed on, the
closed forms of the values the forms read stand for. -/
theorem retZ_verifyLogupZk (hπ : PermWF π) {gamma : EF} {beta betaEq : List EF} {logMemory : ℕ}
    {bytecode : List F} {tables : List (Table × ℕ)} {l l' : Ledger} {s s' : State}
    {claims : LogupClaims Affine}
    (h : RetZ (verifyLogupZk π gamma beta betaEq logMemory bytecode tables) l s claims l' s')
    (hs : WF s) (hshape : ∀ x ∈ tables, TableShape x.1)
    (h5 : 5 ≤ logupNVars logMemory (Nat.log2 bytecode.length - 4) tables) :
    let lb := Nat.log2 bytecode.length - 4
    let lbPad := max lb (((sortTablesByHeight tables).head?.map (·.2)).getD 0)
    let sorted := sortTablesByHeight tables
    claims.gkrPoint.length = logupNVars logMemory lb tables
      ∧ claims.precompileNums.length = tables.length
      ∧ claims.precompileDens.length = tables.length
      ∧ List.Forall₂ Found tables claims.columnEvals
      ∧ ∃ (τ : ZkGkrTranscript) (rels : List Affine), l'.relations = l.relations ++ rels
        ∧ τ.point.length + τ.layers.length = logupNVars logMemory lb tables
        ∧ ∀ pad : ℕ → EF, (∀ r ∈ rels, padEval pad r = 0) →
          τ.top pad = 0 ∧ τ.Ok pad (claims.gkrPoint,
            claimsNum (LinearSem.pads pad) claims.gkrPoint claims.gkrPoint.length logMemory lb
              (offsets sorted (2 ^ logMemory + 2 ^ lbPad)) tables claims,
            claimsDen (LinearSem.pads pad) gamma betaEq claims.gkrPoint claims.gkrPoint.length
              logMemory lb lbPad (sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad),
                offsets sorted (2 ^ logMemory + 2 ^ lbPad)) beta bytecode tables claims) := by
  intro lb lbPad sorted
  unfold verifyLogupZk at h
  simp only [retZ_bind, retZ_pure, retZ_assertZero] at h
  obtain ⟨⟨top, gkrPoint, claimNum, claimDen⟩, l₁, s₁, hgkr, _, la, _, ⟨hla, rfl⟩,
    ⟨claims', num, den⟩, l₂, s₂, hclaims, _, lc, _, ⟨hlc, rfl⟩, _, ld, _, ⟨hld, rfl⟩, rfl, hl',
    rfl⟩ := h
  obtain ⟨_, τ, rels, hrels, hvars, hplen, hτ⟩ := retZ_verifyGkrQuotientZk π hπ hgkr hs
  -- reading the claims adds no check
  have hkeep : l₂.relations = la.relations :=
    keeps_logupClaims (n := ZkM m) (R := SameChecks) SameChecks.refl SameChecks.trans
      (fun s a s' hf => absurd hf (by
        show ¬ Ret ((failure : ZkM m _).run s.1) s.2 (a, s'.1) s'.2
        rw [StateT.run_failure]
        exact not_ret_failure _ _ _))
      _ (fun k => Keeps.mapM (R := SameChecks) SameChecks.refl SameChecks.trans _
        (fun _ s a s' hr => (retZ_readSealed π hπ hr).2.1) _)
      gamma beta betaEq logMemory bytecode tables gkrPoint (la, _) _ (l₂, _) hclaims
  have hsem := fun pad : ℕ → EF => ret_logupClaims (n := ZkM m) (LinearSem.pads pad) gamma betaEq
    gkrPoint _ (fun k s l s' hl => by simpa using length_mapM _ _ hl) beta logMemory bytecode
    tables hshape (s := (la, _)) (s' := (l₂, _)) hclaims
  obtain ⟨hpoint, hpn, hpd, -, hfound, -, -⟩ := hsem fun _ => 0
  subst hpoint
  have hlen : claims.gkrPoint.length = logupNVars logMemory lb tables := by
    rw [show claims.gkrPoint.length = _ from hplen]
    exact max_eq_right h5
  have hlay : layout logMemory lb tables
      = (sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad),
          offsets sorted (2 ^ logMemory + 2 ^ lbPad)) := by
    rw [layout, foldl_layoutStep, List.nil_append]
  refine ⟨hlen, hpn, hpd, hfound, τ, rels ++ [top, Affine.combine [(1, num), (0 - 1, claimNum)],
    Affine.combine [(1, den), (0 - 1, claimDen)]], ?_, by rw [hvars]; exact max_eq_right h5,
    fun pad hzero => ?_⟩
  · rw [hl', hld, hlc, hkeep, hla, hrels]
    simp
  · obtain ⟨-, -, -, -, -, hnumEq, hdenEq⟩ := hsem pad
    have hok := (hτ pad).2 fun r hr => hzero r (List.mem_append_left _ hr)
    have h1 := hzero top (by simp)
    have h2 := hzero (Affine.combine [(1, num), (0 - 1, claimNum)]) (by simp)
    have h3 := hzero (Affine.combine [(1, den), (0 - 1, claimDen)]) (by simp)
    rw [padEval_combine] at h2 h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2 h3
    have hn : padEval pad claimNum = padEval pad num := by linear_combination -h2
    have hd : padEval pad claimDen = padEval pad den := by linear_combination -h3
    have hn' : padEval pad num = _ := hnumEq
    have hd' : padEval pad den = _ := hdenEq
    rw [show layout logMemory (Nat.log2 bytecode.length - 4) tables = _ from hlay, ← hlen]
      at hn' hd'
    dsimp only at hok
    rw [hn, hd, hn', hd'] at hok
    exact ⟨((hτ pad).1.symm.trans h1), hok⟩

/-- The masked LogUp verifier's code establishes its checks. -/
theorem logupOkZk_of_ret (hπ : PermWF π) {gamma : EF} {beta betaEq : List EF} {logMemory : ℕ}
    {bytecode : List F} {tables : List (Table × ℕ)} {l l' : Ledger} {s s' : State}
    {claims : LogupClaims Affine}
    (h : RetZ (verifyLogupZk π gamma beta betaEq logMemory bytecode tables) l s claims l' s')
    (hs : WF s) (hshape : ∀ x ∈ tables, TableShape x.1)
    (h5 : 5 ≤ logupNVars logMemory (Nat.log2 bytecode.length - 4) tables) :
    ∃ (τ : ZkGkrTranscript) (rels : List Affine), l'.relations = l.relations ++ rels
      ∧ LogupOkZk gamma beta betaEq logMemory bytecode tables claims τ rels := by
  obtain ⟨h1, h2, h3, h4, τ, rels, hrels, hvars, hτ⟩ := retZ_verifyLogupZk π hπ h hs hshape h5
  exact ⟨τ, rels, hrels, h1, h2, h3, h4, hvars, hτ⟩

/-! ## The masked AIR sumcheck -/

/-- A line's image as written by the verifier is the image at the challenge, the values the
forms stand for being `v`. -/
theorem lineImage_of (pad : ℕ → EF) (direction coefficients : ℕ) (f : List EF → EF)
    (sent : List EF) (t : EF) (w v : List EF)
    (hv : (w.zipIdx.map fun x => x.1 - t * pad (direction + x.2)) = v) :
    f w - Verifier.dotProduct (lineHidden pad coefficients sent)
        ((powers t (sent.length + 1)).drop 1)
      = lineImage pad direction coefficients f sent v t :=
  (padEval_lineImage pad direction coefficients f sent t w).symm.trans
    (padEval_lineImage_of pad direction coefficients f sent t w v
      ((padEval_lineValues pad direction coefficients sent.length f sent t w).trans hv))

/-- **The masked AIR sumcheck is sound.** If the two forms that must vanish do (the masked sum,
and the unmasked last value against `airFinalValue` on the line), the values the line's forms
stand for are the witness's column evaluations, and neither a sumcheck challenge, the line's nor
`alpha` is bad, then the sums are what the claims say. `first` is the mask's first pad,
`direction` the line's, `coefficients` that of the line's hidden polynomial. -/
theorem air_sound_zk {V : Type} [LinearValue V] (S : LinearSem V) (pad : ℕ → EF)
    (tw : String → TableWitness) (z betaEq : List EF) {claims : LogupClaims V} {gamma alpha : EF}
    {wh : List (Table × ℕ)} {N n D first direction coefficients : ℕ}
    {rounds : List (List EF × EF)} {eps value last t : EF} {sent w : List EF}
    (h2 : ∀ t ∈ tables, 2 ≤ t.nConstraints) (hts : wh.map (·.1) = tables)
    (hwh : ∀ x ∈ wh, AirDeg x.1 ∧ x.1.airDegree + 1 ≤ D ∧ ColsSized (tw x.1.name) x
      ∧ x.2 ≤ n ∧ x.2 ≤ z.length)
    (hN : N = (tables.map (·.nConstraints)).sum) (heps : eps ≠ 0)
    (hrel : eps * S.sem (airInitialSum claims gamma (powers alpha N))
      + cubeSum n (maskFn pad first D) - value = 0)
    (hclaim : sumcheckClaim value rounds = some last) (hrounds : rounds.length = n)
    (hfinal : eps⁻¹ * (last - maskFn pad first D (rounds.map (·.2)))
      - (airFinalValue wh z (rounds.map (·.2)) betaEq (powers alpha N) w
        - Verifier.dotProduct (lineHidden pad coefficients sent)
          ((powers t (sent.length + 1)).drop 1)) = 0)
    (htrue : (w.zipIdx.map fun x => x.1 - t * pad (direction + x.2)) = wh.flatMap fun x =>
      flatAt (tw x.1.name) x.1 (lastN (rounds.map (·.2)) x.2).reverse
        ++ nextAt (tw x.1.name) x.1 (lastN (rounds.map (·.2)) x.2).reverse)
    (hav : SumcheckAvoids D (fun pt => eps * summand tw z betaEq (powers alpha N) wh 0 pt.reverse
      + maskFn pad first D pt.reverse) [] rounds)
    (hline : t ∉ lineBad (lineImage pad direction coefficients
        (airFinalValue wh z (rounds.map (·.2)) betaEq (powers alpha N)) sent
        (wh.flatMap fun x => flatAt (tw x.1.name) x.1 (lastN (rounds.map (·.2)) x.2).reverse
          ++ nextAt (tw x.1.name) x.1 (lastN (rounds.map (·.2)) x.2).reverse))
      (eps⁻¹ * (last - maskFn pad first D (rounds.map (·.2)))))
    (halpha : alpha ∉ coeffsBad
      (claimed S gamma claims.precompileNums claims.precompileDens tables 0)
      (actual tw z betaEq wh)) :
    claimed S gamma claims.precompileNums claims.precompileDens tables 0
      = actual tw z betaEq wh := by
  by_contra hne
  have hlenv := length_claimed S gamma claims.precompileNums claims.precompileDens tables 0 h2
  have hlenw := length_actual tw z betaEq wh
  rw [hts] at hlenw
  have hneq := evalUnivariate_ne (hlenv.trans hlenw.symm) hne halpha
  rw [← dotProduct_powers alpha _ N (by rw [hlenv, hN]),
    ← dotProduct_powers alpha _ N (by rw [hlenw, hN])] at hneq
  have hinit := sem_airInitialSum S claims gamma (powers alpha N) h2
  have hcube : cubeSum n (summand tw z betaEq (powers alpha N) wh 0)
      = Verifier.dotProduct (powers alpha N) (actual tw z betaEq wh) := by
    rw [cubeSum_summand tw z betaEq (powers alpha N) wh 0
      fun x hx => ⟨(hwh x hx).1, (hwh x hx).2.2.1, (hwh x hx).2.2.2.1, (hwh x hx).2.2.2.2⟩,
      List.drop_zero]
  -- the unmasked last value is not the summand at the challenges
  refine zk_sumcheck_sound (degLE_summand tw z betaEq (powers alpha N) wh 0
      fun x hx => ⟨(hwh x hx).1, (hwh x hx).2.1⟩) (le_refl D) pad heps hrel hclaim hrounds hav
    (by rw [hcube, hinit]; exact hneq) ?_
  -- but the line shows it is
  rw [lineImage_of pad direction coefficients _ sent t w _ htrue] at hfinal
  rw [line_sound hline (sub_eq_zero.mp hfinal), lineImage_zero, airFinalValue_eq]

/-! ## The bus, from the numerator -/

namespace Logup

theorem numer_cells (gamma : EF) (beta : List EF) : ∀ cells : List Cell,
    numer (cells.map Cell.num) (cells.map (Cell.den gamma beta))
        = numer ((cells.filterMap id).map (·.1))
          ((cells.filterMap id).map fun c => gamma - evalMultilinearByEvals c.2 beta)
      ∧ (cells.map (Cell.den gamma beta)).prod
        = ((cells.filterMap id).map fun c => gamma - evalMultilinearByEvals c.2 beta).prod
  | [] => by simp [numer]
  | none :: cells => by
    obtain ⟨h1, h2⟩ := numer_cells gamma beta cells
    simp [numer, Cell.num, Cell.den, h1, h2]
  | some c :: cells => by
    obtain ⟨h1, h2⟩ := numer_cells gamma beta cells
    simp [numer, Cell.num, Cell.den, h1, h2]

/-- **A table of cells the numerator of whose fractions' sum is zero is a balanced bus**, no
challenge being bad. No denominator need be nonzero. -/
theorem cells_balanced_of_numer {gamma : EF} {beta : List EF} {cells : List Cell}
    (hnum : numer (cells.map Cell.num) (cells.map (Cell.den gamma beta)) = 0)
    (hgamma : gamma ∉ busGammaBad (fun i : Fin (cells.filterMap id).length =>
      (cells.filterMap id)[i].1) (fun i => (cells.filterMap id)[i].2) beta.length)
    (hbeta : BusAvoids (fun i : Fin (cells.filterMap id).length => (cells.filterMap id)[i].1)
      (fun i => (cells.filterMap id)[i].2) gamma [] beta) :
    Balanced (cells.filterMap id) := by
  intro v
  exfalso
  rw [(numer_cells gamma beta cells).1, numer_eq_busSum] at hnum
  refine busSum_ne_zero_of_avoids beta [] (fun hnil => ?_) hbeta (by simpa using hnum)
  subst hnil
  simp only [busGammaBad, mem_filter, mem_univ, true_and, not_forall] at hgamma
  obtain ⟨b, hlen, hne⟩ := hgamma
  obtain rfl : b = [] := List.length_eq_zero_iff.mp hlen
  exact hne

/-- **The fractions are a balanced bus**, if the numerator of their sum is zero and neither
`gamma` nor a coordinate of `beta` is bad. -/
theorem fractions_balanced_of_numer (gamma : EF) (W : Witness) (ptup : Table × ℕ → ℕ → List EF)
    {beta : List EF} (hbeta : beta.length = 4) {logMemory lb lbPad nVars : ℕ} {bytecode : List F}
    (hbytecode : bytecode.length = 2 ^ (lb + 4)) {sorted : List (Table × ℕ)}
    (hacc : W.memoryAcc.length = 2 ^ logMemory) (hbacc : W.bytecodeAcc.length = 2 ^ lb)
    (hpnum : ∀ x ∈ sorted, (W.table x.1.name).pnum.length = 2 ^ x.2)
    (hpden : ∀ x ∈ sorted, (W.table x.1.name).pden.length = 2 ^ x.2
      ∧ ∀ row < 2 ^ x.2, (W.table x.1.name).pden.getD row 0
          = gamma - evalMultilinearByEvals (ptup x row) beta)
    (hcols : ∀ x ∈ sorted, ∀ b ∈ x.1.buses.tail, b.cols.length ≤ 15)
    (hnum : numer (allNums W logMemory lb lbPad nVars sorted)
      (allDens gamma (evalEq beta) W logMemory lb lbPad nVars bytecode sorted) = 0) :
    let real := (allCells W ptup logMemory lb lbPad nVars bytecode sorted).filterMap id
    gamma ∉ busGammaBad (fun i : Fin real.length => real[i].1) (fun i => real[i].2) beta.length →
    BusAvoids (fun i : Fin real.length => real[i].1) (fun i => real[i].2) gamma [] beta →
    Balanced real := by
  intro real hgamma hbetaAv
  rw [allDens_eq gamma W ptup hbeta hbytecode hpden hcols,
    allNums_eq W ptup bytecode hacc hbacc hpnum] at hnum
  exact cells_balanced_of_numer hnum hgamma hbetaAv

end Logup

/-! ## The argument -/

/-- What the masked argument on committed polynomials shows of a witness `W`: the checks of a
masked GKR transcript hold, and, unless a challenge is bad (one of the masked sumcheck's, the
line's, `alpha`, one of the masked GKR's; then a coordinate of LogUp's point for a constraint;
`gamma` or one of `beta` for the bus), every constraint of every table vanishes on every row, and
the bus is balanced. `first` is the first pad of the sumcheck's mask, `direction` that of the
line's direction, `eps` the mask's challenge, `last` the sumcheck's last value, `t` the line's
challenge, `sent` the hidden polynomial and `w` the values the line sent. -/
def PiopSoundZk (pad : ℕ → EF) (τ : ZkGkrTranscript) (gamma alpha : EF) (beta : List EF)
    (logMemory : ℕ)
    (bytecode : List F) (wh : List (Table × ℕ)) (claims : LogupClaims Affine)
    (rounds : List (List EF × EF)) (N D first direction : ℕ) (eps last t : EF)
    (sent w : List EF) (W : Witness) (ptup : Table × ℕ → ℕ → List EF) (order : List ℕ) : Prop :=
  let lb := Nat.log2 bytecode.length - 4
  let lbPad := max lb (((sortTablesByHeight wh).head?.map (·.2)).getD 0)
  let sorted := sortTablesByHeight wh
  let z := claims.gkrPoint
  let nums := allNums W logMemory lb lbPad z.length sorted
  let dens := allDens gamma (evalEq beta) W logMemory lb lbPad z.length bytecode sorted
  let real : List (EF × List EF) :=
    (allCells W ptup logMemory lb lbPad z.length bytecode sorted).filterMap id
  let sc := rounds.map (·.2)
  (τ.top pad = 0 ∧ ∃ num den, τ.Ok pad (z, num, den)) ∧
    (SumcheckAvoids D (fun pt => eps * summand W.table z (evalEq beta) (powers alpha N) wh 0
        pt.reverse + maskFn pad first D pt.reverse) [] rounds →
      t ∉ lineBad (lineImage pad direction (direction + w.length)
          (airFinalValue wh z sc (evalEq beta) (powers alpha N)) sent
          (wh.flatMap fun x => flatAt (W.table x.1.name) x.1 (lastN sc x.2).reverse
            ++ nextAt (W.table x.1.name) x.1 (lastN sc x.2).reverse))
        (eps⁻¹ * (last - maskFn pad first D sc)) →
      alpha ∉ coeffsBad
        (claimed (LinearSem.pads pad) gamma claims.precompileNums claims.precompileDens tables 0)
        (actual W.table z (evalEq beta) wh) →
      τ.Avoids pad (nums, dens) →
      (∀ x ∈ wh, ∀ k, 2 ≤ k → k < x.1.nConstraints →
          DrawAvoids (fun z' => evalMultilinearByEvals
            (constraintTable (evalEq beta) (W.table x.1.name) x k) (lastN z' x.2)) z [] order →
          ∀ r < 2 ^ x.2, (rowVals (evalEq beta) (W.table x.1.name) x.1 r).getD k 0 = 0)
        ∧ (gamma ∉ busGammaBad (fun i : Fin real.length => real[i].1) (fun i => real[i].2)
              beta.length →
            BusAvoids (fun i : Fin real.length => real[i].1) (fun i => real[i].2) gamma []
              beta →
            Balanced real))

/-- **The masked argument on committed polynomials is sound.** If the masked LogUp's checks are
established (`LogupOkZk`), the checks it added hold on the pads, as do the two of the AIR's
masked sumcheck and line, and the values the forms handed on to the opening stand for are the
witness's (`WitnessOk`), then the checks of the masked GKR transcript hold, and, unless a
challenge is bad
(one of the masked sumcheck's, the line's, `alpha`, one of the masked GKR's; then a coordinate
of LogUp's point for a constraint; `gamma` or one of `beta` for the bus), every constraint of
every table vanishes on every row, and the bus is balanced. -/
theorem piop_sound_zk {gamma alpha : EF} {beta : List EF} {logMemory : ℕ}
    {bytecode : List F} {wh : List (Table × ℕ)} {claims : LogupClaims Affine}
    {τ : ZkGkrTranscript} {rels : List Affine}
    (hlogup : LogupOkZk gamma beta (evalEq beta) logMemory bytecode wh claims τ rels)
    -- the tables
    (hts : wh.map (·.1) = tables) {D : ℕ}
    (hair : ∀ x ∈ wh, AirDeg x.1 ∧ x.1.airDegree + 1 ≤ D ∧ 2 ≤ x.1.nConstraints)
    (hnodup : (wh.map (·.1.name)).Nodup)
    (hcols : ∀ x ∈ wh, ∀ b ∈ x.1.buses.tail, b.cols.length ≤ 15)
    -- the sizes
    (hbeta : beta.length = 4)
    (hbytecode : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    (hpad : max ((wh.map (·.2)).foldl max 0) (Nat.log2 bytecode.length - 4) ≤ logMemory)
    -- the pads, on which LogUp's checks hold
    (pad : ℕ → EF) (hzero : ∀ r ∈ rels, padEval pad r = 0)
    -- the AIR's masked sumcheck and line
    {N n first direction : ℕ} {eps value last t : EF} {rounds : List (List EF × EF)}
    {sent w : List EF}
    (hN : N = (tables.map (·.nConstraints)).sum) (hn : ∀ x ∈ wh, x.2 ≤ n) (heps : eps ≠ 0)
    (hrel : eps * padEval pad (airInitialSum claims gamma (powers alpha N))
      + cubeSum n (maskFn pad first D) - value = 0)
    (hclaim : sumcheckClaim value rounds = some last) (hrounds : rounds.length = n)
    (hfinal : eps⁻¹ * (last - maskFn pad first D (rounds.map (·.2)))
      - (airFinalValue wh claims.gkrPoint (rounds.map (·.2)) (evalEq beta) (powers alpha N) w
        - Verifier.dotProduct (lineHidden pad (direction + w.length) sent)
          ((powers t (sent.length + 1)).drop 1)) = 0)
    -- the witness
    (W : Witness) (ptup : Table × ℕ → ℕ → List EF)
    (hW : WitnessOk (LinearSem.pads pad) gamma beta logMemory (Nat.log2 bytecode.length - 4) wh
      claims (rounds.map (·.2)) (w.zipIdx.map fun x => x.1 - t * pad (direction + x.2)) W ptup)
    -- the order the coordinates of LogUp's point are drawn in
    (order : List ℕ) (horder : ∀ i < claims.gkrPoint.length, i ∈ order) :
    PiopSoundZk pad τ gamma alpha beta logMemory bytecode wh claims rounds N D first direction
      eps last t sent w W ptup order := by
  unfold PiopSoundZk
  intro lb lbPad sorted z nums dens real sc
  obtain ⟨hmem, hacc, hbacc, hgood, hsized, hpnum, hpden, hptup, -, -, -, -, hcolEvals⟩ := id hW
  obtain ⟨hlen, hpnl, hpdl, hfound, hvars, hτ⟩ := id hlogup
  obtain ⟨htop, hok⟩ := hτ pad hzero
  refine ⟨⟨htop, _, _, hok⟩, fun hsc hline halpha hτav => ?_⟩
  have hheight : ∀ x ∈ wh, x.2 ≤ z.length := fun x hx => (hgood x hx).height
  have h2 : ∀ t ∈ tables, 2 ≤ t.nConstraints := by
    rw [← hts]
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact (hair x hx).2.2
  -- the AIR's masked sumcheck: the sums are what the claims say
  have heq := air_sound_zk (LinearSem.pads pad) pad W.table z (evalEq beta) h2 hts
    (fun x hx => ⟨(hair x hx).1, (hair x hx).2.1, hsized x hx, hn x hx, hheight x hx⟩)
    hN heps hrel hclaim hrounds hfinal hcolEvals hsc hline halpha
  rw [← hts] at heq
  obtain ⟨htrue, hfacts⟩ := claimsTrue_of_air (LinearSem.pads pad) hW
    (fun x hx => (hair x hx).2.2) hpnl hpdl heq
  -- so the numerator of the fractions' sum is zero
  have hlay := layoutOk_of z hlen hpad hmem hacc hbacc hnodup hgood
  have hperm : sorted.Perm wh := List.mergeSort_perm _ _
  obtain ⟨enum, eden⟩ := claims_eq_fractions (LinearSem.pads pad) gamma (evalEq beta) _ hlay hperm
    beta hbeta rfl bytecode hbytecode htrue hfound
  have hnumer : numer nums dens = 0 := zk_gkr_sound pad (t := (nums, dens))
    (by rw [hvars, ← hlen]; exact length_allNums _ hlay)
    (by rw [hvars, ← hlen]; exact length_allDens gamma _ _ hlay bytecode) hok htop hτav enum eden
  refine ⟨fun x hx k hk hkn hav r hr => ?_, fun hgamma hbetaAv => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    exact constraint_rows z (evalEq beta) (W.table x.1.name) (hheight x hx) order horder
      (hfacts i x hi k hk hkn) hav r hr
  · exact fractions_balanced_of_numer gamma W ptup hbeta hbytecode hacc hbacc
      (fun x hx => by rw [hpnum x (hperm.subset hx)]; simp [constraintTable])
      (fun x hx => ⟨by rw [hpden x (hperm.subset hx)]; simp [constraintTable],
        fun row hrow => by
          rw [hpden x (hperm.subset hx), ← hptup x (hperm.subset hx) row hrow]
          simp [constraintTable, List.getD, hrow]⟩)
      (fun x hx => hcols x (hperm.subset hx)) hnumer hgamma hbetaAv


/-! ## The lines' degrees -/

/-- The hidden polynomial's part of a line's image has the degree of the line. -/
theorem polyDeg_hidden (hidden : List EF) (n : ℕ) :
    PolyDeg n fun T => Verifier.dotProduct hidden ((powers T (n + 1)).drop 1) := by
  have h := PolyDeg.dotProduct (PolyVec.const hidden)
    (B := fun T => (powers T (n + 1)).drop 1)
    ⟨((List.range (n + 1)).map fun i => (X : EF[X]) ^ i).drop 1, fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hp)
      exact (natDegree_X_pow_le i).trans (Nat.lt_succ_iff.mp (List.mem_range.mp hi)),
      fun c => by
        have hpow : c.pow = fun i => c ^ i := funext (EF_pow_eq c)
        simp [powers, hpow, Function.comp_def]⟩
  rwa [Nat.zero_add] at h

/-- The values on a line are affine in the line's parameter. -/
theorem polyVec_line {ι : Type} (l : List ι) (a b : ι → EF) :
    PolyVec 1 fun T => l.map fun x => a x + T * b x :=
  PolyVec.mapConst l fun x => PolyDeg.of_affine ⟨a x, b x, fun c => by ring⟩

/-- **A line's image is a polynomial of the line's degree**, if what is checked is one along the
line and the hidden polynomial has no more coefficients. -/
theorem polyDeg_lineImage {d : ℕ} (pad : ℕ → EF) (direction coefficients : ℕ)
    (f : List EF → EF) (sent v : List EF)
    (hf : PolyDeg d fun T => f (v.zipIdx.map fun x => x.1 + T * pad (direction + x.2)))
    (hsent : sent.length ≤ d) : PolyDeg d (lineImage pad direction coefficients f sent v) := by
  have h := hf.sub ((polyDeg_hidden (lineHidden pad coefficients sent) sent.length).mono hsent)
  rwa [max_self] at h

/-- A GKR layer's check is of degree 2 along a line. -/
theorem polyDeg_layerCheck (alpha : EF) {L : EF → List EF} (hL : PolyVec 1 L) :
    PolyDeg 2 fun T => layerCheck alpha (L T) :=
  ((((PolyDeg.const alpha).mul (hL.getD 2)).mul (hL.getD 3)).add
    (((hL.getD 0).mul (hL.getD 3)).add ((hL.getD 1).mul (hL.getD 2)))).mono (by decide)

theorem polyDeg_prod : ∀ qs : List EF[X], (∀ q ∈ qs, q.natDegree ≤ 1) →
    PolyDeg qs.length fun c => (qs.map (eval c)).prod
  | [], _ => ⟨1, by simp, by simp⟩
  | q :: qs, h => by
    have h1 : PolyDeg 1 fun c => eval c q := ⟨q, h q List.mem_cons_self, fun _ => rfl⟩
    have := h1.mul (polyDeg_prod qs fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    simpa [Nat.add_comm] using this

theorem polyDeg_numer : ∀ ps qs : List EF[X], (∀ p ∈ ps, p.natDegree ≤ 1) →
    (∀ q ∈ qs, q.natDegree ≤ 1) → ps.length = qs.length →
    PolyDeg ps.length fun c => numer (ps.map (eval c)) (qs.map (eval c))
  | [], _, _, _, _ => by simpa [numer] using PolyDeg.const 0
  | _ :: _, [], _, _, h => by simp at h
  | p :: ps, q :: qs, hp, hq, h => by
    have hlen : ps.length = qs.length := by simpa using h
    have hp1 : PolyDeg 1 fun c => eval c p := ⟨p, hp p List.mem_cons_self, fun _ => rfl⟩
    have hq1 : PolyDeg 1 fun c => eval c q := ⟨q, hq q List.mem_cons_self, fun _ => rfl⟩
    have h1 := hp1.mul (polyDeg_prod qs fun q' hq' => hq q' (List.mem_cons_of_mem _ hq'))
    have h2 := hq1.mul (polyDeg_numer ps qs (fun p' hp' => hp p' (List.mem_cons_of_mem _ hp'))
      (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) hlen)
    have := (h1.add h2).mono (show max (1 + qs.length) (1 + ps.length) ≤ (p :: ps).length by
      simp [hlen, Nat.add_comm])
    simpa [numer] using this

/-- The top layer's numerator is of degree 32 along a line through its 64 values. -/
theorem polyDeg_topNumerator {L : EF → List EF} (hL : PolyVec 1 L) (hlen : ∀ c, (L c).length = 64) :
    PolyDeg 32 fun T => topNumerator (L T) := by
  obtain ⟨ps, hps, hpe⟩ := hL
  have hps64 : ps.length = 64 := by simpa [hpe] using hlen 0
  have h := polyDeg_numer (ps.take 32) (ps.drop 32) (fun p hp => hps p (List.mem_of_mem_take hp))
    (fun p hp => hps p (List.mem_of_mem_drop hp)) (by simp [hps64])
  rw [show (ps.take 32).length = 32 by simp [hps64]] at h
  obtain ⟨P, hP, hPe⟩ := h
  refine ⟨P, hP, fun c => (hPe c).trans ?_⟩
  show numer _ _ = topNumerator (L c)
  rw [hpe, ← topNumerator_eq (by simp [hps64]), ← List.map_append, List.take_append_drop]

/-- A list along a line, cut: each entry is affine in the line's parameter. -/
theorem affine_getD_map {ι : Type} (l : List ι) (a b : ι → EF) (i : ℕ) :
    ∃ a' b' : EF, ∀ c, (l.map fun x => a x + c * b x).getD i 0 = a' + b' * c := by
  cases h : l[i]? with
  | none => exact ⟨0, 0, fun c => by simp [List.getD, h]⟩
  | some x => exact ⟨a x, b x, fun c => by simp [List.getD, h]; ring⟩

/-- **`airFinalValue` is of the tables' degree along a line** through the column evaluations. -/
theorem polyDeg_airFinalValue {d : ℕ} (z sc betaEq A : List EF) {ι : Type} (a b : ι → EF) :
    ∀ (wh : List (Table × ℕ)) (l : List ι),
      (∀ x ∈ wh, AirDeg x.1 ∧ x.1.airDegree ≤ d) → l.length = (wh.map width).sum →
      PolyDeg d fun T => airFinalValue wh z sc betaEq A (l.map fun x => a x + T * b x) := by
  intro wh l hwh hl
  unfold airFinalValue
  simp only [Id.run, bind, pure]
  suffices hgen : ∀ (rest : List (Table × ℕ)) (acc : EF → EF) (ao co : ℕ), PolyDeg d acc →
      (∀ x ∈ rest, AirDeg x.1 ∧ x.1.airDegree ≤ d) → co + (rest.map width).sum ≤ l.length →
      PolyDeg d fun T => (forIn (m := Id) rest (acc T, ao, co) fun x __s =>
        ForInStep.yield
          (__s.1 +
              Verifier.prod (List.take (sc.length - x.2) sc)
                  * eqPoly (lastN z x.2) (lastN sc x.2).reverse *
                Verifier.dotProduct (List.take x.1.nConstraints (List.drop __s.2.1 A))
                  (x.1.constraints
                    (List.take x.1.nColumns
                      (List.take (x.1.nColumns + x.1.nShift)
                        (List.drop __s.2.2 (l.map fun x => a x + T * b x))))
                    (List.drop x.1.nColumns
                      (List.take (x.1.nColumns + x.1.nShift)
                        (List.drop __s.2.2 (l.map fun x => a x + T * b x))))
                    betaEq),
            __s.2.1 + x.1.nConstraints, __s.2.2 + x.1.nColumns + x.1.nShift)).1 by
    exact hgen wh (fun _ => 0) 0 0 ((PolyDeg.const 0).mono (Nat.zero_le _)) hwh (by omega)
  intro rest
  induction rest with
  | nil => intro acc ao co hacc _ _; simpa [pure] using hacc
  | cons x rest ih =>
    intro acc ao co hacc hrest hco
    obtain ⟨hx, hxd⟩ := hrest x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, width] at hco
    simp only [List.forIn_cons, bind]
    refine ih _ _ _ ?_ (fun y hy => hrest y (List.mem_cons_of_mem _ hy)) (by omega)
    simp only [← List.map_take, ← List.map_drop]
    obtain ⟨p, hp, he⟩ := exists_poly_sum (d := x.1.airDegree) (List.range x.1.nConstraints)
      (fun k c => ((A.drop ao).take x.1.nConstraints).getD k 0 * (x.1.constraints
        ((((l.drop co).take (x.1.nColumns + x.1.nShift)).take x.1.nColumns).map
          fun x => a x + c * b x)
        ((((l.drop co).take (x.1.nColumns + x.1.nShift)).drop x.1.nColumns).map
          fun x => a x + c * b x) betaEq).getD k 0) (fun k => by
      obtain ⟨q, hq, hqe⟩ := hx.degree betaEq
        (fun c => (((l.drop co).take (x.1.nColumns + x.1.nShift)).take x.1.nColumns).map
          fun x => a x + c * b x)
        (fun c => (((l.drop co).take (x.1.nColumns + x.1.nShift)).drop x.1.nColumns).map
          fun x => a x + c * b x) (fun c => by simp; omega) (fun c => by simp; omega)
        (affine_getD_map _ a b) (affine_getD_map _ a b) k
      exact ⟨C (((A.drop ao).take x.1.nConstraints).getD k 0) * q,
        (natDegree_C_mul_le _ _).trans hq, fun c => by simp [hqe]⟩)
    have hdot : PolyDeg d fun T => Verifier.dotProduct ((A.drop ao).take x.1.nConstraints)
        (x.1.constraints
          ((((l.drop co).take (x.1.nColumns + x.1.nShift)).take x.1.nColumns).map
            fun x => a x + T * b x)
          ((((l.drop co).take (x.1.nColumns + x.1.nShift)).drop x.1.nColumns).map
            fun x => a x + T * b x) betaEq) :=
      ⟨p, hp.trans hxd, fun c => by
        rw [he]; exact (dotProduct_eq_sum_range _ _ _ (hx.length _ _ _)).symm⟩
    have := hacc.add ((PolyDeg.const (Verifier.prod (List.take (sc.length - x.2) sc)
      * eqPoly (lastN z x.2) (lastN sc x.2).reverse)).mul hdot)
    simpa using this

theorem length_trueEvals (tw : String → TableWitness) (pt : Table × ℕ → List EF) :
    ∀ wh : List (Table × ℕ), (wh.flatMap fun x =>
      flatAt (tw x.1.name) x.1 (pt x) ++ nextAt (tw x.1.name) x.1 (pt x)).length
        = (wh.map width).sum
  | [] => rfl
  | x :: wh => by
    rw [List.flatMap_cons, List.length_append, length_trueEvals tw pt wh]
    simp [flatAt, nextAt, width]

/-! ## How many values of a line's challenge are bad -/

/-- A layer's line has at most 2 bad challenges. -/
theorem card_layerLineBad_le (pad : ℕ → EF) (v point : List EF) {cn cd : EF} {L : ZkGkrLayer}
    (hok : ZkLayerOk pad point cn cd L) :
    (lineBad (fun T => eqPoly point (sumcheckPoint L.rounds)
      * lineImage pad L.direction (L.direction + 4) (layerCheck L.alpha) L.sent v T)
      (L.summand pad)).card ≤ 2 :=
  card_lineBad_le _ (by
    have := (PolyDeg.const (eqPoly point (sumcheckPoint L.rounds))).mul
      (polyDeg_lineImage pad L.direction (L.direction + 4) (layerCheck L.alpha) L.sent v
        (polyDeg_layerCheck L.alpha (polyVec_line v.zipIdx (·.1) fun x => pad (L.direction + x.2)))
        hok.2.2.2.1.le)
    rwa [Nat.zero_add] at this)

/-- The top layer's line has at most 32 bad challenges. -/
theorem card_topLineBad_le (pad : ℕ → EF) {τ : ZkGkrTranscript} {out : List EF × EF × EF}
    (hok : τ.Ok pad out) {v : List EF} (hv : v.length = 64) :
    (lineBad (lineImage pad τ.direction (τ.direction + 64) topNumerator τ.sent v) 0).card ≤ 32 :=
  card_lineBad_le _ (polyDeg_lineImage pad τ.direction (τ.direction + 64) topNumerator τ.sent v
    (polyDeg_topNumerator (polyVec_line v.zipIdx (·.1) fun x => pad (τ.direction + x.2))
      fun c => by simp [hv]) hok.2.1.le)

/-- The AIR's line has at most as many bad challenges as the tables' degree, the hidden
polynomial having no more coefficients. -/
theorem card_airLineBad_le {d : ℕ} (pad : ℕ → EF) (direction coefficients : ℕ)
    {wh : List (Table × ℕ)} (z sc betaEq A : List EF) {sent v : List EF} (S : EF)
    (hwh : ∀ x ∈ wh, AirDeg x.1 ∧ x.1.airDegree ≤ d) (hv : v.length = (wh.map width).sum)
    (hsent : sent.length ≤ d) :
    (lineBad (lineImage pad direction coefficients (airFinalValue wh z sc betaEq A) sent v)
      S).card ≤ d := by
  have hf := polyDeg_airFinalValue z sc betaEq A (·.1) (fun x => pad (direction + x.2)) wh
    v.zipIdx hwh (by rw [List.length_zipIdx, hv])
  beta_reduce at hf
  exact card_lineBad_le S (polyDeg_lineImage pad direction coefficients
    (airFinalValue wh z sc betaEq A) sent v hf hsent)

/-! ## The statements of a masked proof -/

section Sem
variable {V : Type} [LinearValue V] (S : LinearSem V)

/-- A statement, each value replaced by what it stands for. -/
def stmtSem (s : Statement V) : SparseStatement :=
  { totalNumVariables := s.totalNumVariables, point := s.point, isNext := s.isNext,
    values := s.values.map fun e => (e.1, S.sem e.2) }

/-- LogUp's claims, each value replaced by what it stands for. -/
def claimsSem (c : LogupClaims V) : LogupClaims EF :=
  { memoryEval := S.sem c.memoryEval, memoryAccEval := S.sem c.memoryAccEval,
    bytecodeAccEval := S.sem c.bytecodeAccEval, precompileNums := c.precompileNums.map S.sem,
    precompileDens := c.precompileDens.map S.sem, gkrPoint := c.gkrPoint,
    columnEvals := c.columnEvals.map fun known => known.map fun e => (e.1, S.sem e.2) }

theorem valuesAt_sem (evals : List (ℕ × V)) (colBase : ℕ) :
    (valuesAt evals colBase).map (fun e => (e.1, S.sem e.2))
      = valuesAt (evals.map fun e => (e.1, S.sem e.2)) colBase := by
  have h := List.map_mergeSort (r := fun a b : ℕ × V => decide (a.1 ≤ b.1))
    (s := fun a b : ℕ × EF => decide (a.1 ≤ b.1)) (f := fun e => (e.1, S.sem e.2)) (l := evals)
    (fun _ _ _ _ => rfl)
  unfold valuesAt
  rw [← h, List.map_map, List.map_map]
  exact List.map_congr_left fun _ _ => rfl

theorem indexed_sem (evals : List V) :
    indexed (evals.map S.sem) = (indexed evals).map fun e => (e.1, S.sem e.2) := by
  simp [indexed, List.zipIdx_map]

theorem tableStatements_sem (n lb : ℕ) (z sc : List EF) (off : ℕ) (x : Table × ℕ)
    (known : List (ℕ × V)) (evals : List V) :
    (tableStatements n lb z sc off x known evals).map (stmtSem S)
      = tableStatements n lb z sc off x (known.map fun e => (e.1, S.sem e.2))
        (evals.map S.sem) := by
  have hc : ∀ c : EF, (LinearValue.const c : EF) = c := fun _ => rfl
  have hE : (indexed ((evals.map S.sem).drop x.1.nColumns)).isEmpty
      = (indexed (evals.drop x.1.nColumns)).isEmpty := by
    rw [← List.map_drop, indexed_sem, List.isEmpty_map]
  unfold tableStatements
  rw [hE]
  by_cases hex : (x.1.name == "execution") = true <;>
    by_cases hne : (indexed (evals.drop x.1.nColumns)).isEmpty = true <;>
    simp [hex, hne, stmtSem, valuesAt_sem, ← indexed_sem, S.sem_const, hc, List.map_drop,
      List.map_take]

theorem stackStep_sem (n logMemory lb : ℕ) (wh : List (Table × ℕ)) (claims : LogupClaims V)
    (sc : List EF) (colEvals : List V) (s : List (Statement V) × ℕ × ℕ) (x : Table × ℕ) :
    stackStep n logMemory lb wh (claimsSem S claims) sc (colEvals.map S.sem)
        (s.1.map (stmtSem S), s.2) x
      = ((stackStep n logMemory lb wh claims sc colEvals s x).1.map (stmtSem S),
          (stackStep n logMemory lb wh claims sc colEvals s x).2) := by
  have h1 : (claims.columnEvals.map fun known => known.map fun e => (e.1, S.sem e.2)).getD
      s.2.1 [] = (claims.columnEvals.getD s.2.1 []).map fun e => (e.1, S.sem e.2) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases claims.columnEvals[s.2.1]? <;> rfl
  have h2 : ((colEvals.map S.sem).drop s.2.2).take (x.1.nColumns + x.1.nShift)
      = ((colEvals.drop s.2.2).take (x.1.nColumns + x.1.nShift)).map S.sem := by
    rw [List.map_take, List.map_drop]
  simp only [stackStep, claimsSem, h1, h2, List.map_append, tableStatements_sem]

theorem foldl_stackStep_sem (n logMemory lb : ℕ) (wh : List (Table × ℕ))
    (claims : LogupClaims V) (sc : List EF) (colEvals : List V) :
    ∀ (l : List (Table × ℕ)) (s : List (Statement V) × ℕ × ℕ),
      l.foldl (stackStep n logMemory lb wh (claimsSem S claims) sc (colEvals.map S.sem))
          (s.1.map (stmtSem S), s.2)
        = ((l.foldl (stackStep n logMemory lb wh claims sc colEvals) s).1.map (stmtSem S),
            (l.foldl (stackStep n logMemory lb wh claims sc colEvals) s).2)
  | [], _ => rfl
  | x :: l, s => by
    rw [List.foldl_cons, List.foldl_cons, stackStep_sem, foldl_stackStep_sem n logMemory lb wh
      claims sc colEvals l]

/-- **The statements of the values the forms stand for are the statements, read through what
the forms stand for.** -/
theorem globalStatements_sem (n logMemory lb : ℕ) (wh : List (Table × ℕ))
    (claims : LogupClaims V) (sc : List EF) (colEvals : List V) (pm : List EF) (pmEval : EF) :
    (globalStatements n logMemory lb wh claims sc colEvals pm pmEval).map (stmtSem S)
      = globalStatements n logMemory lb wh (claimsSem S claims) sc (colEvals.map S.sem) pm
        pmEval := by
  have h0 : firstStatements n logMemory lb (claimsSem S claims) pm pmEval
      = (firstStatements n logMemory lb claims pm pmEval).map (stmtSem S) := by
    simp only [firstStatements, stmtSem, claimsSem, List.map_cons, List.map_nil, S.sem_const]
    rfl
  rw [globalStatements_eq, globalStatements_eq, h0]
  exact (congrArg Prod.fst (foldl_stackStep_sem S n logMemory lb wh claims sc colEvals wh
    (firstStatements n logMemory lb claims pm pmEval, 0, 0))).symm

/-- What is asked of a witness, on the values the claims' forms stand for, is asked on the
forms. -/
theorem WitnessOk.of_sem {gamma : EF} {beta : List EF} {logMemory lb : ℕ}
    {wh : List (Table × ℕ)} {claims : LogupClaims V} {sc colEvals : List EF} {W : Witness}
    {ptup : Table × ℕ → ℕ → List EF}
    (h : WitnessOk LinearSem.id gamma beta logMemory lb wh (claimsSem S claims) sc colEvals W
      ptup) :
    WitnessOk S gamma beta logMemory lb wh claims sc colEvals W ptup :=
  { memory := h.memory, memoryAcc := h.memoryAcc, bytecodeAcc := h.bytecodeAcc, good := h.good,
    sized := h.sized, pnum := h.pnum, pden := h.pden, tuple := h.tuple,
    memoryEval := h.memoryEval, memoryAccEval := h.memoryAccEval,
    bytecodeAccEval := h.bytecodeAccEval,
    columnEvals := by
      have := h.columnEvals
      simp only [claimsSem, List.forall₂_map_right_iff] at this
      exact List.Forall₂.imp
        (fun x known hk (e : ℕ × V) he => hk (e.1, S.sem e.2) (List.mem_map_of_mem he)) this
    colEvals := h.colEvals }

/-- **If every statement holds of the stacked polynomial, read through what its forms stand
for, the values handed on stand for the witness's**, the witness read from the polynomial. -/
theorem stacked_witnessOk_sem {n logMemory lb : ℕ} {wh : List (Table × ℕ)}
    {claims : LogupClaims V} {sc pm : List EF} {colForms : List V} {pmEval : EF} {P : List EF}
    (gamma : EF) {beta : List EF} (hbeta : beta.length = 4) (hts : wh.map (·.1) = tables)
    (hall : ∀ st ∈ globalStatements n logMemory lb wh claims sc colForms pm pmEval,
      (stmtSem S st).Holds P)
    (hlen : colForms.length = (wh.map width).sum)
    (hce : claims.columnEvals.length = wh.length)
    (hmem : logMemory ≤ claims.gkrPoint.length) (hlb : lb ≤ claims.gkrPoint.length)
    (hh : ∀ x ∈ wh, x.2 ≤ claims.gkrPoint.length ∧ x.2 ≤ sc.length) :
    let W := stackedWitness P gamma (evalEq beta) logMemory lb wh
    WitnessOk S gamma beta logMemory lb wh claims sc (colForms.map S.sem) W fun x r =>
      busTuple x.1 ((List.range x.1.nColumns).map fun i => ((W.table x.1.name).cols i).getD r 0)
        ((List.range x.1.nShift).map fun i => ((W.table x.1.name).next i).getD r 0) := by
  intro W
  refine WitnessOk.of_sem S (stacked_witnessOk (n := n) (pm := pm) (pmEval := pmEval) gamma hbeta
    hts (fun st hst => ?_)
    (by rw [List.length_map]; exact hlen) (by simpa [claimsSem] using hce) hmem hlb hh)
  rw [← globalStatements_sem] at hst
  obtain ⟨st', hst', rfl⟩ := List.mem_map.mp hst
  exact hall st' hst'

end Sem

/-- **The masked argument on the stacked polynomial is sound.** If the masked LogUp's checks are
established, the checks it added hold on the pads, as do the two of the AIR's masked sumcheck and
line,
and every statement the verifier hands on to the opening holds of the polynomial `P`, read
through what its forms stand for on the pads, then the conclusion of `piop_sound_zk` holds of
the witness `P` holds, with no hypothesis left on the tables or the witness. `w` is what the
AIR's line sent, the forms handed on being the line's. -/
theorem piop_sound_stacked_zk {gamma alpha : EF} {beta : List EF}
    {logMemory : ℕ} {bytecode : List F} {wh : List (Table × ℕ)} {claims : LogupClaims Affine}
    {τ : ZkGkrTranscript} {rels : List Affine}
    (hlogup : LogupOkZk gamma beta (evalEq beta) logMemory bytecode wh claims τ rels)
    (hts : wh.map (·.1) = tables)
    -- the sizes
    (hbeta : beta.length = 4)
    (hbytecode : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    (hpad : max ((wh.map (·.2)).foldl max 0) (Nat.log2 bytecode.length - 4) ≤ logMemory)
    -- the pads, on which LogUp's checks hold
    (pad : ℕ → EF) (hzero : ∀ r ∈ rels, padEval pad r = 0)
    -- the AIR's masked sumcheck and line
    {N n D first direction : ℕ} {eps value last t : EF} {rounds : List (List EF × EF)}
    {sent w : List EF} (hD : ∀ x ∈ wh, x.1.airDegree + 1 ≤ D)
    (hN : N = (tables.map (·.nConstraints)).sum) (hn : ∀ x ∈ wh, x.2 ≤ n) (heps : eps ≠ 0)
    (hrel : eps * padEval pad (airInitialSum claims gamma (powers alpha N))
      + cubeSum n (maskFn pad first D) - value = 0)
    (hclaim : sumcheckClaim value rounds = some last) (hrounds : rounds.length = n)
    (hfinal : eps⁻¹ * (last - maskFn pad first D (rounds.map (·.2)))
      - (airFinalValue wh claims.gkrPoint (rounds.map (·.2)) (evalEq beta) (powers alpha N) w
        - Verifier.dotProduct (lineHidden pad (direction + w.length) sent)
          ((powers t (sent.length + 1)).drop 1)) = 0)
    (hlen : w.length = (wh.map width).sum)
    -- the statements
    {nv : ℕ} {pm : List EF} {pmEval : EF} {P : List EF}
    (hall : ∀ st ∈ globalStatements nv logMemory (Nat.log2 bytecode.length - 4) wh claims
        (rounds.map (·.2)) (lineForms direction (direction + w.length) sent.length
          (airFinalValue wh claims.gkrPoint (rounds.map (·.2)) (evalEq beta) (powers alpha N))
          sent t w).1 pm pmEval,
      (stmtSem (LinearSem.pads pad) st).Holds P)
    -- the order the coordinates of LogUp's point are drawn in
    (order : List ℕ) (horder : ∀ i < claims.gkrPoint.length, i ∈ order) :
    let W := stackedWitness P gamma (evalEq beta) logMemory (Nat.log2 bytecode.length - 4) wh
    PiopSoundZk pad τ gamma alpha beta logMemory bytecode wh claims rounds N D first direction
      eps last t sent w W (fun x r => busTuple x.1
        ((List.range x.1.nColumns).map fun i => ((W.table x.1.name).cols i).getD r 0)
        ((List.range x.1.nShift).map fun i => ((W.table x.1.name).next i).getD r 0)) order := by
  intro W
  have htab : ∀ x ∈ wh, x.1 ∈ tables := fun x hx => hts ▸ List.mem_map_of_mem hx
  obtain ⟨hz, _, _, hfound, _⟩ := id hlogup
  obtain ⟨hmem, hlb, hh⟩ := le_logupNVars logMemory (Nat.log2 bytecode.length - 4) wh
  rw [← hz] at hmem hlb hh
  have hsc : (rounds.map (·.2)).length = n := by simp [hrounds]
  have hnodup : (wh.map (·.1.name)).Nodup := by
    have : wh.map (·.1.name) = (wh.map (·.1)).map (·.name) := by simp
    rw [this, hts]
    exact tables_nodup
  have hW := stacked_witnessOk_sem (LinearSem.pads pad) gamma hbeta hts hall
    (by simp [lineForms, hlen]) hfound.length_eq.symm hmem hlb
    fun x hx => ⟨hh x hx, hsc ▸ hn x hx⟩
  rw [show (lineForms direction (direction + w.length) sent.length
      (airFinalValue wh claims.gkrPoint (rounds.map (·.2)) (evalEq beta) (powers alpha N))
      sent t w).1.map (LinearSem.pads pad).sem = _ from padEval_lineValues pad _ _ _ _ _ _ _]
    at hW
  exact piop_sound_zk hlogup hts
    (fun x hx => ⟨(tables_airDeg _ (htab x hx)).1, hD x hx, (tables_shape _ (htab x hx)).2.1⟩)
    hnodup (fun x hx => (tables_shape _ (htab x hx)).2.2.1) hbeta hbytecode hpad pad hzero hN
    hn heps hrel hclaim hrounds hfinal W _ hW order horder

end ZkLeanVM
