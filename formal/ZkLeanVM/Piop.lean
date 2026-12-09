module

public import ZkLeanVM.Logup.Cells
public import ZkLeanVM.Logup.Verify

@[expose] public section

/-!
# The argument on committed polynomials is sound

`piop_sound` puts LogUp, the AIR's sumcheck and the bus together, for the proof that is not
masked. The witness is the memory, the multiplicities and the tables' columns; the evaluations
the verifier hands on to the opening are taken to be the witness's (`WitnessOk`). If
`verifyLogup` returns and the AIR sumcheck's checks pass, then, no challenge being bad,

* every constraint of every table vanishes on every row, and
* the bus is balanced: for every tuple, the numerators of the cells with that tuple (the
  memory's, the bytecode's, each table's precompile bus's and lookups') add up to zero.

The challenges and what makes each bad, in the order they are drawn: `gamma` and `beta` for the
bus, the GKR's for the fractions, the coordinates of its point for each constraint, `alpha` for
the batching, the sumcheck's for the summand.
-/

namespace ZkLeanVM

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air Finset

theorem evalML_map_mul (a : EF) (T pt : List EF) :
    evalMultilinearByEvals (T.map fun x => a * x) pt = a * evalMultilinearByEvals T pt := by
  have h : (T.map fun x => a * x) = List.zipWith (fun x y => a * x + 0 * y) T T := by
    rw [List.zipWith_self]
    exact List.map_congr_left fun x _ => by ring
  rw [h, evalML_zipWith _ _ _ _ _ rfl]
  ring

theorem evalML_map_sub (g : EF) (T pt : List EF) (hT : T.length = 2 ^ pt.length) :
    evalMultilinearByEvals (T.map fun x => g - x) pt = g - evalMultilinearByEvals T pt := by
  have h : (T.map fun x => g - x) = (List.range (2 ^ pt.length)).map fun row =>
      g + (-1) * ([((1 : EF), (0 : EF), T)].map fun x => x.1 * x.2.2.getD row 0).sum := by
    rw [map_eq_range T (fun x => g - x) hT]
    exact List.map_congr_left fun row _ => by simp; ring
  rw [h, evalML_rows pt g (-1) _ (by simp [hT])]
  simp
  ring

/-- **What the argument takes of the witness**: its sizes, each table's precompile bus as the
table's first two constraints, the second the fingerprint of a tuple, and that the evaluations
handed on to the opening (at LogUp's point, and `colEvals` at the sumcheck's point `sc`) are the
witness's. -/
structure WitnessOk {V : Type} [LinearValue V] (S : LinearSem V) (gamma : EF) (beta : List EF)
    (logMemory lb : ℕ) (wh : List (Table × ℕ)) (claims : LogupClaims V) (sc colEvals : List EF)
    (W : Witness) (ptup : Table × ℕ → ℕ → List EF) : Prop where
  memory : W.memory.length = 2 ^ logMemory
  memoryAcc : W.memoryAcc.length = 2 ^ logMemory
  bytecodeAcc : W.bytecodeAcc.length = 2 ^ lb
  good : ∀ y ∈ wh, GoodTable claims.gkrPoint (W.table y.1.name) y
  sized : ∀ x ∈ wh, ColsSized (W.table x.1.name) x
  pnum : ∀ x ∈ wh, (W.table x.1.name).pnum
    = (constraintTable (evalEq beta) (W.table x.1.name) x 0).map fun a =>
        (if x.1.pushes then 1 else 0 - 1) * a
  pden : ∀ x ∈ wh, (W.table x.1.name).pden
    = (constraintTable (evalEq beta) (W.table x.1.name) x 1).map fun a => gamma - a
  tuple : ∀ x ∈ wh, ∀ r < 2 ^ x.2, (rowVals (evalEq beta) (W.table x.1.name) x.1 r).getD 1 0
    = evalMultilinearByEvals (ptup x r) beta
  memoryEval : S.sem claims.memoryEval
    = evalMultilinearByEvals W.memory (lastN claims.gkrPoint logMemory)
  memoryAccEval : S.sem claims.memoryAccEval
    = evalMultilinearByEvals W.memoryAcc (lastN claims.gkrPoint logMemory)
  bytecodeAccEval : S.sem claims.bytecodeAccEval
    = evalMultilinearByEvals W.bytecodeAcc (lastN claims.gkrPoint lb)
  columnEvals : List.Forall₂ (fun x known => ∀ e ∈ known, S.sem e.2 = evalMultilinearByEvals
    ((W.table x.1.name).cols e.1) (lastN claims.gkrPoint x.2)) wh claims.columnEvals
  colEvals : colEvals = wh.flatMap fun x =>
    flatAt (W.table x.1.name) x.1 (lastN sc x.2).reverse
      ++ nextAt (W.table x.1.name) x.1 (lastN sc x.2).reverse

/-- **From the AIR's sums to LogUp's claims.** If the sums the AIR's sumcheck is about are what the
claims say, the evaluations handed on being the witness's, then LogUp's claims are true of the
witness, and every constraint's extension vanishes at LogUp's point. -/
theorem claimsTrue_of_air {V : Type} [LinearValue V] (S : LinearSem V) {gamma : EF}
    {beta : List EF} {logMemory lb : ℕ} {wh : List (Table × ℕ)} {claims : LogupClaims V}
    {sc colEvals : List EF} {W : Witness} {ptup : Table × ℕ → ℕ → List EF}
    (hW : WitnessOk S gamma beta logMemory lb wh claims sc colEvals W ptup)
    (h2 : ∀ x ∈ wh, 2 ≤ x.1.nConstraints)
    (hpnl : claims.precompileNums.length = wh.length)
    (hpdl : claims.precompileDens.length = wh.length)
    (heq : claimed S gamma claims.precompileNums claims.precompileDens (wh.map (·.1)) 0
      = actual W.table claims.gkrPoint (evalEq beta) wh) :
    ClaimsTrue S claims.gkrPoint W logMemory lb wh claims
      ∧ ∀ (i : ℕ) (x : Table × ℕ), wh[i]? = some x → ∀ k, 2 ≤ k → k < x.1.nConstraints →
        evalMultilinearByEvals (constraintTable (evalEq beta) (W.table x.1.name) x k)
          (lastN claims.gkrPoint x.2) = 0 := by
  obtain ⟨_, _, _, hgood, _, hpnum, hpden, _, hmemEval, haccEval, hbaccEval, hcolEval, _⟩ := hW
  have hheight : ∀ x ∈ wh, x.2 ≤ claims.gkrPoint.length := fun x hx => (hgood x hx).height
  have hfacts := claimed_eq_actual S W.table claims.gkrPoint (evalEq beta) wh 0 h2 heq
  have hCT : ∀ x ∈ wh, ∀ k, (constraintTable (evalEq beta) (W.table x.1.name) x k).length
      = 2 ^ (lastN claims.gkrPoint x.2).length := fun x hx k => by
    simp [constraintTable, length_lastN (hheight x hx)]
  refine ⟨?_, fun i x hi => (hfacts i x hi).2.2⟩
  exact
    { memoryAcc := haccEval, memory := hmemEval, bytecodeAcc := hbaccEval, columns := hcolEval
      pnums := by
        refine List.forall₂_iff_get.mpr ⟨by simp [hpnl], fun i h1 h2 => ?_⟩
        have hx : wh[i] ∈ wh := List.getElem_mem h1
        have hi : i < claims.precompileNums.length := by simpa using h2
        have hf := (hfacts i wh[i] (List.getElem?_eq_getElem h1)).1
        rw [zero_add, List.getElem?_eq_getElem hi] at hf
        simp only [List.get_eq_getElem, List.getElem_map]
        rw [hpnum _ hx, evalML_map_mul, ← hf, ← mul_assoc]
        cases wh[i].1.pushes <;> simp
      pdens := by
        refine List.forall₂_iff_get.mpr ⟨by simp [hpdl], fun i h1 h2 => ?_⟩
        have hx : wh[i] ∈ wh := List.getElem_mem h1
        have hi : i < claims.precompileDens.length := by simpa using h2
        have hf := (hfacts i wh[i] (List.getElem?_eq_getElem h1)).2.1
        rw [zero_add, List.getElem?_eq_getElem hi] at hf
        simp only [List.get_eq_getElem, List.getElem_map]
        rw [hpden _ hx, evalML_map_sub _ _ _ (hCT _ hx 1), ← hf]
        simp }

/-- **What the argument shows**, `τ` the GKR transcript read and drawn: unless a challenge is
bad (one of the sumcheck's, `alpha`, one of the GKR's; then a coordinate of LogUp's point for a
constraint; `gamma` or one of `beta` for the bus), every constraint of every table vanishes on
every row, and the bus is balanced. -/
def PiopSoundFor (τ : GkrTranscript) (gamma alpha : EF) (beta : List EF) (logMemory : ℕ) (bytecode : List F)
    (wh : List (Table × ℕ)) (claims : LogupClaims EF) (rounds : List (List EF × EF)) (N D : ℕ)
    (W : Witness) (ptup : Table × ℕ → ℕ → List EF) (order : List ℕ) : Prop :=
  let lb := Nat.log2 bytecode.length - 4
  let lbPad := max lb (((sortTablesByHeight wh).head?.map (·.2)).getD 0)
  let sorted := sortTablesByHeight wh
  let z := claims.gkrPoint
  let nums := allNums W logMemory lb lbPad z.length sorted
  let dens := allDens gamma (evalEq beta) W logMemory lb lbPad z.length bytecode sorted
  let real : List (EF × List EF) :=
    (allCells W ptup logMemory lb lbPad z.length bytecode sorted).filterMap id
  SumcheckAvoids D (fun pt => summand W.table z (evalEq beta) (powers alpha N) wh 0 pt.reverse) []
        rounds →
      alpha ∉ coeffsBad
        (claimed LinearSem.id gamma claims.precompileNums claims.precompileDens tables 0)
        (actual W.table z (evalEq beta) wh) →
      τ.Avoids (nums, dens) →
      (∀ x ∈ wh, ∀ k, 2 ≤ k → k < x.1.nConstraints →
          DrawAvoids (fun z' => evalMultilinearByEvals
            (constraintTable (evalEq beta) (W.table x.1.name) x k) (lastN z' x.2)) z [] order →
          ∀ r < 2 ^ x.2, (rowVals (evalEq beta) (W.table x.1.name) x.1 r).getD k 0 = 0)
        ∧ (gamma ∉ busGammaBad (fun i : Fin real.length => real[i].1) (fun i => real[i].2)
              beta.length →
            BusAvoids (fun i : Fin real.length => real[i].1) (fun i => real[i].2) gamma []
              beta →
            Balanced real)

/-- **What the argument shows**: the GKR's checks passed on some transcript, and what
`PiopSoundFor` says of it. -/
def PiopSound (gamma alpha : EF) (beta : List EF) (logMemory : ℕ) (bytecode : List F)
    (wh : List (Table × ℕ)) (claims : LogupClaims EF) (rounds : List (List EF × EF)) (N D : ℕ)
    (W : Witness) (ptup : Table × ℕ → ℕ → List EF) (order : List ℕ) : Prop :=
  ∃ τ : GkrTranscript, (∃ num den, gkrVerify τ = some (0, claims.gkrPoint, num, den)) ∧
    PiopSoundFor τ gamma alpha beta logMemory bytecode wh claims rounds N D W ptup order

/-- **The argument on committed polynomials is sound**, from what the LogUp verifier's checks
establish. -/
theorem piop_sound_for {gamma alpha : EF} {beta : List EF} {logMemory : ℕ}
    {bytecode : List F} {wh : List (Table × ℕ)} {claims : LogupClaims EF} {τ : GkrTranscript}
    (hlogup : LogupOk gamma beta (evalEq beta) logMemory bytecode wh claims τ)
    -- the tables
    (hts : wh.map (·.1) = tables) {D : ℕ}
    (hair : ∀ x ∈ wh, AirDeg x.1 ∧ x.1.airDegree + 1 ≤ D ∧ 2 ≤ x.1.nConstraints)
    (hnodup : (wh.map (·.1.name)).Nodup)
    (hcols : ∀ x ∈ wh, ∀ b ∈ x.1.buses.tail, b.cols.length ≤ 15)
    -- the sizes
    (hbeta : beta.length = 4)
    (hbytecode : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    (hpad : max ((wh.map (·.2)).foldl max 0) (Nat.log2 bytecode.length - 4) ≤ logMemory)
    -- the AIR's sumcheck
    {N n : ℕ} {rounds : List (List EF × EF)} {value : EF} {colEvals : List EF}
    (hN : N = (tables.map (·.nConstraints)).sum) (hn : ∀ x ∈ wh, x.2 ≤ n)
    (hclaim : sumcheckClaim (airInitialSum claims gamma (powers alpha N)) rounds = some value)
    (hrounds : rounds.length = n)
    (hfinal : airFinalValue wh claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
      (powers alpha N) colEvals = value)
    -- the witness
    (W : Witness) (ptup : Table × ℕ → ℕ → List EF)
    (hW : WitnessOk LinearSem.id gamma beta logMemory (Nat.log2 bytecode.length - 4) wh claims
      (rounds.map (·.2)) colEvals W ptup)
    -- the order the coordinates of LogUp's point are drawn in
    (order : List ℕ) (horder : ∀ i < claims.gkrPoint.length, i ∈ order) :
    PiopSoundFor τ gamma alpha beta logMemory bytecode wh claims rounds N D W ptup order := by
  unfold PiopSoundFor
  intro lb lbPad sorted z nums dens real
  obtain ⟨hmem, hacc, hbacc, hgood, hsized, hpnum, hpden, hptup, -, -, -, -, hcolEvals⟩ := id hW
  obtain ⟨hlen, hpnl, hpdl, hfound, hverify⟩ := hlogup
  intro hsc halpha hτ
  have hheight : ∀ x ∈ wh, x.2 ≤ z.length := fun x hx => (hgood x hx).height
  have h2 : ∀ t ∈ tables, 2 ≤ t.nConstraints := by
    rw [← hts]
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact (hair x hx).2.2
  -- the AIR's sumcheck: the sums are what the claims say
  have heq := air_sound W.table z (evalEq beta) h2 hts
    (fun x hx => ⟨(hair x hx).1, (hair x hx).2.1, hsized x hx, hn x hx, hheight x hx⟩)
    hN hclaim hrounds hfinal hcolEvals hsc halpha
  rw [← hts] at heq
  obtain ⟨htrue, hfacts⟩ := claimsTrue_of_air LinearSem.id hW (fun x hx => (hair x hx).2.2) hpnl
    hpdl heq
  -- so the fractions add up to zero
  have hok := layoutOk_of z hlen hpad hmem hacc hbacc hnodup hgood
  have hperm : sorted.Perm wh := List.mergeSort_perm _ _
  obtain ⟨hdenNZ, hsum⟩ := fractions_sound hverify hok hperm hbeta hbytecode htrue hfound hτ
  refine ⟨fun x hx k hk hkn hav r hr => ?_, fun hgamma hbetaAv => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    exact constraint_rows z (evalEq beta) (W.table x.1.name) (hheight x hx) order horder
      (hfacts i x hi k hk hkn) hav r hr
  · exact fractions_balanced gamma W ptup hbeta hbytecode hacc hbacc
      (fun x hx => by rw [hpnum x (hperm.subset hx)]; simp [constraintTable])
      (fun x hx => ⟨by rw [hpden x (hperm.subset hx)]; simp [constraintTable],
        fun row hrow => by
          rw [hpden x (hperm.subset hx), ← hptup x (hperm.subset hx) row hrow]
          simp [constraintTable, List.getD, hrow]⟩)
      (fun x hx => hcols x (hperm.subset hx)) hdenNZ hsum hgamma hbetaAv

variable {m : Type → Type} [Monad m] [MonadSupport m] (π : List F → m (List F))

/-- **The argument on committed polynomials is sound.** -/
theorem piop_sound (hπ : PermWF π) {gamma alpha : EF} {beta : List EF} {logMemory : ℕ}
    {bytecode : List F} {wh : List (Table × ℕ)} {s s' : State} {claims : LogupClaims EF}
    (h : Ret (verifyLogup π gamma beta (evalEq beta) logMemory bytecode wh) s claims s')
    (hs : WF s)
    -- the tables
    (hts : wh.map (·.1) = tables) (hshape : ∀ x ∈ wh, TableShape x.1) {D : ℕ}
    (hair : ∀ x ∈ wh, AirDeg x.1 ∧ x.1.airDegree + 1 ≤ D ∧ 2 ≤ x.1.nConstraints)
    (hnodup : (wh.map (·.1.name)).Nodup)
    (hcols : ∀ x ∈ wh, ∀ b ∈ x.1.buses.tail, b.cols.length ≤ 15)
    -- the sizes
    (hbeta : beta.length = 4)
    (hbytecode : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    (hpad : max ((wh.map (·.2)).foldl max 0) (Nat.log2 bytecode.length - 4) ≤ logMemory)
    -- the AIR's sumcheck
    {N n : ℕ} {rounds : List (List EF × EF)} {value : EF} {colEvals : List EF}
    (hN : N = (tables.map (·.nConstraints)).sum) (hn : ∀ x ∈ wh, x.2 ≤ n)
    (hclaim : sumcheckClaim (airInitialSum claims gamma (powers alpha N)) rounds = some value)
    (hrounds : rounds.length = n)
    (hfinal : airFinalValue wh claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
      (powers alpha N) colEvals = value)
    -- the witness
    (W : Witness) (ptup : Table × ℕ → ℕ → List EF)
    (hW : WitnessOk LinearSem.id gamma beta logMemory (Nat.log2 bytecode.length - 4) wh claims
      (rounds.map (·.2)) colEvals W ptup)
    -- the order the coordinates of LogUp's point are drawn in
    (order : List ℕ) (horder : ∀ i < claims.gkrPoint.length, i ∈ order) :
    PiopSound gamma alpha beta logMemory bytecode wh claims rounds N D W ptup order := by
  obtain ⟨hlen, hpnl, hpdl, hfound, τ, hverify⟩ := ret_verifyLogup π hπ h hs hshape
  exact ⟨τ, ⟨_, _, hverify⟩, piop_sound_for ⟨hlen, hpnl, hpdl, hfound, hverify⟩ hts hair hnodup
    hcols hbeta hbytecode hpad hN hn hclaim hrounds hfinal W ptup hW order horder⟩

end ZkLeanVM
