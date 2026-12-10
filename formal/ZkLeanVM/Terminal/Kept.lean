module

public import ZkLeanVM.Terminal.Sound
public import ZkLeanVM.Fs.Cand

@[expose] public section

/-!
# Polynomials committed words are close to, through a terminal run

The terminal's soundness (`terminal_valid_for`) asks that no challenge of a run be bad for the
witness three polynomials hold (`GoodT`). Here each condition of `GoodT` as a property kept
challenge by challenge, with the count of the values that break it: the bus's cells do not depend
on the challenges (`tReal_eq`) and are at most `2^30`; each constraint's extension is affine in
each coordinate of the sumcheck's `eq` point, drawn first coordinate first (`EqKept`); two tables
that differ keep differing at a point (`NeKept`). And all kept give `GoodT` (`goodT_of_kept`).
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Logup ZkLeanVM.Vm
open ZkLeanVM.Fs (allCells_congr stackedWitness_indep allCells_tuple lastN_affine GammaOk BetaKept
  bus_transport wh3_mem_tables sorted_mem_tables SumcheckKept sumcheckKept_done MleKept
  mleKept_nil mleKept_snoc mleKept_done card_mleBad_le DrawKept drawKept_nil drawKept_cons
  drawKept_done exists_bad_imp exists_bad_all)

/-! ## The bus's cells -/

/-- **The bus's cells the execution's polynomial and a bytecode hold**: they are fixed before any
challenge is drawn. -/
noncomputable def tReal (P : List EF) (bc : List F) (logMemory lb : ℕ) (wh : List (Table × ℕ)) :
    List (EF × List EF) :=
  (allCells (stackedWitness P 0 [] logMemory lb wh) (ptup (stackedWitness P 0 [] logMemory lb wh))
    logMemory lb 0 0 bc (sortTablesByHeight wh)).filterMap id

theorem tReal_eq (P : List EF) (bc : List F) (logMemory lb : ℕ) {wh : List (Table × ℕ)}
    (hts : ∀ x ∈ wh, x.1 ∈ tables) (gamma : EF) (betaEq : List EF) :
    (allCells (stackedWitness P gamma betaEq logMemory lb wh)
      (ptup (stackedWitness P gamma betaEq logMemory lb wh)) logMemory lb 0 0 bc
      (sortTablesByHeight wh)).filterMap id = tReal P bc logMemory lb wh :=
  congrArg (List.filterMap id) (allCells_congr
    (W := stackedWitness P gamma betaEq logMemory lb wh)
    (W' := stackedWitness P 0 [] logMemory lb wh) rfl rfl rfl
    (stackedWitness_indep P _ _ _ _ _ _ hts) _ _ _ _ _ _)

theorem tReal_tuple (P : List EF) {bc : List F} (logMemory : ℕ) {lb : ℕ} (he hx hp : ℕ)
    (hbc : bc.length = 2 ^ (lb + 4)) :
    ∀ c ∈ tReal P bc logMemory lb (wh3 he hx hp), c.2.length = 16 := by
  intro c hc
  obtain ⟨o, ho, hoc⟩ := List.mem_filterMap.mp hc
  rw [id] at hoc
  subst hoc
  exact allCells_tuple hbc (fun x hx' => sorted_mem_tables hx') c ho

/-- The cells are at most the memory's, the bytecode's and the tables' interactions. -/
theorem length_tReal_le (P : List EF) (bc : List F) (logMemory lb he hx hp : ℕ) :
    (tReal P bc logMemory lb (wh3 he hx hp)).length ≤ 2 ^ logMemory + 2 ^ lb
      + ((wh3 he hx hp).map fun (t, h) => t.nBusInteractions * 2 ^ h).foldl (· + ·) 0 := by
  have hperm : (sortTablesByHeight (wh3 he hx hp)).Perm (wh3 he hx hp) := List.mergeSort_perm _ _
  have hT : ∀ x ∈ sortTablesByHeight (wh3 he hx hp),
      (tableCells (ptup (stackedWitness P 0 [] logMemory lb (wh3 he hx hp)) x) x
        ((stackedWitness P 0 [] logMemory lb (wh3 he hx hp)).table x.1.name)).length
        = x.1.nBusInteractions * 2 ^ x.2 := by
    intro x hx'
    rw [(tables_shape _ (sorted_mem_tables hx')).2.2.2, tableCells, List.length_append,
      List.length_map, List.length_range, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
      smul_eq_mul]
    ring
  have hsum : ((sortTablesByHeight (wh3 he hx hp)).flatMap fun x =>
      tableCells (ptup (stackedWitness P 0 [] logMemory lb (wh3 he hx hp)) x) x
        ((stackedWitness P 0 [] logMemory lb (wh3 he hx hp)).table x.1.name)).length
      = ((wh3 he hx hp).map fun (t, h) => t.nBusInteractions * 2 ^ h).foldl (· + ·) 0 := by
    rw [List.length_flatMap, ← List.sum_eq_foldl, ← (hperm.map _).sum_eq]
    exact congrArg List.sum (List.map_congr_left fun x hx' => hT x hx')
  rw [← hsum]
  unfold tReal allCells
  simp only [List.filterMap_append, filterMap_replicate_none, List.append_nil,
    List.length_append]
  have h1 : ((memoryCells (stackedWitness P 0 [] logMemory lb (wh3 he hx hp))
      logMemory).filterMap id).length ≤ 2 ^ logMemory :=
    (List.length_filterMap_le _ _).trans (by simp [memoryCells])
  have h2 : ((bytecodeCells (stackedWitness P 0 [] logMemory lb (wh3 he hx hp)) bc
      lb).filterMap id).length ≤ 2 ^ lb :=
    (List.length_filterMap_le _ _).trans (by simp [bytecodeCells])
  have h3 := List.length_filterMap_le id ((sortTablesByHeight (wh3 he hx hp)).flatMap fun x =>
      tableCells (ptup (stackedWitness P 0 [] logMemory lb (wh3 he hx hp)) x) x
        ((stackedWitness P 0 [] logMemory lb (wh3 he hx hp)).table x.1.name))
  omega

/-- **The bus has at most `2^30` cells**, of the sizes the verifier allows. -/
theorem length_tReal_le_pow (P : List EF) (bc : List F) {logMemory lb he hx hp : ℕ}
    (hlm : logMemory ≤ 26) (hlb : lb ≤ 22) (hhe : he ≤ 26) (hhx : hx ≤ 22) (hhp : hp ≤ 22) :
    (tReal P bc logMemory lb (wh3 he hx hp)).length ≤ 2 ^ 30 := by
  have two : 0 < 2 := by norm_num
  have h1 : 2 ^ logMemory ≤ 2 ^ 26 := Nat.pow_le_pow_right two hlm
  have h2 : 2 ^ lb ≤ 2 ^ 22 := Nat.pow_le_pow_right two hlb
  have h4 : 2 ^ he ≤ 2 ^ 26 := Nat.pow_le_pow_right two hhe
  have h5 : 2 ^ hx ≤ 2 ^ 22 := Nat.pow_le_pow_right two hhx
  have h6 : 2 ^ hp ≤ 2 ^ 22 := Nat.pow_le_pow_right two hhp
  have e1 : executionTable.nBusInteractions = 5 := by decide
  have e2 : extensionTable.nBusInteractions = 16 := by decide
  have e3 : poseidonTable.nBusInteractions = 33 := by decide
  have := length_tReal_le P bc logMemory lb he hx hp
  simp only [wh3, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, e1, e2, e3]
    at this ⊢
  norm_num at h1 h2 h4 h5 h6 this ⊢
  omega

/-! ## The constraints' extensions -/

/-- Each constraint's extension, as a function of the sumcheck's `eq` point. -/
noncomputable def consFs (tw : String → TableWitness) (gamma : EF) (betaEq : List EF)
    (secs : List Section) : List (List EF → EF) :=
  secs.flatMap fun s => (List.range s.nConstraints).map fun k z' =>
    evalMultilinearByEvals (constraintTable betaEq (tw s.name) (s.consTable gamma, s.logRows) k)
      (lastN z' s.logRows)

theorem consFs_affine (tw : String → TableWitness) (gamma : EF) (betaEq : List EF)
    (secs : List Section) : ∀ f ∈ consFs tw gamma betaEq secs, ∀ pre suf : List EF,
      ∃ a b : EF, ∀ c, f (pre ++ c :: suf) = a + b * c := by
  intro f hf pre suf
  simp only [consFs, List.mem_flatMap, List.mem_map] at hf
  obtain ⟨s, _, k, _, rfl⟩ := hf
  exact lastN_affine _ _ pre suf

theorem mem_consFs (tw : String → TableWitness) (gamma : EF) (betaEq : List EF)
    {secs : List Section} {s : Section} (hs : s ∈ secs) {k : ℕ} (hk : k < s.nConstraints) :
    (fun z' => evalMultilinearByEvals
      (constraintTable betaEq (tw s.name) (s.consTable gamma, s.logRows) k) (lastN z' s.logRows))
      ∈ consFs tw gamma betaEq secs := by
  simp only [consFs, List.mem_flatMap, List.mem_map]
  exact ⟨s, hs, k, List.mem_range.mpr hk, rfl⟩

theorem length_consFs (tw : String → TableWitness) (gamma : EF) (betaEq : List EF)
    (secs : List Section) :
    (consFs tw gamma betaEq secs).length = (secs.map (·.nConstraints)).sum := by
  simp [consFs, List.length_flatMap]

/-! ## A point drawn first coordinate first -/

/-- No coordinate of the point drawn so far is bad for `f`: `pre` holds those drawn, of `n`. -/
def EqKept (f : List EF → EF) (n : ℕ) (pre : List EF) : Prop :=
  DrawKept f (List.range' 0 n) (pre ++ List.replicate (n - pre.length) 0)
    (List.range pre.length).reverse (List.range' pre.length (n - pre.length))

theorem eqKept_nil (f : List EF → EF) (n : ℕ) : EqKept f n [] :=
  drawKept_nil f _ _

theorem eqKept_step {f : List EF → EF}
    (hf : ∀ pre suf : List EF, ∃ a b : EF, ∀ c, f (pre ++ c :: suf) = a + b * c) {n : ℕ}
    {pre : List EF} (hpre : pre.length < n) (h : EqKept f n pre) :
    ∃ S : Finset EF, S.card ≤ 1 ∧ ∀ c ∉ S, EqKept f n (pre ++ [c]) := by
  have hnot : pre.length ∉ (List.range pre.length).reverse := by simp
  refine ⟨_, card_drawBad_le hf (pre ++ List.replicate (n - pre.length) 0)
    (by rw [List.length_append, List.length_replicate]; omega) hnot, fun c hc => ?_⟩
  unfold EqKept at h ⊢
  obtain ⟨m, hm⟩ : ∃ m, n - pre.length = m + 1 := ⟨n - pre.length - 1, by omega⟩
  have hm' : n - (pre ++ [c]).length = m := by rw [List.length_append, List.length_singleton]; omega
  rw [hm, List.range'_succ] at h
  have := drawKept_cons h hnot (by rw [← hm]; exact hc)
  rw [hm', List.length_append, List.length_singleton, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append]
  have hset : (pre ++ List.replicate (m + 1) 0).set pre.length c
      = pre ++ [c] ++ List.replicate m 0 := by
    rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.replicate_succ, List.set_cons_zero,
      List.append_assoc, List.singleton_append]
  rwa [hset] at this

theorem eqKept_done {f : List EF → EF} {n : ℕ} {pre : List EF} (hl : pre.length = n)
    (h : EqKept f n pre) : DrawAvoids f pre [] (List.range n) := by
  unfold EqKept at h
  rw [hl, Nat.sub_self, List.replicate_zero, List.append_nil, List.range'_zero] at h
  rw [List.range_eq_range']
  exact drawKept_done h

/-! ## Two tables at a point -/

/-- No coordinate of the point drawn so far makes two tables equal, if they differ. -/
def NeKept (A B pre : List EF) : Prop := A ≠ B → MleKept A B pre

theorem neKept_nil (A B : List EF) : NeKept A B [] := fun h => mleKept_nil h

theorem neKept_step {A B pre : List EF} {n : ℕ} (hA : A.length = 2 ^ n) (hB : B.length = 2 ^ n)
    (hpre : pre.length < n) (h : NeKept A B pre) :
    ∃ S : Finset EF, S.card ≤ 1 ∧ ∀ c ∉ S, NeKept A B (pre ++ [c]) :=
  exists_bad_imp fun hne => ⟨_, card_mleBad_le hA hB hpre (h hne),
    fun _ hc => mleKept_snoc (h hne) hc⟩

/-! ## All kept give `GoodT` -/

/-- **No challenge of a terminal run is bad for three polynomials**, each condition kept round
by round. -/
theorem goodT_of_kept {P Q H : List EF} {gamma alpha weight : EF}
    {beta eqPoint publicPoint regionPoint : List EF} {logMemory lb fixedOffset he hx hp : ℕ}
    {bytecode : List F} {secs : List Section} {rounds : List (List EF × EF)}
    {publicInput : List F} {region : Region} (hbeta : beta.length = 4)
    (hγ : GammaOk (tReal P bytecode logMemory lb (wh3 he hx hp)) gamma)
    (hβ : BetaKept (tReal P bytecode logMemory lb (wh3 he hx hp)) gamma beta)
    (heq : ∀ f ∈ consFs (groupedWitness P Q H beta logMemory lb fixedOffset (wh3 he hx hp) secs)
      gamma (evalEq beta) secs, EqKept f eqPoint.length eqPoint)
    (hα : alpha ∉ coeffsBad
      (actual (groupedWitness P Q H beta logMemory lb fixedOffset (wh3 he hx hp) secs) eqPoint
        (evalEq beta) (consTables gamma (secs.map fun s => (s, []))))
      (List.replicate (actual (groupedWitness P Q H beta logMemory lb fixedOffset (wh3 he hx hp)
        secs) eqPoint (evalEq beta) (consTables gamma (secs.map fun s => (s, [])))).length 0))
    (hw : weight ∉ weightBad
      (Verifier.dotProduct (powers alpha ((secs.map (·.nConstraints)).foldl (· + ·) 0))
        (actual (groupedWitness P Q H beta logMemory lb fixedOffset (wh3 he hx hp) secs) eqPoint
          (evalEq beta) (consTables gamma (secs.map fun s => (s, [])))))
      (balance (groupedWitness P Q H beta logMemory lb fixedOffset (wh3 he hx hp) secs) gamma
        (evalEq beta) (secs.map fun s => (s, []))))
    (hsc : SumcheckKept 11 (fun pt => groupedSummand
      (groupedWitness P Q H beta logMemory lb fixedOffset (wh3 he hx hp) secs) gamma (evalEq beta)
      eqPoint (powers alpha ((secs.map (·.nConstraints)).foldl (· + ·) 0)) weight eqPoint.length
      (secs.map fun s => (s, [])) pt.reverse) eqPoint.length rounds)
    (hrounds : rounds.length = eqPoint.length)
    (hpm : NeKept (blockAt P 3 0) (publicInput.map EF.ofBase) publicPoint)
    (hpml : publicPoint.length = 3)
    (hrg : NeKept (blockAt P regionPoint.length (region.start / region.values.length))
      (region.values.map EF.ofBase) regionPoint) :
    GoodT P Q H gamma alpha weight beta eqPoint logMemory lb fixedOffset bytecode (wh3 he hx hp)
      secs rounds publicPoint regionPoint publicInput region := by
  unfold GoodT
  dsimp only
  refine ⟨sumcheckKept_done hsc hrounds, hw, hα,
    fun s hs k hk => eqKept_done rfl (heq _ (mem_consFs _ _ _ hs hk)),
    bus_transport (tReal_eq P bytecode logMemory lb (fun _ h => wh3_mem_tables h) _ _) hγ hβ hbeta,
    ?_, fun hne => mleKept_done (hrg hne)⟩
  rw [hpml]
  exact fun hne => mleKept_done (hpm hne)

end ZkLeanVM.Terminal
