module

public import ZkLeanVM.Fs.Kept

@[expose] public section

/-!
# A polynomial a committed word is close to, through a run

The soundness theorem (`run_valid_for`) asks that no challenge of a run be bad for the witness a
polynomial holds (`Good`). Here, for a polynomial fixed before the challenges are drawn: the
bus's cells it holds do not depend on the challenges (`candReal_eq`), their tuples have 16
entries, the fractions' tables have the GKR's length, and each constraint's extension is affine
in each coordinate of LogUp's point. These are what the counts of bad challenges take.
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air ZkLeanVM.Vm

/-! ## The bus's cells do not depend on the challenges -/

/-- A table's first constraint, the precompile bus's multiplicity, does not read `betaEq`. -/
theorem constraint0_indep {t : Table} (ht : t ∈ tables) (f n b b' : List EF) :
    (t.constraints f n b).getD 0 0 = (t.constraints f n b').getD 0 0 := by
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [busMult_eq f n b ⟨_, (Exec.constraints_eq f n b).symm⟩,
      busMult_eq f n b' ⟨_, (Exec.constraints_eq f n b').symm⟩]
  · rw [busMult_eq f n b (ext_bus f n b), busMult_eq f n b' (ext_bus f n b')]
  · rw [busMult_eq f n b (pos_bus f n b), busMult_eq f n b' (pos_bus f n b')]

/-- The columns and the precompile numerators the stacked polynomial holds do not depend on the
challenges. -/
theorem stackedWitness_indep (P : List EF) (g g' : EF) (b b' : List EF) (lm lb : ℕ)
    {wh : List (Table × ℕ)} (hts : ∀ x ∈ wh, x.1 ∈ tables) (name : String) :
    ((stackedWitness P g b lm lb wh).table name).cols
        = ((stackedWitness P g' b' lm lb wh).table name).cols
      ∧ ((stackedWitness P g b lm lb wh).table name).next
        = ((stackedWitness P g' b' lm lb wh).table name).next
      ∧ ((stackedWitness P g b lm lb wh).table name).pnum
        = ((stackedWitness P g' b' lm lb wh).table name).pnum := by
  simp only [stackedWitness]
  cases hfind : wh.find? (·.1.name == name) with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some x =>
    refine ⟨rfl, rfl, ?_⟩
    have hx : x.1 ∈ tables := hts x (List.mem_of_find?_eq_some hfind)
    simp only [constraintTable, rowVals, List.map_map]
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp]
    rw [constraint0_indep hx]

/-- The cells of two witnesses with the same columns and numerators. -/
theorem allCells_congr {W W' : Witness} (hm : W.memory = W'.memory)
    (hma : W.memoryAcc = W'.memoryAcc) (hba : W.bytecodeAcc = W'.bytecodeAcc)
    (ht : ∀ name, (W.table name).cols = (W'.table name).cols
      ∧ (W.table name).next = (W'.table name).next ∧ (W.table name).pnum = (W'.table name).pnum)
    (lm lb lbPad n : ℕ) (bc : List F) (sorted : List (Table × ℕ)) :
    allCells W (ptup W) lm lb lbPad n bc sorted = allCells W' (ptup W') lm lb lbPad n bc sorted := by
  have hT : ∀ x : Table × ℕ, tableCells (ptup W x) x (W.table x.1.name)
      = tableCells (ptup W' x) x (W'.table x.1.name) := by
    intro x
    obtain ⟨hc, hn, hp⟩ := ht x.1.name
    simp only [tableCells, ptup, flatRow, nextRow, hc, hn, hp]
  simp only [allCells, memoryCells, bytecodeCells, hm, hma, hba, hT]

/-- **The execution a polynomial holds**: the memory and the execution table's rows it stacks,
of the sizes given. -/
def execOf (Pol : List EF) (logMemory lb he hx hp : ℕ) : Execution :=
  (traceOf (stackedWitness Pol 0 [] logMemory lb (wh3 he hx hp)) logMemory lb he hx hp).execution

/-- The execution does not depend on the challenges. -/
theorem execOf_eq (Pol : List EF) (gamma : EF) (betaEq : List EF) (logMemory lb he hx hp : ℕ) :
    (traceOf (stackedWitness Pol gamma betaEq logMemory lb (wh3 he hx hp)) logMemory lb he hx
      hp).execution = execOf Pol logMemory lb he hx hp := by
  have hts : (wh3 he hx hp).map (·.1) = tables := rfl
  have hc := (stackedWitness_indep Pol gamma 0 betaEq [] logMemory lb (wh := wh3 he hx hp)
    (fun _ h => hts ▸ List.mem_map_of_mem h) "execution").1
  simp only [execOf, Trace.execution, traceOf, flatRow, hc]
  rfl

/-- The five values in the first padded read of a proof. -/
structure ZkHeader where
  invRate : F
  memory : F
  execution : F
  extension : F
  poseidon : F

namespace ZkHeader

def cells (d : ZkHeader) : List F :=
  [d.invRate, d.memory, d.execution, d.extension, d.poseidon]

/-- Check the logarithms before forming any powers of two from untrusted input. -/
def bounded (d : ZkHeader) (lb : ℕ) : Bool :=
  decide (lb ≤ 22 ∧ (16 ≤ d.memory.val ∧ d.memory.val ≤ 26) ∧
    (8 ≤ d.execution.val ∧ d.execution.val ≤ 26) ∧
    (8 ≤ d.extension.val ∧ d.extension.val ≤ 22) ∧
    (8 ≤ d.poseidon.val ∧ d.poseidon.val ≤ 22))

def recover (d : ZkHeader) (lb : ℕ) (pol : List EF) : Execution :=
  execOf pol d.memory.val lb d.execution.val d.extension.val d.poseidon.val

end ZkHeader

/-! ## A cell's tuple has 16 entries -/

theorem length_pad16 {data : List EF} (h : data.length ≤ 15) (ds : EF) :
    (pad16 data ds).length = 16 := by
  simp only [pad16, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem length_columnsAt (bus : Bus) (i : ℕ) : (bus.columnsAt i).length = bus.cols.length := by
  unfold Bus.columnsAt
  split <;> simp_all

theorem mem_busTerms {buses : List Bus} {y : Bus × ℕ} (h : y ∈ busTerms buses) : y.1 ∈ buses := by
  simp only [busTerms, List.mem_flatMap, List.mem_map] at h
  obtain ⟨bus, hb, i, _, rfl⟩ := h
  exact hb

theorem allCells_tuple {W : Witness} {lm lb lbPad n : ℕ} {bc : List F}
    {sorted : List (Table × ℕ)} (hbc : bc.length = 2 ^ (lb + 4))
    (hsorted : ∀ x ∈ sorted, x.1 ∈ tables) :
    ∀ c, some c ∈ allCells W (ptup W) lm lb lbPad n bc sorted → c.2.length = 16 := by
  intro c hc
  simp only [allCells, List.mem_append, List.mem_replicate, memoryCells, bytecodeCells,
    List.mem_map, List.mem_range, List.mem_flatMap, tableCells, reduceCtorEq, and_false, or_false,
    Option.some.injEq] at hc
  rcases hc with ((⟨row, _, rfl⟩ | ⟨row, hrow, rfl⟩) | ⟨x, hx, (⟨row, _, rfl⟩ | ⟨y, hy, row, _, rfl⟩)⟩)
  · exact length_pad16 (by simp) _
  · have h16 : bc.length = 2 ^ lb * 16 := by rw [hbc, pow_add]; norm_num
    have hle : (row + 1) * 16 ≤ 2 ^ lb * 16 := Nat.mul_le_mul_right 16 hrow
    simp only [bytecodeTuple, List.length_zipWith, List.length_take, List.length_drop,
      List.length_map, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega
  · exact (busTuple_spec (hsorted x hx) _ _).1
  · refine length_pad16 ?_ _
    rw [List.length_map, lookupData, List.length_map, List.length_zipIdx, length_columnsAt]
    exact (tables_shape _ (hsorted x hx)).2.2.1 _ (mem_busTerms hy)

/-! ## A constraint's extension is affine in each coordinate -/

theorem lastN_affine (T : List EF) (k : ℕ) (pre suf : List EF) :
    ∃ a b : EF, ∀ c, evalMultilinearByEvals T (lastN (pre ++ c :: suf) k) = a + b * c := by
  by_cases hk : suf.length < k
  · obtain ⟨a, b, hab⟩ := evalML_affine T (pre.drop (pre.length + (suf.length + 1) - k)) suf
    refine ⟨a, b, fun c => ?_⟩
    rw [← hab c, lastN, List.length_append, List.length_cons, List.drop_append_of_le_length (by omega)]
  · refine ⟨evalMultilinearByEvals T (suf.drop (suf.length - k)), 0, fun c => ?_⟩
    have : lastN (pre ++ c :: suf) k = suf.drop (suf.length - k) := by
      rw [lastN, List.length_append, List.length_cons,
        show pre.length + (suf.length + 1) - k = pre.length + (1 + (suf.length - k)) by omega,
        ← List.drop_drop, List.drop_left, ← List.drop_drop]
      rfl
    rw [this, zero_mul, add_zero]

/-! ## The bus, and the public input -/

/-- A bus's numerators. -/
abbrev busNum (real : List (EF × List EF)) : Fin real.length → EF := fun i => real[i].1

/-- A bus's tuples. -/
abbrev busTup (real : List (EF × List EF)) : Fin real.length → List EF := fun i => real[i].2

/-- `gamma` is not bad for the bus, if it is not balanced. -/
def GammaOk (real : List (EF × List EF)) (gamma : EF) : Prop :=
  ¬ Balanced real → gamma ∉ busGammaBad (busNum real) (busTup real) 4

/-- No coordinate of `beta` drawn so far is bad for the bus, if it is not balanced. -/
def BetaKept (real : List (EF × List EF)) (gamma : EF) (pre : List EF) : Prop :=
  ¬ Balanced real → BusKept (busNum real) (busTup real) gamma 4 pre

theorem gammaOk_step {real : List (EF × List EF)} (hlen : ∀ c ∈ real, c.2.length = 16)
    (hcard : real.length ^ 2 < Fintype.card EF) :
    ∃ S : Finset EF, S.card ≤ real.length ∧ ∀ gamma ∉ S, GammaOk real gamma :=
  exists_bad_imp fun hunb => ⟨_, (card_busGammaBad_le (k := 4)
    (fun i => hlen _ (List.getElem_mem _)) (by simpa using hcard) hunb).trans (by simp),
    fun _ h => h⟩

theorem betaKept_nil {real : List (EF × List EF)} {gamma : EF} (h : GammaOk real gamma) :
    BetaKept real gamma [] := fun hunb => busKept_nil (h hunb)

theorem betaKept_step {real : List (EF × List EF)} {gamma : EF} {pre : List EF}
    (hpre : pre.length < 4) (h : BetaKept real gamma pre) :
    ∃ S : Finset EF, S.card ≤ real.length ∧ ∀ c ∉ S, BetaKept real gamma (pre ++ [c]) :=
  exists_bad_imp fun hunb => ⟨_, (card_busBad_le (h hunb) hpre).trans (by simp),
    fun _ hc => busKept_snoc (h hunb) hc hpre⟩

/-- The bus's conditions of `Good`, of cells equal to those the invariants are about. -/
theorem bus_transport {R R' : List (EF × List EF)} (h : R' = R) {gamma : EF} {beta : List EF}
    (hγ : GammaOk R gamma) (hβ : BetaKept R gamma beta) (hb : beta.length = 4) :
    ¬ Balanced R' →
      gamma ∉ busGammaBad (fun i : Fin R'.length => R'[i].1) (fun i => R'[i].2) beta.length
        ∧ BusAvoids (fun i : Fin R'.length => R'[i].1) (fun i => R'[i].2) gamma [] beta := by
  subst h
  rw [hb]
  exact fun hunb => ⟨hγ hunb, busKept_done (hβ hunb) hb⟩

/-- No coordinate of the public input's point drawn so far is bad, if the polynomial does not
hold the public input. -/
def PmKept (publicInput : List F) (Pol pre : List EF) : Prop :=
  blockAt Pol 3 0 ≠ publicInput.map EF.ofBase →
    MleKept (blockAt Pol 3 0) (publicInput.map EF.ofBase) pre

theorem pmKept_nil (publicInput : List F) (Pol : List EF) : PmKept publicInput Pol [] :=
  fun h => mleKept_nil h

theorem pmKept_step {publicInput : List F} {Pol pre : List EF}
    (hpub : publicInput.length = publicInputLen) (hpre : pre.length < 3)
    (h : PmKept publicInput Pol pre) :
    ∃ S : Finset EF, S.card ≤ 1 ∧ ∀ c ∉ S, PmKept publicInput Pol (pre ++ [c]) :=
  exists_bad_imp fun hne => ⟨_, card_mleBad_le (n := 3) (length_blockAt _ _ _)
    (by rw [List.length_map, hpub]; rfl) hpre (h hne), fun _ hc => mleKept_snoc (h hne) hc⟩

/-! ## A candidate -/

theorem wh3_mem_tables {he hx hp : ℕ} {x : Table × ℕ} (h : x ∈ wh3 he hx hp) : x.1 ∈ tables := by
  have hts : (wh3 he hx hp).map (·.1) = tables := rfl
  exact hts ▸ List.mem_map_of_mem h

section Cand

variable (bytecode : List F) (logMemory he hx hp : ℕ) (Pol : List EF)

/-- The witness the polynomial holds. -/
noncomputable abbrev candW (gamma : EF) (beta : List EF) : Witness :=
  stackedWitness Pol gamma (evalEq beta) logMemory (Nat.log2 bytecode.length - 4) (wh3 he hx hp)

/-- The GKR's variables. -/
abbrev candN : ℕ := logupNVars logMemory (Nat.log2 bytecode.length - 4) (wh3 he hx hp)

/-- The bytecode's padded section. -/
abbrev candPad : ℕ := max (Nat.log2 bytecode.length - 4)
  (((sortTablesByHeight (wh3 he hx hp)).head?.map (·.2)).getD 0)

/-- **The bus's cells the polynomial holds**: they are fixed before any challenge is drawn. -/
noncomputable def candReal : List (EF × List EF) :=
  (allCells (candW bytecode logMemory he hx hp Pol 0 [])
    (ptup (candW bytecode logMemory he hx hp Pol 0 [])) logMemory
    (Nat.log2 bytecode.length - 4) (candPad bytecode he hx hp)
    (candN bytecode logMemory he hx hp) bytecode (sortTablesByHeight (wh3 he hx hp))).filterMap id

theorem candReal_eq (gamma : EF) (beta : List EF) :
    (allCells (candW bytecode logMemory he hx hp Pol gamma beta)
      (ptup (candW bytecode logMemory he hx hp Pol gamma beta)) logMemory
      (Nat.log2 bytecode.length - 4) (candPad bytecode he hx hp)
      (candN bytecode logMemory he hx hp) bytecode
      (sortTablesByHeight (wh3 he hx hp))).filterMap id
      = candReal bytecode logMemory he hx hp Pol :=
  congrArg (List.filterMap id) (allCells_congr
    (W := candW bytecode logMemory he hx hp Pol gamma beta)
    (W' := candW bytecode logMemory he hx hp Pol 0 []) rfl rfl rfl
    (stackedWitness_indep Pol _ _ _ _ _ _ fun _ hx' => wh3_mem_tables hx') _ _ _ _ _ _)

theorem sorted_mem_tables {he hx hp : ℕ} {x : Table × ℕ}
    (h : x ∈ sortTablesByHeight (wh3 he hx hp)) : x.1 ∈ tables :=
  wh3_mem_tables ((List.mergeSort_perm _ _).mem_iff.mp h)

theorem candReal_tuple (hbc : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4)) :
    ∀ c ∈ candReal bytecode logMemory he hx hp Pol, c.2.length = 16 := by
  intro c hc
  obtain ⟨o, ho, hoc⟩ := List.mem_filterMap.mp hc
  rw [id] at hoc
  subst hoc
  exact allCells_tuple hbc (fun x hx' => sorted_mem_tables hx') c ho

theorem filterMap_replicate_none {α : Type} (n : ℕ) :
    (List.replicate n (none : Option α)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.filterMap_cons]; exact ih

/-- The cells are at most the GKR's fractions. -/
theorem length_candReal_le :
    (candReal bytecode logMemory he hx hp Pol).length ≤ 2 ^ candN bytecode logMemory he hx hp := by
  have hperm : (sortTablesByHeight (wh3 he hx hp)).Perm (wh3 he hx hp) := List.mergeSort_perm _ _
  have key := le_two_pow_log2Ceil (2 ^ logMemory
    + max (2 ^ (Nat.log2 bytecode.length - 4)) (2 ^ ((wh3 he hx hp).map (·.2)).foldl max 0)
    + ((wh3 he hx hp).map fun (t, h) => t.nBusInteractions * 2 ^ h).foldl (· + ·) 0)
  have hT : ∀ x ∈ sortTablesByHeight (wh3 he hx hp),
      (tableCells (ptup (candW bytecode logMemory he hx hp Pol 0 []) x) x
        ((candW bytecode logMemory he hx hp Pol 0 []).table x.1.name)).length
        = x.1.nBusInteractions * 2 ^ x.2 := by
    intro x hx'
    rw [(tables_shape _ (sorted_mem_tables hx')).2.2.2, tableCells, List.length_append,
      List.length_map, List.length_range, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
      smul_eq_mul]
    ring
  have hsum : ((sortTablesByHeight (wh3 he hx hp)).flatMap fun x =>
      tableCells (ptup (candW bytecode logMemory he hx hp Pol 0 []) x) x
        ((candW bytecode logMemory he hx hp Pol 0 []).table x.1.name)).length
      = ((wh3 he hx hp).map fun (t, h) => t.nBusInteractions * 2 ^ h).foldl (· + ·) 0 := by
    rw [List.length_flatMap, ← List.sum_eq_foldl, ← (hperm.map _).sum_eq]
    exact congrArg List.sum (List.map_congr_left fun x hx' => hT x hx')
  unfold candReal allCells
  simp only [List.filterMap_append, filterMap_replicate_none, List.append_nil,
    List.length_append]
  have h1 : ((memoryCells (candW bytecode logMemory he hx hp Pol 0 []) logMemory).filterMap
      id).length ≤ 2 ^ logMemory :=
    (List.length_filterMap_le _ _).trans (by simp [memoryCells])
  have h2 : ((bytecodeCells (candW bytecode logMemory he hx hp Pol 0 []) bytecode
      (Nat.log2 bytecode.length - 4)).filterMap id).length
      ≤ 2 ^ (Nat.log2 bytecode.length - 4) :=
    (List.length_filterMap_le _ _).trans (by simp [bytecodeCells])
  have h3 := (List.length_filterMap_le id ((sortTablesByHeight (wh3 he hx hp)).flatMap fun x =>
      tableCells (ptup (candW bytecode logMemory he hx hp Pol 0 []) x) x
        ((candW bytecode logMemory he hx hp Pol 0 []).table x.1.name))).trans hsum.le
  have := le_max_left (2 ^ (Nat.log2 bytecode.length - 4))
    (2 ^ ((wh3 he hx hp).map (·.2)).foldl max 0)
  exact le_trans (by omega) key

theorem le_two_pow_log2Ceil (n : ℕ) : n ≤ 2 ^ log2Ceil n := by
  unfold log2Ceil
  split
  · omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

theorem log2Ceil_le {n k : ℕ} (h : n ≤ 2 ^ k) : log2Ceil n ≤ k := by
  unfold log2Ceil
  split
  · omega
  · have : (n - 1).log2 < k := (Nat.log2_lt (by omega)).mpr (by omega)
    omega

omit Pol in
/-- **The GKR has at most 30 variables**, of the sizes the verifier allows. -/
theorem candN_le (hlm : logMemory ≤ 26) (hhe : he ≤ 26) (hhx : hx ≤ 22) (hhp : hp ≤ 22)
    (hlb : Nat.log2 bytecode.length - 4 ≤ 22) : candN bytecode logMemory he hx hp ≤ 30 := by
  have two : 0 < 2 := by norm_num
  have h1 : 2 ^ logMemory ≤ 2 ^ 26 := Nat.pow_le_pow_right two hlm
  have h2 : 2 ^ (Nat.log2 bytecode.length - 4) ≤ 2 ^ 26 :=
    Nat.pow_le_pow_right two (by omega)
  have h3 : 2 ^ ((wh3 he hx hp).map (·.2)).foldl max 0 ≤ 2 ^ 26 :=
    Nat.pow_le_pow_right two (by
      simp only [wh3, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      omega)
  have h4 : 2 ^ he ≤ 2 ^ 26 := Nat.pow_le_pow_right two hhe
  have h5 : 2 ^ hx ≤ 2 ^ 22 := Nat.pow_le_pow_right two hhx
  have h6 : 2 ^ hp ≤ 2 ^ 22 := Nat.pow_le_pow_right two hhp
  have e1 : executionTable.nBusInteractions = 5 := by decide
  have e2 : extensionTable.nBusInteractions = 16 := by decide
  have e3 : poseidonTable.nBusInteractions = 33 := by decide
  refine log2Ceil_le ?_
  simp only [wh3, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, e1, e2, e3] at h3 ⊢
  have := max_le h2 h3
  norm_num at h1 h2 h3 h4 h5 h6 this ⊢
  omega

/-- The fractions' tables the polynomial holds. -/
noncomputable abbrev candT (gamma : EF) (beta : List EF) : List EF × List EF :=
  (allNums (candW bytecode logMemory he hx hp Pol gamma beta) logMemory
      (Nat.log2 bytecode.length - 4) (candPad bytecode he hx hp)
      (candN bytecode logMemory he hx hp) (sortTablesByHeight (wh3 he hx hp)),
    allDens gamma (evalEq beta) (candW bytecode logMemory he hx hp Pol gamma beta) logMemory
      (Nat.log2 bytecode.length - 4) (candPad bytecode he hx hp)
      (candN bytecode logMemory he hx hp) bytecode (sortTablesByHeight (wh3 he hx hp)))

theorem length_candT
    (hpad : max (((wh3 he hx hp).map (·.2)).foldl max 0) (Nat.log2 bytecode.length - 4)
      ≤ logMemory) (gamma : EF) (beta : List EF) :
    (candT bytecode logMemory he hx hp Pol gamma beta).1.length
        = 2 ^ candN bytecode logMemory he hx hp
      ∧ (candT bytecode logMemory he hx hp Pol gamma beta).2.length
        = 2 ^ candN bytecode logMemory he hx hp := by
  have hnodup := wh3_nodup he hx hp
  have hT := fun {x : Table × ℕ} (hx' : x ∈ wh3 he hx hp) =>
    stackedWitness_table Pol gamma (evalEq beta) logMemory (Nat.log2 bytecode.length - 4) hnodup hx'
  have hlay := layoutOk_of (List.replicate (candN bytecode logMemory he hx hp) 0)
    (W := candW bytecode logMemory he hx hp Pol gamma beta) List.length_replicate hpad
    (length_blockAt _ _ _) (length_blockAt _ _ _) (length_blockAt _ _ _) hnodup fun y hy =>
    { height := by
        rw [List.length_replicate]
        exact (le_logupNVars _ _ _).2.2 y hy
      pnum := by simp only [hT hy]; simp [constraintTable]
      pden := by simp only [hT hy]; simp [constraintTable]
      cols := fun _ _ c _ => by simp only [hT hy]; exact length_blockAt _ _ _
      interactions := (tables_shape _ (wh3_mem_tables hy)).2.2.2 }
  have h1 := length_allNums _ hlay
  have h2 := length_allDens gamma (evalEq beta) _ hlay bytecode
  rw [List.length_replicate] at h1 h2
  exact ⟨h1, h2⟩

/-- Each constraint's extension, as a function of LogUp's point. -/
noncomputable def candFs (gamma : EF) (beta : List EF) : List (List EF → EF) :=
  (wh3 he hx hp).flatMap fun x => (List.range' 2 (x.1.nConstraints - 2)).map fun k z' =>
    evalMultilinearByEvals (constraintTable (evalEq beta)
      ((candW bytecode logMemory he hx hp Pol gamma beta).table x.1.name) x k) (lastN z' x.2)

theorem candFs_affine (gamma : EF) (beta : List EF) :
    ∀ f ∈ candFs bytecode logMemory he hx hp Pol gamma beta, ∀ pre suf : List EF,
      ∃ a b : EF, ∀ c, f (pre ++ c :: suf) = a + b * c := by
  intro f hf pre suf
  simp only [candFs, List.mem_flatMap, List.mem_map] at hf
  obtain ⟨x, _, k, _, rfl⟩ := hf
  exact lastN_affine _ _ pre suf

theorem mem_candFs (gamma : EF) (beta : List EF) {x : Table × ℕ} (hx' : x ∈ wh3 he hx hp)
    {k : ℕ} (h2 : 2 ≤ k) (hk : k < x.1.nConstraints) :
    (fun z' => evalMultilinearByEvals (constraintTable (evalEq beta)
      ((candW bytecode logMemory he hx hp Pol gamma beta).table x.1.name) x k) (lastN z' x.2))
      ∈ candFs bytecode logMemory he hx hp Pol gamma beta := by
  simp only [candFs, List.mem_flatMap, List.mem_map]
  exact ⟨x, hx', k, List.mem_range'_1.mpr ⟨h2, by omega⟩, rfl⟩

theorem length_candFs (gamma : EF) (beta : List EF) :
    (candFs bytecode logMemory he hx hp Pol gamma beta).length
      ≤ (tables.map (·.nConstraints)).sum := by
  simp only [candFs, wh3, tables, List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.length_map, List.length_range', List.length_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-- **No challenge of a run is bad for the polynomial**, each kept round by round. -/
theorem good_of_kept {publicInput : List F} {gamma alpha : EF} {beta : List EF}
    {claims : LogupClaims EF} {τ : GkrTranscript} {rounds : List (List EF × EF)} {pm : List EF}
    {q cn cd : EF} {n : ℕ} (hbeta : beta.length = 4)
    (hz : claims.gkrPoint.length = candN bytecode logMemory he hx hp)
    (h5 : 5 ≤ candN bytecode logMemory he hx hp)
    (hγ : GammaOk (candReal bytecode logMemory he hx hp Pol) gamma)
    (hβ : BetaKept (candReal bytecode logMemory he hx hp Pol) gamma beta)
    (hgkr : GkrKept (candT bytecode logMemory he hx hp Pol gamma beta)
      (candFs bytecode logMemory he hx hp Pol gamma beta)
      (candN bytecode logMemory he hx hp - 5) τ)
    (hl : τ.layers.length = candN bytecode logMemory he hx hp - 5)
    (hv : gkrVerify τ = some (q, claims.gkrPoint, cn, cd))
    (hα : alpha ∉ coeffsBad
      (claimed LinearSem.id gamma claims.precompileNums claims.precompileDens tables 0)
      (actual (candW bytecode logMemory he hx hp Pol gamma beta).table claims.gkrPoint
        (evalEq beta) (wh3 he hx hp)))
    (hair : SumcheckKept 11 (fun pt => summand
      (candW bytecode logMemory he hx hp Pol gamma beta).table claims.gkrPoint (evalEq beta)
      (powers alpha (tables.map (·.nConstraints)).sum) (wh3 he hx hp) 0 pt.reverse) n rounds)
    (hrounds : rounds.length = n) (hpm : PmKept publicInput Pol pm) (hpml : pm.length = 3) :
    Good τ gamma alpha beta logMemory bytecode (wh3 he hx hp) claims rounds pm publicInput Pol := by
  unfold Good
  dsimp only
  refine ⟨sumcheckKept_done hair hrounds, hα, ?_, fun x hx' k h2 hk => ?_,
    bus_transport ?_ hγ hβ hbeta, ?_⟩
  · rw [hz]
    exact gkrKept_avoids hgkr hl
  · have := gkrKept_draw hgkr hl hv _
      (mem_candFs bytecode logMemory he hx hp Pol gamma beta hx' h2 hk)
    rwa [show candN bytecode logMemory he hx hp - 5 + 5 = candN bytecode logMemory he hx hp by
      omega, ← hz] at this
  · rw [hz]
    exact candReal_eq bytecode logMemory he hx hp Pol gamma beta
  · rw [hpml]
    exact fun hne => mleKept_done (hpm hne)

end Cand

end ZkLeanVM.Fs
