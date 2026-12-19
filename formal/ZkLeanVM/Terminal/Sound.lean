module

public import ZkLeanVM.Terminal.Statements
public import ZkLeanVM.Terminal.Run
public import ZkLeanVM.Sound
public import ZkLeanVM.Fs.Cand

@[expose] public section

/-!
# The terminal proof gives a valid execution

The pieces joined: the statements on the three polynomials give the sections' evaluations
(`grouped_trueAt`), the sumcheck then gives the constraints on every row and the fractions' sum
(`grouped_sound`), which are the tables' constraints and the balance of the plain proof's bus
(`grouped_air`, `grouped_balanced`), and so a valid execution (`stacked_valid`), of the program
the fixed polynomial holds, with the region in its memory.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Logup ZkLeanVM.Vm

/-! ## The sections -/

section
variable (P Q H : List EF) (gamma : EF) (beta : List EF) (logMemory lb fixedOffset : ℕ)
  (wh : List (Table × ℕ))

/-- The columns of a section's witness have the section's height. -/
theorem sectionWitness_sized (s : Section) :
    ColsSized (sectionWitness P Q H beta logMemory lb fixedOffset wh s)
      (s.consTable gamma, s.logRows) where
  cols := fun i _ => by
    show (_ : List EF).length = 2 ^ s.logRows
    cases hs : s.table with
    | some t =>
      simp only [sectionWitness, hs]
      split_ifs <;> exact length_blockAt _ _ _
    | none =>
      by_cases hk : s.kind = 0 <;> simp only [sectionWitness, hs, hk, ↓reduceIte] <;> split_ifs <;>
        first | exact length_blockAt _ _ _ | simp [indexTable]
  next := fun i hi => by
    show (_ : List EF).length = 2 ^ s.logRows
    cases hs : s.table with
    | some t =>
      simp only [sectionWitness, hs]
      exact length_nextBlock _ _ _
    | none =>
      have : s.nShift = 0 := by simp [Section.nShift, hs]
      exact absurd hi (by show ¬ i < s.nShift; omega)

variable {logMemory lb wh} {secs : List Section}

/-- A section is the memory's, the bytecode's or a table's. -/
theorem section_cases (hperm : (secs.map Section.core).Perm (baseSections logMemory lb wh))
    {s : Section} (hs : s ∈ secs) :
    (s.table = none ∧ s.groups = [8])
      ∨ ∃ t h, (t, h) ∈ wh ∧ s.table = some t ∧ s.logRows = h
        ∧ s.groups = (List.range ((t.nBusInteractions + 7) / 8)).map fun g =>
          min 8 (t.nBusInteractions - 8 * g) := by
  have hcore : s.core ∈ baseSections logMemory lb wh :=
    hperm.subset (List.mem_map_of_mem hs)
  rw [baseSections, List.mem_append, List.mem_cons, List.mem_cons, List.mem_nil_iff,
    or_false] at hcore
  rcases hcore with (hc | hc) | hc
  · exact Or.inl ⟨congrArg Section.table hc, congrArg Section.groups hc⟩
  · exact Or.inl ⟨congrArg Section.table hc, congrArg Section.groups hc⟩
  · obtain ⟨⟨⟨t, h⟩, i⟩, hi, hc⟩ := List.mem_map.mp hc
    exact Or.inr ⟨t, h, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi),
      (congrArg Section.table hc).symm,
      (congrArg Section.logRows hc).symm, (congrArg Section.groups hc).symm⟩

/-- Each table has its section. -/
theorem exists_section (hperm : (secs.map Section.core).Perm (baseSections logMemory lb wh))
    {x : Table × ℕ} (hx : x ∈ wh) : ∃ s ∈ secs, s.table = some x.1 ∧ s.logRows = x.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hmem : (wh[i], i) ∈ wh.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  obtain ⟨s, hs, hc⟩ := List.mem_map.mp (hperm.symm.subset
    (List.mem_append_right _ (List.mem_map.mpr ⟨(wh[i], i), hmem, rfl⟩)))
  exact ⟨s, hs, congrArg Section.table hc, congrArg Section.logRows hc⟩

/-- A table's section has as many fractions as the table has bus interactions. -/
theorem length_fractions {s : Section} {t : Table} (htable : s.table = some t) (ht : t ∈ tables)
    (flat shift betaEq : List EF) :
    (s.fractions flat shift gamma betaEq).length = t.nBusInteractions := by
  rw [(tables_shape t ht).2.2.2, busTerms, ← (tables_read t ht).1]
  simp only [Section.fractions, htable, List.length_cons, List.length_flatMap, List.length_map,
    List.length_range, List.length_range']
  omega

/-- The groups of a section cover its fractions. -/
theorem fractions_cover (hwh : ∀ x ∈ wh, x.1 ∈ tables)
    (hperm : (secs.map Section.core).Perm (baseSections logMemory lb wh)) {s : Section}
    (hs : s ∈ secs) (flat shift betaEq : List EF) :
    (s.fractions flat shift gamma betaEq).length ≤ 8 * s.groups.length := by
  rcases section_cases hperm hs with ⟨htable, hg⟩ | ⟨t, h, hx, htable, -, hg⟩
  · simp [Section.fractions, htable, hg]
  · rw [length_fractions gamma htable (hwh _ hx), hg, List.length_map, List.length_range]
    omega

theorem exists_zip {claims : List (List EF)} (hlen : claims.length = secs.length) {s : Section}
    (hs : s ∈ secs) : ∃ values, (s, values) ∈ List.zip secs claims := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  exact ⟨claims[i], List.mem_iff_getElem.mpr ⟨i, by simp [hi, hlen], by simp⟩⟩

end

/-! ## The program, the program counters, the public input and the region -/

theorem blockAt_getElem? (Pol : List EF) (k sel : ℕ) {r : ℕ} (hr : r < 2 ^ k) :
    (blockAt Pol k sel)[r]? = some (Pol.getD (sel * 2 ^ k + r) 0) := by
  simp [blockAt, hr]

/-- The fixed polynomial's block of the program, as the 8 slices the bytecode's section reads. -/
theorem program_slices {Q bytecode : List EF} {lb fixedOffset : ℕ} (hlb : 3 ≤ lb)
    (hoff : 2 ^ (lb + 4) ∣ fixedOffset)
    (hprog : blockAt Q (lb + 4) (fixedOffset >>> (lb + 4)) = bytecode) :
    ∀ k < 8, ∀ r < 2 ^ (lb - 3),
      ((blockAt Q (lb - 3 + 4) (fixedOffset >>> (lb - 3 + 4) + k)).drop (r * 16)).take 16
        = (bytecode.drop ((k * 2 ^ (lb - 3) + r) * 16)).take 16 := by
  intro k hk r hr
  subst hprog
  obtain ⟨q, rfl⟩ := hoff
  have h1 : (2 : ℕ) ^ (lb + 1) = 16 * 2 ^ (lb - 3) := by
    rw [pow_succ, pow_sub_three hlb]
    omega
  have h4 : (2 : ℕ) ^ (lb + 4) = 128 * 2 ^ (lb - 3) := by
    rw [pow_add, pow_sub_three hlb]
    norm_num
    omega
  have hs1 : (2 ^ (lb + 4) * q) >>> (lb + 1) = 8 * q := by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ (lb + 4) * q = 2 ^ (lb + 1) * (8 * q) by
      rw [h4, h1]; ring]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hs4 : (2 ^ (lb + 4) * q) >>> (lb + 4) = q := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel_left _ (by positivity)
  rw [show lb - 3 + 4 = lb + 1 by omega, hs1, hs4]
  have hkm : k * 2 ^ (lb - 3) ≤ 7 * 2 ^ (lb - 3) := Nat.mul_le_mul_right _ (by omega)
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with hj
  · rw [List.getElem?_drop, List.getElem?_drop, blockAt_getElem? _ _ _ (by rw [h1]; omega),
      blockAt_getElem? _ _ _ (by rw [h4]; omega)]
    congr 2
    rw [h1, h4]
    ring
  · rfl

/-- A statement at no point says what a cell is. -/
theorem holds_cell {Pol : List EF} {nVars off : ℕ} {v : EF}
    (h : Statement.Holds Pol ({ totalNumVariables := nVars, point := [], values := [(off, v)] }
      : SparseStatement)) : Pol.getD off 0 = v := by
  have := h (off, v) (List.mem_singleton.mpr rfl)
  simpa [blockAt, evalMultilinearByEvals] using this.symm

/-- **The region's cells are the polynomial's**, if the statement on the region holds and no
coordinate of its point is bad. -/
theorem region_cells {Pol : List EF} {region : Region} {pt : List EF} {nVars : ℕ}
    (hvalid : region.valid = true) (hpt : pt.length = Nat.log2 region.values.length)
    (hst : Statement.Holds Pol
      ({ totalNumVariables := nVars, point := pt,
         values := [(region.start / region.values.length,
           evalMultilinearByEvals (region.values.map EF.ofBase) pt)] } : SparseStatement))
    (hav : blockAt Pol pt.length (region.start / region.values.length)
        ≠ region.values.map EF.ofBase →
      MleAvoids (blockAt Pol pt.length (region.start / region.values.length))
        (region.values.map EF.ofBase) pt) :
    ∀ i, (hi : i < region.values.length) →
      Pol.getD (region.start + i) 0 = EF.ofBase region.values[i] := by
  simp only [Region.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvalid
  obtain ⟨⟨hlen, hmod⟩, -⟩ := hvalid
  rw [← hpt] at hlen
  have hblock : blockAt Pol pt.length (region.start / region.values.length)
      = region.values.map EF.ofBase := by
    by_contra hne
    exact evalML_ne (length_blockAt Pol pt.length _) (by rw [List.length_map, hlen]) hne
      (hav hne) (hst _ (List.mem_singleton.mpr rfl)).symm
  intro i hi
  have := blockAt_getD Pol pt.length (region.start / region.values.length) i
  rw [hblock, ← hlen, ite_eq_left hi, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)] at this
  rw [← this]
  simp [List.getD, hi]

/-- The execution table's first and last program counters are among the statements. -/
theorem mem_pc {nVars logMemory lb fixedOffset : ℕ} {secs : List Section}
    {claims : List (List EF)} {sc beta : List EF} {wh : List (Table × ℕ)}
    {initial fixed : List SparseStatement} {t : Table} {h i : ℕ} {st : SparseStatement}
    (hi : ((t, h), i) ∈ wh.zipIdx) (hname : t.name = "execution")
    (hst : st ∈
      [({ totalNumVariables := nVars, point := [],
          values := [(tableOffset logMemory lb wh t.name, 0)] } : SparseStatement),
       { totalNumVariables := nVars, point := [],
         values := [(tableOffset logMemory lb wh t.name + 2 ^ h - 1, const (2 ^ lb - 1))] }]) :
    st ∈ (groupedStatements nVars logMemory lb fixedOffset secs claims sc beta wh initial fixed).getD
      0 [] := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨((t, h), i), hi, ?_⟩)
  show st ∈ _ ++ _ ++ _
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  have hb : (t.name == "execution") = true := by
    rw [hname]
    rfl
  simp only [hb, ↓reduceIte]
  exact hst

/-! ## What depends on the sections only -/

section
variable (tw : String → TableWitness) (gamma : EF) (betaEq eqPoint A : List EF) (weight : EF)
  (n : ℕ) {l l' : List (Section × List EF)}

theorem consTables_congr (h : l.map (·.1) = l'.map (·.1)) :
    consTables gamma l = consTables gamma l' := by
  have : ∀ l : List (Section × List EF),
      consTables gamma l = (l.map (·.1)).map fun s => (s.consTable gamma, s.logRows) := fun l => by
    rw [consTables, List.map_map]
    rfl
  rw [this, this, h]

theorem balTables_congr (h : l.map (·.1) = l'.map (·.1)) :
    balTables gamma weight l = balTables gamma weight l' := by
  have : ∀ l : List (Section × List EF), balTables gamma weight l
      = (l.map (·.1)).map fun s => (s.balTable gamma weight, s.logRows) := fun l => by
    rw [balTables, List.map_map]
    rfl
  rw [this, this, h]

theorem balance_congr (h : l.map (·.1) = l'.map (·.1)) :
    balance tw gamma betaEq l = balance tw gamma betaEq l' := by
  have : ∀ l : List (Section × List EF), balance tw gamma betaEq l
      = ((l.map (·.1)).map fun s =>
        ((List.range (2 ^ s.logRows)).map (s.rowBalance (tw s.name) gamma betaEq)).sum).sum :=
    fun l => by
      rw [balance, List.map_map]
      rfl
  rw [this, this, h]

theorem groupedSummand_congr (h : l.map (·.1) = l'.map (·.1)) :
    groupedSummand tw gamma betaEq eqPoint A weight n l
      = groupedSummand tw gamma betaEq eqPoint A weight n l' := by
  funext pt
  have hlen : l.length = l'.length := by simpa using congrArg List.length h
  rw [groupedSummand, groupedSummand, consTables_congr gamma h, balTables_congr gamma weight h,
    hlen]

end

/-! ## A run's facts give a valid execution -/

/-- The statements on the public input and on the region. -/
def initialStatements (nVars : ℕ) (publicInput : List F) (region : Region)
    (publicPoint regionPoint : List EF) : List SparseStatement :=
  [{ totalNumVariables := nVars, point := publicPoint,
     values := [(0, evalMultilinearByEvals (publicInput.map EF.ofBase) publicPoint)] },
   { totalNumVariables := nVars, point := regionPoint,
     values := [(region.start / region.values.length,
       evalMultilinearByEvals (region.values.map EF.ofBase) regionPoint)] }]

/-- **No challenge of a terminal run is bad** for the witness the polynomials hold: `gamma` and
`beta` for the bus if it is not balanced (a set fixed by the execution's polynomial and the
program); the sumcheck's, the balance's weight, `alpha` and a coordinate of the sumcheck's `eq`
point for a constraint (fixed by the three polynomials); and a coordinate of the public input's
point or of the region's if the polynomial does not hold them. -/
def GoodT (P Q H : List EF) (gamma alpha weight : EF) (beta eqPoint : List EF)
    (logMemory lb fixedOffset : ℕ) (bytecode : List F) (wh : List (Table × ℕ))
    (secs : List Section) (rounds : List (List EF × EF)) (publicPoint regionPoint : List EF)
    (publicInput : List F) (region : Region) : Prop :=
  let tw := groupedWitness P Q H beta logMemory lb fixedOffset wh secs
  let l : List (Section × List EF) := secs.map fun s => (s, [])
  let N := (secs.map (·.nConstraints)).foldl (· + ·) 0
  let W := stackedWitness P gamma (evalEq beta) logMemory lb wh
  let real : List (EF × List EF) :=
    (allCells W (ptup W) logMemory lb 0 0 bytecode (sortTablesByHeight wh)).filterMap id
  SumcheckAvoids 11 (fun pt => groupedSummand tw gamma (evalEq beta) eqPoint (powers alpha N)
      weight eqPoint.length l pt.reverse) [] rounds
    ∧ weight ∉ weightBad
      (Verifier.dotProduct (powers alpha N) (actual tw eqPoint (evalEq beta) (consTables gamma l)))
      (balance tw gamma (evalEq beta) l)
    ∧ alpha ∉ coeffsBad (actual tw eqPoint (evalEq beta) (consTables gamma l))
      (List.replicate (actual tw eqPoint (evalEq beta) (consTables gamma l)).length 0)
    ∧ (∀ s ∈ secs, ∀ k < s.nConstraints, DrawAvoids (fun z' => evalMultilinearByEvals
        (constraintTable (evalEq beta) (tw s.name) (s.consTable gamma, s.logRows) k)
        (lastN z' s.logRows)) eqPoint [] (List.range eqPoint.length))
    ∧ (¬ Balanced real →
      gamma ∉ busGammaBad (fun i : Fin real.length => real[i].1) (fun i => real[i].2) beta.length
        ∧ BusAvoids (fun i : Fin real.length => real[i].1) (fun i => real[i].2) gamma [] beta)
    ∧ (blockAt P publicPoint.length 0 ≠ publicInput.map EF.ofBase →
      MleAvoids (blockAt P publicPoint.length 0) (publicInput.map EF.ofBase) publicPoint)
    ∧ (blockAt P regionPoint.length (region.start / region.values.length)
        ≠ region.values.map EF.ofBase →
      MleAvoids (blockAt P regionPoint.length (region.start / region.values.length))
        (region.values.map EF.ofBase) regionPoint)

set_option maxHeartbeats 1000000 in
/-- **A terminal run's facts give a valid execution** with the region in its memory: of the
program the fixed polynomial `Q` holds at `fixedOffset`, if the sumcheck's checks pass, the
statements of the opening are true of the three polynomials, the execution's is over the base
field, and no challenge is bad. -/
theorem terminal_valid_for {program : Program} (hwf : program.WellFormed)
    {publicInput : List F} {region : Region} {P Q H : List EF} {gamma alpha weight : EF}
    {beta eqPoint publicPoint regionPoint : List EF}
    {logMemory lb he hx hp fixedOffset nVars : ℕ} {secs : List Section}
    {claims : List (List EF)} {rounds : List (List EF × EF)} {value : EF}
    {fixed : List SparseStatement} (hbeta : beta.length = 4)
    -- the sizes
    (hlog : 16 ≤ logMemory) (hlog' : logMemory ≤ 26) (hlb : 3 ≤ lb) (hlbm : lb ≤ logMemory)
    (hhe : he ≤ 26) (hhx : hx ≤ 22) (hhp : hp ≤ 22)
    (hpad : ∀ y ∈ wh3 he hx hp, y.2 ≤ logMemory)
    -- the program
    (hsize : program.code.size = 2 ^ lb) (hoff : 2 ^ (lb + 4) ∣ fixedOffset)
    (hprog : blockAt Q (lb + 4) (fixedOffset >>> (lb + 4)) = program.bytecode.map EF.ofBase)
    -- the sections and their evaluations
    (hperm : (secs.map Section.core).Perm (baseSections logMemory lb (wh3 he hx hp)))
    (hlen : claims.length = secs.length)
    (hclaims : ∀ x ∈ List.zip secs claims, x.2.length = x.1.claimCount)
    (hsc : ∀ s ∈ secs, s.logRows ≤ eqPoint.length)
    -- the sumcheck
    (hclaim : sumcheckClaim 0 rounds = some value) (hrounds : rounds.length = eqPoint.length)
    (hfinal : finalEvaluation gamma (evalEq beta) eqPoint
      (powers alpha ((secs.map (·.nConstraints)).foldl (· + ·) 0)) weight (rounds.map (·.2))
      (List.zip secs claims) 0 = value)
    -- the public input and the region
    (hpm : publicPoint.length = 3) (hpub : publicInput.length = publicInputLen)
    (hregion : region.valid = true) (hrp : regionPoint.length = Nat.log2 region.values.length)
    (hfit : region.start + region.values.length ≤ 2 ^ logMemory)
    -- the polynomials
    (hbase : ∀ i, IsBase (P.getD i 0))
    (hP : ∀ st ∈ (groupedStatements nVars logMemory lb fixedOffset secs claims (rounds.map (·.2))
      beta (wh3 he hx hp) (initialStatements nVars publicInput region publicPoint regionPoint)
      fixed).getD 0 [], st.Holds P)
    (hQ : ∀ st ∈ (groupedStatements nVars logMemory lb fixedOffset secs claims (rounds.map (·.2))
      beta (wh3 he hx hp) (initialStatements nVars publicInput region publicPoint regionPoint)
      fixed).getD 1 [], st.Holds Q)
    (hH : ∀ st ∈ (groupedStatements nVars logMemory lb fixedOffset secs claims (rounds.map (·.2))
      beta (wh3 he hx hp) (initialStatements nVars publicInput region publicPoint regionPoint)
      fixed).getD 2 [], st.Holds H) :
    GoodT P Q H gamma alpha weight beta eqPoint logMemory lb fixedOffset program.bytecode
      (wh3 he hx hp) secs rounds publicPoint regionPoint publicInput region →
    let e := Fs.execOf P logMemory lb he hx hp
    e.Valid Poseidon.permute program publicInput ∧ ∀ i, (hi : i < region.values.length) →
      e.memory.cell (region.start + i) = region.values[i] := by
  rintro ⟨g1, g2, g3, g4, g5, g6, g7⟩
  have hwh : ∀ x ∈ wh3 he hx hp, x.1 ∈ tables := by
    intro x hx'
    simp only [wh3, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl <;> simp [tables]
  have hnames : ("memory" :: "bytecode" :: (wh3 he hx hp).map (·.1.name)).Nodup := by
    have : ("memory" :: "bytecode" :: (wh3 he hx hp).map (·.1.name))
        = ["memory", "bytecode", "execution", "extension", "poseidon"] := rfl
    rw [this]
    decide
  have hsecn := names_nodup logMemory lb (wh3 he hx hp) hnames hperm
  have hbc : program.bytecode.length = 2 ^ (lb + 4) := by
    rw [length_bytecode, hsize, pow_add]
    omega
  have hQ' := program_slices hlb hoff hprog
  have hscl : (rounds.map (·.2)).length = eqPoint.length := by rw [List.length_map, hrounds]
  have htrue := grouped_trueAt gamma P Q H beta logMemory lb fixedOffset (wh3 he hx hp) hbeta
    hperm hlen hclaims (fun s hs => by rw [hscl]; exact hsc s hs) hP hQ hH
  have hz : (List.zip secs claims).map (·.1) = secs :=
    List.map_fst_zip (l₁ := secs) (l₂ := claims) (by omega)
  have hmap : (secs.map fun s => (s, ([] : List EF))).map (·.1) = (List.zip secs claims).map (·.1) := by
    rw [hz, List.map_map]
    exact List.map_id _
  have hs_of : ∀ x ∈ List.zip secs claims, x.1 ∈ secs := fun x hx' =>
    (List.of_mem_zip (a := x.1) (b := x.2) hx').1
  have htw_eq := fun (s : Section) (hs : s ∈ secs) =>
    groupedWitness_eq P Q H beta logMemory lb fixedOffset (wh3 he hx hp) hsecn hs
  have hdeg : ∀ s ∈ secs, s.Deg := fun s hs t ht => by
    rcases section_cases hperm hs with ⟨hn, -⟩ | ⟨t', h, hx', ht', -, -⟩
    · rw [hn] at ht
      cases ht
    · rw [ht'] at ht
      cases ht
      exact tables_deg _ (hwh _ hx')
  rw [groupedSummand_congr _ _ _ _ _ _ _ hmap] at g1
  rw [consTables_congr gamma hmap, balance_congr _ _ _ hmap] at g2
  rw [consTables_congr gamma hmap] at g3
  obtain ⟨hrowsOK, hsum⟩ := grouped_sound
    (groupedWitness P Q H beta logMemory lb fixedOffset (wh3 he hx hp) secs) gamma (evalEq beta)
    eqPoint weight (List.range eqPoint.length) (l := List.zip secs claims) (n := eqPoint.length)
    (N := (secs.map (·.nConstraints)).foldl (· + ·) 0)
    (fun x hx' => by
      have hs := hs_of x hx'
      rw [htw_eq _ hs]
      exact ⟨hdeg _ hs, sectionWitness_sized P Q H gamma beta logMemory lb fixedOffset _ _,
        hsc _ hs, hsc _ hs, htrue x hx'⟩)
    (fun x hx' r _ => fractions_cover gamma hwh hperm (hs_of x hx') _ _ _)
    (by
      have h1 : ((consTables gamma (List.zip secs claims)).map (·.1)).map (·.nConstraints)
          = ((List.zip secs claims).map (·.1)).map (·.nConstraints) := by
        rw [consTables, List.map_map, List.map_map, List.map_map]
        rfl
      rw [length_actual, h1, hz, List.sum_eq_foldl])
    hclaim hrounds hfinal g1 g2 g3 (fun i hi => List.mem_range.mpr hi)
    (fun x hx' => g4 x.1 (hs_of x hx'))
  -- the tables' constraints
  have hair : ∀ x ∈ wh3 he hx hp, ∀ k, 2 ≤ k → k < x.1.nConstraints → ∀ r < 2 ^ x.2,
      (rowVals (evalEq beta)
        ((stackedWitness P gamma (evalEq beta) logMemory lb (wh3 he hx hp)).table x.1.name)
        x.1 r).getD k 0 = 0 := by
    intro x hx' k hk hkn r hr
    obtain ⟨s, hs, htable, hrows⟩ := exists_section hperm hx'
    obtain ⟨values, hzip⟩ := exists_zip hlen hs
    have hown : ∀ k < s.nConstraints - s.groups.length,
        (s.own (s.rowFlat (groupedWitness P Q H beta logMemory lb fixedOffset (wh3 he hx hp) secs
          s.name) r) (s.rowNext (groupedWitness P Q H beta logMemory lb fixedOffset (wh3 he hx hp)
          secs s.name) r) (evalEq beta)).getD k 0 = 0 :=
      (hrowsOK (s, values) hzip r (by rw [hrows]; exact hr)).1
    rw [htw_eq s hs] at hown
    exact grouped_air P Q H gamma beta logMemory lb fixedOffset (wh3 he hx hp)
      (wh3_nodup he hx hp) hx' htable hrows hown k hk hkn
  -- the bus
  have hden : ∀ s ∈ secs, ∀ f ∈ s.allFractions gamma
      (groupedWitness P Q H beta logMemory lb fixedOffset (wh3 he hx hp) secs s.name)
      (evalEq beta), f.2 ≠ 0 := by
    intro s hs f hf
    obtain ⟨values, hzip⟩ := exists_zip hlen hs
    obtain ⟨r, hr, hf⟩ := List.mem_flatMap.mp hf
    exact (hrowsOK (s, values) hzip r (List.mem_range.mp hr)).2 f hf
  have hsum' : (secs.map fun s => ((s.allFractions gamma
      (groupedWitness P Q H beta logMemory lb fixedOffset (wh3 he hx hp) secs s.name)
      (evalEq beta)).map fun f => f.1 * f.2⁻¹).sum).sum = 0 := by
    refine Eq.trans (congrArg List.sum ?_) hsum
    refine (congrArg (List.map _) hz.symm).trans ?_
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    exact sum_map_flatMap _ _ _
  have hbal : Balanced ((allCells (stackedWitness P gamma (evalEq beta) logMemory lb (wh3 he hx hp))
      (ptup (stackedWitness P gamma (evalEq beta) logMemory lb (wh3 he hx hp)))
      logMemory lb 0 0 program.bytecode (sortTablesByHeight (wh3 he hx hp))).filterMap id) := by
    by_contra hnb
    exact hnb (grouped_balanced P Q H gamma beta logMemory lb fixedOffset (wh3 he hx hp) hbeta
      (by omega) hlb hlbm hbc hwh hnames hQ' hperm 0 0 hden hsum' (g5 hnb).1 (g5 hnb).2)
  -- the program counters
  have hexec : ((executionTable, he), 0) ∈ (wh3 he hx hp).zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr rfl
  have hfirst : P.getD (tableOffset logMemory lb (wh3 he hx hp) "execution") 0 = 0 :=
    holds_cell (hP _ (mem_pc hexec rfl (List.mem_cons_self ..)))
  have hlast : P.getD (tableOffset logMemory lb (wh3 he hx hp) "execution" + 2 ^ he - 1) 0
      = EF.ofBase (natToF (2 ^ lb - 1)) :=
    holds_cell (hP _ (mem_pc hexec rfl (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))
  -- the public input and the region
  have hinit : ∀ st ∈ initialStatements nVars publicInput region publicPoint regionPoint,
      st.Holds P := fun st hst => hP st (List.mem_append_left _ (List.mem_append_left _ hst))
  have hblock : blockAt P publicPoint.length 0 = publicInput.map EF.ofBase := by
    by_contra hne
    exact evalML_ne (length_blockAt P publicPoint.length 0)
      (by rw [List.length_map, hpub, hpm]; rfl) hne (g6 hne)
      (hinit _ (List.mem_cons_self ..) _ (List.mem_singleton.mpr rfl)).symm
  have hcell := region_cells hregion hrp
    (hinit _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))) g7
  rw [← Fs.execOf_eq P gamma (evalEq beta)]
  refine ⟨stacked_valid hwf hbase hlog hlog' hlbm hhe hhx hhp hpad hsize hair hbal hfirst hlast
    hpub (fun i hi => ?_), fun i hi => ?_⟩
  · have hi8 : i < 2 ^ publicPoint.length := by
      rw [hpm]
      rw [hpub] at hi
      exact hi
    have := blockAt_getD P publicPoint.length 0 i
    rw [hblock, ite_eq_left hi8, Nat.zero_mul, Nat.zero_add] at this
    rw [← this]
    simp [List.getD, hi]
  · show ((blockAt P logMemory 0).getD (region.start + i) 0).c0 = _
    rw [blockAt_getD, ite_eq_left (by omega), Nat.zero_mul, Nat.zero_add, hcell i hi]
    rfl

/-! ## The verifier -/

section
variable {m : Type → Type} [Monad m] [MonadSupport m] (hash : List UInt8 → m (List UInt8))

set_option maxHeartbeats 4000000 in
/-- **An accepted terminal proof, polynomials the opening binds, and no bad challenge: a valid
execution with the region in its memory.** If the terminal verifier accepts, then the opening's
verifier returned on three groups of statements (`groupedStatements`), on the roots the proof
gives for the execution and the helpers and on the fixed one; and of any three polynomials of
which these statements hold, the execution's over the base field, and any well-formed program
of `2^bytecodeLog` instructions that the fixed polynomial holds at its offset, no challenge
being bad (`GoodT`), the program has a valid execution on the public input whose memory holds
the region's values. The hash is any function. -/
theorem terminal_valid {whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig}
    {profile : Profile} {capacity : List F} {bytecodeLog : ℕ} {publicInput : List F}
    {region : Region} {fixed : Fixed} {proof : Proof}
    (h : MonadSupport.mayReturn (verifyTerminal hash whirConfig profile capacity bytecodeLog
      publicInput region fixed proof) true) :
    ∃ (nVars logMemory he hx hp fixedOffset : ℕ) (gamma alpha weight : EF)
      (beta eqPoint publicPoint regionPoint : List EF) (claims : List (List EF))
      (rounds : List (List EF × EF)) (cfg : WhirConfig) (primary helper : List F)
      (s₁ s₂ : KState),
      fixedProgramOffset nVars bytecodeLog fixed.programPrefix = some fixedOffset
      ∧ Ret (verifyWhirMany hash cfg batchingPowBits [primary, fixed.root, helper]
        (groupedStatements nVars logMemory bytecodeLog fixedOffset
          (layout logMemory bytecodeLog (wh3 he hx hp)).1 claims (rounds.map (·.2)) beta
          (wh3 he hx hp) (initialStatements nVars publicInput region publicPoint regionPoint)
          fixed.statements)) s₁ () s₂
      ∧ ∀ P Q H : List EF, (∀ i, IsBase (P.getD i 0)) →
        (∀ st ∈ (groupedStatements nVars logMemory bytecodeLog fixedOffset
          (layout logMemory bytecodeLog (wh3 he hx hp)).1 claims (rounds.map (·.2)) beta
          (wh3 he hx hp) (initialStatements nVars publicInput region publicPoint regionPoint)
          fixed.statements).getD 0 [], st.Holds P) →
        (∀ st ∈ (groupedStatements nVars logMemory bytecodeLog fixedOffset
          (layout logMemory bytecodeLog (wh3 he hx hp)).1 claims (rounds.map (·.2)) beta
          (wh3 he hx hp) (initialStatements nVars publicInput region publicPoint regionPoint)
          fixed.statements).getD 1 [], st.Holds Q) →
        (∀ st ∈ (groupedStatements nVars logMemory bytecodeLog fixedOffset
          (layout logMemory bytecodeLog (wh3 he hx hp)).1 claims (rounds.map (·.2)) beta
          (wh3 he hx hp) (initialStatements nVars publicInput region publicPoint regionPoint)
          fixed.statements).getD 2 [], st.Holds H) →
        ∀ program : Program, program.WellFormed → program.code.size = 2 ^ bytecodeLog →
          blockAt Q (bytecodeLog + 4) (fixedOffset >>> (bytecodeLog + 4))
            = program.bytecode.map EF.ofBase →
          GoodT P Q H gamma alpha weight beta eqPoint logMemory bytecodeLog fixedOffset
            program.bytecode (wh3 he hx hp) (layout logMemory bytecodeLog (wh3 he hx hp)).1
            rounds publicPoint regionPoint publicInput region →
          ∃ e : Execution, e.Valid Poseidon.permute program publicInput
            ∧ ∀ i, (hi : i < region.values.length) →
              e.memory.cell (region.start + i) = region.values[i] := by
  unfold verifyTerminal at h
  rw [MonadSupport.mayReturn_bind] at h
  obtain ⟨r, hr, hpure⟩ := h
  rw [MonadSupport.mayReturn_pure] at hpure
  obtain ⟨⟨u, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hpure.symm
  have h : Ret (verifyTerminalM hash whirConfig profile bytecodeLog publicInput region fixed)
      (KState.start capacity proof) u s' := hr
  unfold verifyTerminalM terminalBody at h
  simp only [ret_bind, ret_need] at h
  obtain ⟨_, _, ⟨-, rfl⟩, _, _, ⟨hvalid, rfl⟩, _, _, ⟨hpub, rfl⟩, _, _, -, _, _, -, _, _, -, _, _, -,
    _, _, -, dims, s1, hdims, _, _, ⟨-, rfl⟩, _, _, ⟨hlm, rfl⟩, _, _, ⟨hlb, rfl⟩, _, _,
    ⟨hmax, rfl⟩, _, _, ⟨hheights, rfl⟩, _, _, ⟨hfit, rfl⟩, _, _, ⟨-, rfl⟩, hrest⟩ := h
  have hdl := ret_readBase hdims
  obtain ⟨d0, d1, he, hx, hp, rfl⟩ : ∃ a b c d e, dims = [a, b, c, d, e] := by
    match dims, hdl with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  split at hrest
  · next cfg hcfg =>
    simp only [ret_bind, ret_need] at hrest
    obtain ⟨_, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, primary, s2, -, _, _, ⟨-, rfl⟩,
      fixedRoot, s3, -, _, _, ⟨hroot, rfl⟩, gamma, s4, -, _, s5, -, beta, s6, hbeta, hrest⟩ := hrest
    split at hrest
    · next fixedOffset hoffset =>
      simp only [ret_bind, ret_need] at hrest
      obtain ⟨_, _, ⟨-, rfl⟩, helper, s7, -, _, s8, -, eqPoint, s9, heq, alpha, s10, -, weight, s11,
        -, ⟨scPoint, scValue⟩, s12, hsc, claims, s13, hclaims, _, _, ⟨hfinal, rfl⟩, publicPoint,
        s14, hpp, regionPoint, s15, hrp, _, s16, hopen, -⟩ := hrest
      have hroot' := eq_of_beq hroot
      subst hroot'
      obtain ⟨rounds, hrounds, hclaim, rfl⟩ := ret_sumcheck hash hsc
      have hb4 := ret_drawEFs hash hbeta
      have heq' := ret_drawEFs hash heq
      have hpm := ret_drawEFs hash hpp
      have hrp' := ret_drawEFs hash hrp
      have hF := ret_mapM _ (fun (s : Section) (v : List EF) => v.length = s.claimCount)
        (fun x s b s' hb => ret_readEFs hb) _ hclaims
      -- the sizes
      have e1 : executionTable.maxLogHeight = 26 := rfl
      have e2 : extensionTable.maxLogHeight = 22 := rfl
      have e3 : poseidonTable.maxLogHeight = 22 := rfl
      have hh : ((decide (8 ≤ he.val) && decide (he.val ≤ executionTable.maxLogHeight))
          && ((decide (8 ≤ hx.val) && decide (hx.val ≤ extensionTable.maxLogHeight))
            && ((decide (8 ≤ hp.val) && decide (hp.val ≤ poseidonTable.maxLogHeight)) && true)))
          = true := hheights
      simp only [e1, e2, e3, Bool.and_eq_true, decide_eq_true_eq, and_true] at hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlm hlb hvalid
      have hmax' : max (((wh3 he.val hx.val hp.val).map (·.2)).foldl max 0) bytecodeLog ≤ d1.val :=
        of_decide_eq_true hmax
      have hoff : 2 ^ (bytecodeLog + 4) ∣ fixedOffset := by
        unfold fixedProgramOffset at hoffset
        split at hoffset
        · exact (Option.some.inj hoffset) ▸ Dvd.intro_left _ rfl
        · cases hoffset
      refine ⟨_, d1.val, he.val, hx.val, hp.val, fixedOffset, gamma, alpha, weight, beta, eqPoint,
        publicPoint, regionPoint, claims, rounds, cfg, primary, helper, s15, s16, hoffset, hopen,
        fun P Q H hbase hP hQ hH program hwf hsize hprog hgood => ?_⟩
      exact ⟨_, terminal_valid_for hwf hb4 hlm.1 hlm.2 (by omega) (le_trans (le_max_right _ _) hmax')
        hh.1.2 hh.2.1.2 hh.2.2.2
        (fun y hy => le_trans (le_trans (wh3_le_max _ _ _ y hy) (le_max_left _ _)) hmax')
        hsize hoff hprog (layout_core _ _ _) hF.length_eq.symm
        (fun x hx' => (List.forall₂_iff_zip.mp hF).2 hx')
        (fun s hs => by
          rw [heq']
          exact (le_foldl_max _ 0).2 _ (List.mem_map_of_mem hs))
        hclaim hrounds (eq_of_beq hfinal) hpm (eq_of_beq hpub) hvalid.1.2 hrp'
        (of_decide_eq_true hfit) hbase hP hQ hH hgood⟩
    · exact absurd hrest (not_ret_failure _ _ _)
  · exact absurd hrest (not_ret_failure _ _ _)

end

end ZkLeanVM.Terminal
