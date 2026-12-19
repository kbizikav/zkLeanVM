module

public import ZkLeanVM.Extract.Terminal

@[expose] public section

/-!
# The first commitment behind the returned execution

A successful replay may select any valid list element. Every selected
element must still come from the first word of the submitted proof.
-/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Whir ZkLeanVM.Vm
open Polynomial Decoder CompPoly ZkStatement.Rpm ZkLeanVM.Terminal

namespace Transform

variable {h k m s a : ℕ} {u : Masked.ColumnTable}

private theorem coefficients_part (q : Candidate) (size : q.val.size ≤ k) :
    part (coefficients k q) = q.toPoly := by
  have deg : q.toPoly.degree < k := by
    rw [← CPolynomial.degree_toPoly]
    exact CPolynomial.mem_degreeLT.mp (CPolynomial.mem_degreeLT_iff_size_le.mpr size)
  ext i
  rw [part_coeff]
  by_cases hi : i < k
  · rw [← CPolynomial.coeff_toPoly]
    simp only [coefficients, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    rfl
  · rw [degree_lt_iff_coeff_zero] at deg
    rw [deg i (Nat.le_of_not_lt hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa [coefficients] using Nat.le_of_not_lt hi)]
    rfl

private theorem eval_base (cs : List EF) (base : cs.map frob = cs) (x : F) :
    IsBase ((ofCoeffs cs).eval (EF.ofBase x)) := by
  apply isBase_of_frob
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hc, hs⟩ := List.cons.inj base
    rw [ofCoeffs_cons, eval_add, eval_mul, eval_X, eval_C, map_add, map_mul, ih hs, hc, frob_ofBase]

private theorem value_eq (small : h ≤ 24) (c : ℕ) (j : ℕ) (hj : j < 2 ^ h)
    (baseRow : (u j).map frob = u j) (size : (column h small u c).val.size ≤ k) :
    (ofCoeffs (coefficients k (column h small u c))).eval (domPt h j) = (u j).getD c 0 := by
  have fixed := congrArg (fun r : List EF => r.getD c 0) baseRow
  have rhs : IsBase ((u j).getD c 0) := by
    apply isBase_of_frob
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at fixed ⊢
    generalize (u j)[c]? = t at fixed ⊢
    cases t
    · exact map_zero _
    · exact fixed
  have lhs : IsBase ((ofCoeffs (coefficients k (column h small u c))).eval (domPt h j)) :=
    eval_base _ (by simp [coefficients, List.map_map, Function.comp_def, frob_ofBase]) _
  rw [lhs, rhs]
  apply congrArg EF.ofBase
  change project ((ofCoeffs (coefficients k (column h small u c))).eval
    (EF.ofBase (fromK (base h j)))) = project ((u j).getD c 0)
  rw [← part_eval, coefficients_part _ size]
  exact value small u c ⟨j, hj⟩

private theorem exact_word (small : h ≤ 24) (limit : a ≤ 2^h)
    (width : ∀ j < 2^h, (u j).length = 2^s)
    (baseRows : ∀ j < 2^h, (u j).map frob = u j)
    (short : ∀ c < 2^s, (column h small u c).val.size ≤ k) :
    CClose (2^h) k (2^s) (domPt h) a u
      ((List.range (2^s)).map fun c => ofCoeffs (coefficients k (column h small u c))) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_ofCoeffs, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa [coefficients] using hj)]
    rfl
  · refine limit.trans ?_
    conv_lhs => rw [← Finset.card_range (2^h)]
    apply Finset.card_le_card
    intro j hj
    have hj' := Finset.mem_range.mp hj
    refine mem_CAgr.mpr ⟨hj', ?_⟩
    apply List.ext_getElem
    · simp [width _ hj']
    intro c hc _
    have hc' := hc.trans_eq (width j hj')
    simp only [colLeaf, List.getElem_map, List.getElem_range, value_eq small c j hj'
      (baseRows _ hj') (short c hc')]
    simp [List.getD_eq_getElem?_getD, hc]

theorem tryTable_source {tab : List EF}
    (size : 2^m ≤ k) (field : 2^m ≤ Fintype.card EF) (limit : a ≤ 2^h)
    (width : ∀ j < 2^h, (u j).length = 2^s)
    (baseRows : ∀ j < 2^h, (u j).map frob = u j)
    (ok : tryTable h k m s u = some tab) :
    ∃ cols, CClose (2^h) k (2^s) (domPt h) a u cols ∧ tab = colTable m cols := by
  unfold tryTable at ok
  split at ok
  case isFalse => contradiction
  next small =>
    dsimp only at ok
    split at ok
    case isFalse => contradiction
    next short =>
      obtain rfl := Option.some.inj ok
      have le (c : ℕ) (hc : c < 2^s) : (column h small u c).val.size ≤ k :=
        of_decide_eq_true (List.all_eq_true.mp short _ (List.mem_map_of_mem
          (f := column h small u) (List.mem_range.mpr hc)))
      refine ⟨_, exact_word small limit width baseRows le, ?_⟩
      rw [colTable, List.flatMap_map, List.flatMap_map]
      exact List.flatMap_congr fun c _ =>
        (unInv_ofCoeffs field _ (by simpa [coefficients] using size)).symm

end Transform

theorem decodeTables_source {h k m s a : ℕ} {u : Masked.ColumnTable}
    {scalar : Masked.Scalar} {tab : List EF} (size : 2^m ≤ k)
    (field : 2^m ≤ Fintype.card EF) (limit : a ≤ 2^h)
    (width : ∀ j < 2^h, (u j).length = 2^s)
    (baseRows : ∀ j < 2^h, (u j).map frob = u j)
    (mem : tab ∈ decodeTables scalar h k m s a u) :
    ∃ cols, CClose (2^h) k (2^s) (domPt h) a u cols ∧ tab = colTable m cols := by
  let data := Masked.row (Masked.cache (2^h) u)
  suffices ∃ cols, CClose (2^h) k (2^s) (domPt h) a data cols ∧ tab = colTable m cols by
    obtain ⟨cols, close, eq⟩ := this
    exact ⟨cols, CClose.congr (Masked.cache_eq _) close, eq⟩
  simp only [decodeTables] at mem
  split at mem
  · next t ok =>
      obtain rfl := List.mem_singleton.mp mem
      exact Transform.tryTable_source size field limit
        (fun j hj => by rw [show data j = u j from Masked.cache_eq _ _ hj]; exact width j hj)
        (fun j hj => by rw [show data j = u j from Masked.cache_eq _ _ hj]; exact baseRows j hj) ok
  · obtain ⟨cs, found, rfl⟩ := List.mem_map.mp mem
    obtain ⟨len, close⟩ := Masked.sound ((Nat.two_pow_pos _).trans_le size) found
    refine ⟨_, close, ?_⟩
    rw [colTable, List.flatMap_map]
    exact List.flatMap_congr fun c hc =>
      (unInv_ofCoeffs field c (size.trans (len c hc).ge)).symm

variable (backend : Decoder.Backend)

/-- The agreement guarantee applies even to a rejected proof or a forged log.
It concerns the word reconstructed by the extractor, including its defaults. -/
theorem extract_source {rows : List ProfileRow} (ok : rows.all decoderChecks = true)
    {p : Program} {x : List F} {log : Log} {b : Proof} {e : Execution}
    (hit : extract backend rows p x log b = some e) :
    ∃ (d : ZkHeader) (r : ProfileRow) (cols : List EF[X]),
      selectRow rows (logCode p) b.transcript = some (d, r) ∧
      ZClose0 r.cfg (certA r.certificates 0)
        (Merkle.word (index log).get (firstRoot b.transcript) (2^(r.cfg.oracle 0).fold)) cols ∧
      e = d.recover (logCode p) (colTable (r.cfg.oracle 1).vars cols) := by
  unfold extract at hit
  split at hit
  case isFalse => contradiction
  have mem := List.mem_of_find?_eq_some hit
  simp only [executionCandidates_eq] at mem
  split at mem
  · contradiction
  next d r selected =>
    have hr := (selectRow_spec selected).1
    obtain ⟨t, member, rfl⟩ := List.mem_map.mp mem
    have check := List.all_eq_true.mp ok _ hr
    obtain ⟨_, size, field⟩ := decoder_complete backend check
    obtain ⟨_, _, _, _, _, _, _, _, limit⟩ := of_decide_eq_true check
    obtain ⟨cols, close, rfl⟩ := decodeTables_source size field limit
      (fun _ _ => length_zkTable _ _ _ _ _) (fun _ _ => zkTable_base _ _ _ _) member
    exact ⟨_, _, _, selected, close, unpack_eq ..⟩

namespace Plain

private theorem block {cs : List EF[X]} {b : ℕ} (hb : b < cs.length) (m : ℕ) :
    blockAt (colTable m cs) m b = unInv m cs[b] := by
  have room : (b + 1) * 2^m ≤ (colTable m cs).length := by
    rw [length_colTable]
    exact Nat.mul_le_mul_right _ hb
  have startLen : (colTable m (cs.take b)).length = b * 2^m := by
    rw [length_colTable, List.length_take, min_eq_left hb.le]
  have parts : colTable m cs = colTable m (cs.take b) ++ colTable m (cs.drop b) := by
    rw [← colTable_append, List.take_append_drop]
  rw [← take_drop_eq_blockAt room, parts, ← startLen, List.drop_left, List.drop_eq_getElem_cons hb]
  rw [colTable, List.flatMap_cons]
  exact List.take_left' (length_unInv _ _)

theorem close_table {h m s a : ℕ} {u : Masked.ColumnTable} {cs : List EF[X]}
    (close : CClose (2^h) (2^m) (2^s) (domPt h) a u cs) :
    Close (2^h) m s (domPt h) a u (colTable m cs) := by
  have eq (x : EF) : encLeaf m s (colTable m cs) x = colLeaf cs x := by
    apply List.ext_getElem
    · rw [length_encLeaf, length_colLeaf, close.1]
    intro b _ hb
    have bound : b < cs.length := hb.trans_eq (length_colLeaf ..)
    have degree := natDegree_le_of_degree_lt_nat (close.2.1 _ (List.getElem_mem bound))
    simp only [encLeaf, colLeaf, List.getElem_map, List.getElem_range]
    rw [block bound, ← eval_uni m _ _ (length_unInv ..), uni_unInv _ _ degree]
  exact ⟨by rw [length_colTable, close.1, pow_add], by simpa only [Agr, eq, CAgr] using close.2.2⟩

theorem source {cfg : WhirConfig} {a mult : ℕ} {w : Word} {t : List EF}
    (ok : checks cfg a mult = true) (mem : t ∈ decode backend cfg a mult w) :
    Close0 cfg a w t := by
  simp only [checks, decide_eq_true_eq] at ok
  obtain ⟨_, _, _, limit, _, _, _, _, field⟩ := ok
  obtain ⟨_, close, rfl⟩ := decodeTables_source le_rfl (by rw [card_EF]; exact field) limit
    (fun _ _ => length_tableOf _ _ _ _ _) (fun _ _ => tableOf_base _ _ _ _) mem
  exact close_table close

end Plain

theorem plainExecutions_source {cfg : WhirConfig} {a mult lb : ℕ} {t : Array F}
    {get : List F → Word} {e : Execution} (ok : Plain.checks cfg a mult = true)
    (mem : e ∈ plainExecutions backend cfg a mult lb t get) :
    Committed cfg a lb t get e := by
  simp only [plainExecutions] at mem
  split at mem
  case h_2 => contradiction
  next d head =>
    split at mem
    case isFalse => contradiction
    next bounds =>
      obtain ⟨msg, close, rfl⟩ := List.mem_map.mp mem
      have hdr : 16 ≤ t.size ∧ d.cells = (t.extract 0 8).toList.take 5 := by
        unfold readHeader at head
        split at head
        case isTrue => contradiction
        next long =>
          split at head
          · rename_i parsed
            obtain rfl := Option.some.inj head
            exact ⟨Nat.le_of_not_lt long, parsed.symm⟩
          · contradiction
      exact ⟨d, msg, bounds, hdr.1, hdr.2, Plain.source backend ok close, unpack_eq ..⟩

end ZkLeanVM.Extract
