module

public import ZkLeanVM.Chain.Input
public import ZkLeanVM.Chain.Tree
public import ZkLeanVM.ExtField
public import Mathlib.Data.List.GetD
public import ZkLeanVM.Guest.Precompile
public import ZkLeanVM.Guest.Chunks

@[expose] public section

/-!
# What a program of the chain has in its memory

The chain's hypotheses (`Chain.Programs.Spec`) speak of the proofs an execution read
(`Verified`) and of the claims it reduced (`Reduced`). Here they are said of a run: it called
the function that reads a proof, or the one that reduces claims, with these in its memory
(`VerifiedAt`, `ReducedAt`); the claims are cells (`claimAt`), and so is what a step or its
lift hashes into its public input (`infoAt`, `hashStep`, `hashLeaf`).

What the called functions do is not said here: with these, `Chain.Programs.Ideal` asks it.

The programs are of `2^17` instructions: a claim of one is at a point of 21, and an info is 136
cells.
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain

variable (permute : List F → List F) (m : Memory)

/-! ## A claim, as cells -/

/-- The `k` extension elements from `a`. -/
def efs (a : F) (k : ℕ) : List EF := (List.range k).map fun j => ef m (a + natToF (5 * j))

/-- **The claim at `a`**: a point of `k` elements, then a value. -/
def claimAt (a : F) (k : ℕ) : BClaim := (efs m a k, ef m (a + natToF (5 * k)))

theorem efs_succ (a : F) (k : ℕ) :
    efs m a (k + 1) = efs m a k ++ [ef m (a + natToF (5 * k))] := by
  simp [efs, List.range_succ]

theorem flat_efs (a : F) : ∀ k, (efs m a k).flatMap EF.toList = cells m a (5 * k)
  | 0 => rfl
  | k + 1 => by
    rw [efs_succ, List.flatMap_append, flat_efs a k, Nat.mul_succ, cells_add, cells_five]
    simp

/-- A claim's cells (`flatten_bytecode_claim`) are the memory's. -/
theorem flatClaim_claimAt (a : F) (k : ℕ) :
    flatClaim (claimAt m a k)
      = cells m a (5 * (k + 1)) ++ List.replicate ((8 - 5 * (k + 1) % 8) % 8) 0 := by
  simp only [flatClaim, claimAt]
  rw [← efs_succ, flat_efs, length_cells]

theorem flatMap_toList_inj : ∀ (l l' : List EF), l.length = l'.length →
    l.flatMap EF.toList = l'.flatMap EF.toList → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | ⟨a0, a1, a2, a3, a4⟩ :: l, ⟨b0, b1, b2, b3, b4⟩ :: l', h, e => by
    simp only [List.flatMap_cons, EF.toList, List.cons_append, List.nil_append,
      List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := e
    rw [flatMap_toList_inj l l' (by simpa using h) e]

/-- The claim at `a` is the one whose cells the memory has from `a`. -/
theorem claimAt_eq (c : BClaim) {a : F}
    (h : cells m a (5 * (c.1.length + 1)) = (c.1 ++ [c.2]).flatMap EF.toList) :
    claimAt m a c.1.length = c := by
  rw [← flat_efs, efs_succ] at h
  obtain ⟨h1, h2⟩ := List.append_inj' (flatMap_toList_inj _ _ (by simp [efs]) h) rfl
  exact Prod.ext h1 (List.cons.inj h2).1

/-- The cells of a region the memory holds. -/
theorem cells_of_region {start : ℕ} {values : List F}
    (h : ∀ i, (hi : i < values.length) → m.cell (start + i) = values[i]) (off n : ℕ)
    (hlen : off + n ≤ values.length) (hP : start + off + n ≤ P) :
    cells m (natToF (start + off)) n = (values.drop off).take n := by
  refine List.ext_getElem (by rw [length_cells, List.length_take, List.length_drop]; omega)
    fun i h1 h2 => ?_
  rw [length_cells] at h1
  rw [List.getElem_take, List.getElem_drop, ← h (off + i) (by omega)]
  simp only [cells, List.getElem_map, List.getElem_range, cell]
  congr 1
  show ((start + off) % P + i % P) % P = start + (off + i)
  rw [Nat.mod_eq_of_lt (a := start + off) (by omega), Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- A claim after a bit is the claim at a half (`claim_of_half`). -/
theorem claimAt_half {H L : F} {k : ℕ} (i : Fin 2) (h0 : ef m H = if i = 0 then 0 else 1)
    (h : ∀ j ≤ k, ef m (H + natToF (5 * (j + 1))) = ef m (L + natToF (5 * j))) :
    claimAt m H (k + 1) = halfClaim i (claimAt m L k) := by
  simp only [claimAt, halfClaim, efs, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.mul_zero, show natToF 0 = 0 from rfl, add_zero, h0, h k le_rfl]
  congr 2
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj).le

/-- Eight cells set to zero, as two extension elements that overlap (`set_to_8_zeros`). -/
theorem cells_eight_zero {a : F} (h : ef m a = 0) (h' : ef m (a + 3) = 0) :
    cells m a 8 = List.replicate 8 0 := by
  have z : ef m a = ⟨0, 0, 0, 0, 0⟩ := h
  have z' : ef m (a + 3) = ⟨0, 0, 0, 0, 0⟩ := h'
  simp only [ef, EF.mk.injEq, guest_code] at z z'
  rw [cells_eight, z.1, z.2.1, z.2.2.1, z'.1, z'.2.1, z'.2.2.1, z'.2.2.2.1, z'.2.2.2.2]
  rfl

/-! ## A step's info, and its lift's -/

/-- A domain and its kind, then six zeros (`set_to_6_zeros`): the head of an info. -/
theorem cells_header {a x y : F} (h0 : cell m a = x) (h1 : cell m (a + 1) = y)
    (hz : ef m (a + 2) = 0) (h7 : cell m (a + 7) = 0) : cells m a 8 = [x, y, 0, 0, 0, 0, 0, 0] := by
  have z : ef m (a + 2) = ⟨0, 0, 0, 0, 0⟩ := hz
  simp only [ef, EF.mk.injEq, guest_code] at z
  rw [cells_eight, h0, h1, h7, z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2]

/-- **What a step, or its lift, hashes into its public input**: a head with its domain, the
claim it passes on, the capacity it read its proofs under, and what it states. -/
def infoCells (head : List F) (info : StepInfo BClaim) : List F :=
  head ++ flatClaim info.claim ++ info.cap ++ info.statement

/-- The hash of an info: a public input. -/
def hashInfo (head : List F) (info : StepInfo BClaim) : List F :=
  sliceHash permute 16 [136, 0, 0, 0, 0, 0, 0, 0] (infoCells head info)

/-- A step's head (`"PCD1"`). -/
def stepHead : List F := [1346585649, 0, 0, 0, 0, 0, 0, 0]

/-- A lift's head (`"LFT1"`). -/
def leafHead : List F := [1279677489, 1, 0, 0, 0, 0, 0, 0]

/-- **A step's public input.** -/
def hashStep (info : StepInfo BClaim) : List F := hashInfo permute stepHead info

/-- **A lift's public input.** -/
def hashLeaf (info : StepInfo BClaim) : List F := hashInfo permute leafHead info

/-- The info at `L`. -/
def infoAt (L : F) : StepInfo BClaim :=
  ⟨claimAt m (L + 8) 21, cells m (L + 120) 8, cells m (L + 128) 8⟩

/-- Every cell of the record must be readable. Values of the total memory function
outside its declared size do not belong to the VM execution. -/
def ReadsInfo (e : Execution) (info : StepInfo BClaim) : Prop :=
  ∃ L, InN e.memory L 136 ∧ info = infoAt e.memory L

/-- The seventeen calls each read eight cells from the record as their right input. -/
theorem info_in_memory {L s o : F}
    (hpos : ∀ j < 16, Pos permute m (s + natToF (8 * j)) (L + natToF (8 * j))
      (s + natToF (8 * (j + 1))) true none true)
    (hl : Pos permute m (s + natToF (8 * 16)) (L + natToF (8 * 16)) o false none true) :
    InN m L 136 := by
  have chunk : ∀ j ≤ 16, InN m (L + natToF (8 * j)) 8 := by
    intro j hj
    rcases hj.lt_or_eq with hj | rfl
    · exact (hpos j hj).2.2.1
    · exact hl.2.2.1
  intro i hi
  have h := chunk (i / 8) (by omega) (i % 8) (by omega)
  rwa [add_assoc, ← natToF_add, Nat.div_add_mod] at h

private theorem infoAt_congr {m' : Memory} {L : F} (hin : InN m L 136)
    (hc : ∀ i, i < m.size → m.cell i = m'.cell i) :
    infoAt m L = infoAt m' L := by
  have segment (off n : ℕ) (h : off + n ≤ 136) :
      cells m (L + natToF off) n = cells m' (L + natToF off) n := by
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [add_assoc, ← natToF_add]
    exact hc _ (hin _ (by omega))
  have hclaim : claimAt m (L + 8) 21 = claimAt m' (L + 8) 21 := by
    have hs := segment 8 110 (by decide)
    rw [show natToF 8 = 8 from rfl] at hs
    apply claimAt_eq m (claimAt m' (L + 8) 21)
    have len : (claimAt m' (L + 8) 21).1.length = 21 := by simp [claimAt, efs]
    rw [len]
    refine hs.trans ?_
    change cells m' (L + 8) (5 * (21 + 1)) = _
    rw [← flat_efs, efs_succ]
    rfl
  have cap := segment 120 8 (by decide)
  have st := segment 128 8 (by decide)
  rw [show natToF 120 = 120 from rfl] at cap
  rw [show natToF 128 = 128 from rfl] at st
  rw [infoAt, infoAt, hclaim, cap, st]

/-- The records seen by an execution depend only on its readable memory. -/
theorem readsInfo_congr {e e' : Execution} (hs : e.memory.size = e'.memory.size)
    (hc : ∀ i, i < e.memory.size → e.memory.cell i = e'.memory.cell i) :
    ReadsInfo e = ReadsInfo e' := by
  have hmem (L : F) : InN e.memory L 136 ↔ InN e'.memory L 136 := by
    simp only [InN, In, hs]
  funext info
  apply propext
  constructor
  · rintro ⟨L, hin, rfl⟩
    exact ⟨L, (hmem L).mp hin, infoAt_congr _ hin hc⟩
  · rintro ⟨L, hin, rfl⟩
    have hi := (hmem L).mpr hin
    exact ⟨L, hi, (infoAt_congr _ hi hc).symm⟩

theorem infoCells_infoAt {L : F} {head : List F} (h0 : cells m L 8 = head)
    (h118 : cell m (L + 118) = 0) (h119 : cell m (L + 119) = 0) :
    infoCells head (infoAt m L) = cells m L 136 := by
  have h2 : cells m (L + 118) 2 = [0, 0] := by
    simp only [cells, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, guest_code, h118, h119]
  rw [infoCells, infoAt, flatClaim_claimAt, ← h0,
    show (136 : ℕ) = 8 + (110 + (2 + (8 + 8))) from rfl, cells_add, cells_add, cells_add,
    cells_add]
  simp only [guest_code, h2, List.append_assoc]
  rfl

/-- The hash of the info at `L`, from the Poseidon calls a guest makes for it. -/
theorem hashInfo_infoAt {L s o : F} {head : List F} (h0 : cells m L 8 = head)
    (h118 : cell m (L + 118) = 0) (h119 : cell m (L + 119) = 0)
    (hiv : cells m s 8 = [136, 0, 0, 0, 0, 0, 0, 0])
    (hpos : ∀ j < 16, Pos permute m (s + natToF (8 * j)) (L + natToF (8 * j))
      (s + natToF (8 * (j + 1))) true none true)
    (hl : Pos permute m (s + natToF (8 * 16)) (L + natToF (8 * 16)) o false none true) :
    cells m (o + 8) 8 = hashInfo permute head (infoAt m L) := by
  rw [hashInfo, infoCells_infoAt m h0 h118 h119, ← hiv]
  exact (sliceHash_pos permute m 16 s L o hpos hl).symm

/-! ## A test, a count -/

/-- The cells a guest tests `x ≠ 0` with: `z` is zero if `x` is, and one if not. -/
theorem nonzero_test {x y z w : F} (h1 : z = x * y) (h2 : 1 = w + z) (h3 : 0 = w * x) :
    (x = 0 → z = 0) ∧ (x ≠ 0 → z = 1) := by
  refine ⟨fun h => by rw [h1, h, zero_mul], fun h => ?_⟩
  rcases mul_eq_zero.mp h3.symm with hw | hx
  · rw [hw, zero_add] at h2
    exact h2.symm
  · exact absurd hx h

/-- A guest's `a ≤ 2`: `a` and what it lacks of two are both addresses of the memory, which
has at most `2^26` cells. -/
theorem le_two_of_in {a b : F} (hm : m.size ≤ 2 ^ 26) (ha : In m a) (hb : In m b)
    (h : 2 = a + b) : a.val ≤ 2 := by
  have h' : 2 = (a.val + b.val) % P := (congrArg Fin.val h).trans (Fin.val_add a b)
  unfold In at ha hb
  unfold P at h'
  omega

theorem natToF_inj {a b : ℕ} (ha : a < P) (hb : b < P) (h : natToF a = natToF b) : a = b := by
  have h' : a % P = b % P := congrArg Fin.val h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

theorem natToF_two_mul (j : ℕ) : natToF (2 * j) = 2 * natToF j :=
  Fin.ext ((Nat.mul_mod_mod 2 j P).symm.trans (Fin.val_mul 2 (natToF j)).symm)

theorem natToF_eight_mul (j : ℕ) : natToF (8 * j) = 8 * natToF j :=
  Fin.ext ((Nat.mul_mod_mod 8 j P).symm.trans (Fin.val_mul 8 (natToF j)).symm)

theorem val_two_mul {a : F} (h : a.val ≤ 2) : (2 * a).val = 2 * a.val :=
  (Fin.val_mul 2 a).trans (Nat.mod_eq_of_lt (show 2 * a.val < P by unfold P; omega))

/-- A list read two by two. -/
theorem map_range_pairs {α β : Type} (g h : α → β) : ∀ (l : List α) (f : ℕ → β),
    (∀ i (hi : i < l.length), f (2 * i) = g l[i] ∧ f (2 * i + 1) = h l[i]) →
    (List.range (2 * l.length)).map f = l.flatMap fun c => [g c, h c]
  | [], _, _ => rfl
  | a :: l, f, H => by
    have h0 := H 0 (by simp)
    have ih := map_range_pairs g h l (fun i => f (i + 2)) fun i hi => by
      have := H (i + 1) (by simpa using hi)
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_right_comm _ 2 1,
        List.getElem_cons_succ] using this
    rw [List.length_cons, Nat.mul_add, Nat.mul_one, List.range_succ_eq_map,
      List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.flatMap_cons, List.cons_append,
      List.nil_append, ← ih]
    exact congrArg₂ _ h0.1 (congrArg₂ _ h0.2 rfl)

/-! ## A program of well-formed instructions -/

/-- An instruction is well formed, computed. -/
def wfb : Instruction → Bool
  | .poseidon16 _ _ _ offset _ => decide ((offset.getD 0).val < 2 ^ 26)
  | .extensionOp _ _ size _ _ => decide (size < 2 ^ 24)
  | _ => true

/-- A program of well-formed instructions, checked chunk by chunk, is well formed. -/
theorem ofChunks_wellFormed {cs : List (Array Instruction)}
    (h : cs.all (fun c => c.toList.all wfb) = true) : (ofChunks cs).WellFormed := by
  intro j hj
  have hmem : (ofChunks cs).code[j] ∈ cs.flatMap Array.toList := by
    simp only [ofChunks, List.getElem_toArray]
    exact List.getElem_mem _
  obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hmem
  have hw := List.all_eq_true.mp (List.all_eq_true.mp h c hc) _ hi
  generalize (ofChunks cs).code[j] = i at hw
  cases i <;> simp_all [wfb, Instruction.WellFormed]

/-! ## A call -/

variable (program : Program)

/-- A valid execution's public input is its memory's first cells. -/
theorem cells_publicInput {x : List F} {e : Execution} (h : e.Valid permute program x) :
    cells e.memory 0 8 = x := by
  obtain ⟨-, hlen, hpub, -⟩ := h
  refine List.ext_getElem (by rw [length_cells, hlen]; rfl) fun i h1 h2 => ?_
  rw [← hpub i h2]
  simp only [cells, List.getElem_map, List.getElem_range, cell, zero_add]
  rw [length_cells] at h1
  exact congrArg _ (Nat.mod_eq_of_lt (by unfold P; omega))

/-- **A proof was read**: the run called the function at `pc` (`recursion`) with a public input
`x` and a capacity `cap`, and it left the claim `c`. -/
def VerifiedAt (pc : F) (e : Execution) (cap x : List F) (c : BClaim) : Prop :=
  ∃ d fp, After permute program e.memory e.steps d ⟨pc, fp⟩
    ∧ cells e.memory (cell e.memory (fp + 2)) 8 = x
    ∧ cells e.memory (cell e.memory (fp + 3)) 8 = cap
    ∧ claimAt e.memory (cell e.memory (fp + 4)) 21 = c

/-- **A rule was asked**: the run called the function at `pc` (`step_statement`) with the count
of the children, what they state, then zeros up to `mx` children, and where what the step
states is. -/
def StatedAt (pc : F) (mx : ℕ) (e : Execution) (cs : List (List F)) (s : List F) : Prop :=
  ∃ d fp, After permute program e.memory e.steps d ⟨pc, fp⟩
    ∧ cell e.memory (fp + 2) = natToF cs.length
    ∧ (∀ i (hi : i < cs.length),
      cells e.memory (cell e.memory (fp + 3) + natToF (8 * i)) 8 = cs[i])
    ∧ (∀ i, cs.length ≤ i → i < mx →
      cells e.memory (cell e.memory (fp + 3) + natToF (8 * i)) 8 = List.replicate 8 0)
    ∧ cells e.memory (cell e.memory (fp + 4)) 8 = s

/-- **Claims were reduced**: the run called the function at `pc` with the claims `cs`, at
points of `k`, and where the one it leaves is, `out`. -/
def ReducedAt (pc : F) (k : ℕ) (e : Execution) (cs : List BClaim) (out : BClaim) : Prop :=
  ∃ d fp, After permute program e.memory e.steps d ⟨pc, fp⟩
    ∧ (List.range (cell e.memory (fp + 3)).val).map
        (fun j => claimAt e.memory (cell e.memory (cell e.memory (fp + 2) + natToF j)) k) = cs
    ∧ claimAt e.memory (cell e.memory (fp + 4)) k = out

end ZkGuest
