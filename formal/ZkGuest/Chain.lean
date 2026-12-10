module

public import ZkLeanVM.Chain.Tables
public import ZkLeanVM.Guest.Precompile
public import ZkLeanVM.Guest.Chunks

@[expose] public section

/-!
# What a program of the chain has in its memory

The chain's hypotheses (`Chain.Programs.Spec`) speak of the proofs an execution read
(`Verified`) and of the claims it reduced (`Reduced`). Here they are said of a run: it called
the function that reads a proof, or the one that reduces claims, with these in its memory
(`VerifiedAt`, `ReducedAt`); the claims are cells (`claimAt`), and so is what a lift hashes into
its public input (`leafAt`, `hashLeaf`).

What the called functions do is not said here: with these, `Chain.Programs.Ideal` asks it.

The programs are of `2^17` instructions: a claim of one is at a point of 21, and a lift's info is
136 cells.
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

/-- A claim after a bit is the claim at a half (`claim_of_half`). -/
theorem claimAt_half {H L : F} {k : ℕ} (i : Fin 2) (h0 : ef m H = if i = 0 then 0 else 1)
    (h : ∀ j ≤ k, ef m (H + natToF (5 * (j + 1))) = ef m (L + natToF (5 * j))) :
    claimAt m H (k + 1) = halfClaim i (claimAt m L k) := by
  simp only [claimAt, halfClaim, efs, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.mul_zero, show natToF 0 = 0 from rfl, add_zero, h0, h k le_rfl]
  congr 2
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj).le

/-! ## A lift's info -/

/-- A domain and its kind, then six zeros (`set_to_6_zeros`): the head of an info. -/
theorem cells_header {a x y : F} (h0 : cell m a = x) (h1 : cell m (a + 1) = y)
    (hz : ef m (a + 2) = 0) (h7 : cell m (a + 7) = 0) : cells m a 8 = [x, y, 0, 0, 0, 0, 0, 0] := by
  have z : ef m (a + 2) = ⟨0, 0, 0, 0, 0⟩ := hz
  simp only [ef, EF.mk.injEq, guest_code] at z
  rw [cells_eight, h0, h1, h7, z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2]

/-- **What a lift hashes into its public input** (`lifted_info`): its domain, the claim it
passes on, the capacity it read its chain under, and what it states. -/
def leafCells (info : StepInfo BClaim) : List F :=
  [1279677489, 1, 0, 0, 0, 0, 0, 0] ++ flatClaim info.claim ++ info.cap ++ info.statement

/-- **A lift's public input.** -/
def hashLeaf (info : StepInfo BClaim) : List F :=
  sliceHash permute 16 [136, 0, 0, 0, 0, 0, 0, 0] (leafCells info)

/-- The lift's info at `L`. -/
def leafAt (L : F) : StepInfo BClaim :=
  ⟨claimAt m (L + 8) 21, cells m (L + 120) 8, cells m (L + 128) 8⟩

theorem leafCells_leafAt {L : F} (h0 : cells m L 8 = [1279677489, 1, 0, 0, 0, 0, 0, 0])
    (h118 : cell m (L + 118) = 0) (h119 : cell m (L + 119) = 0) :
    leafCells (leafAt m L) = cells m L 136 := by
  have h2 : cells m (L + 118) 2 = [0, 0] := by
    simp only [cells, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, guest_code, h118, h119]
  rw [leafCells, leafAt, flatClaim_claimAt, ← h0,
    show (136 : ℕ) = 8 + (110 + (2 + (8 + 8))) from rfl, cells_add, cells_add, cells_add,
    cells_add]
  simp only [guest_code, h2, List.append_assoc]
  rfl

/-- The hash of the lift's info at `L`, from the Poseidon calls a guest makes for it. -/
theorem hashLeaf_leafAt {L s o : F} (h0 : cells m L 8 = [1279677489, 1, 0, 0, 0, 0, 0, 0])
    (h118 : cell m (L + 118) = 0) (h119 : cell m (L + 119) = 0)
    (hiv : cells m s 8 = [136, 0, 0, 0, 0, 0, 0, 0])
    (hpos : ∀ j < 16, Pos permute m (s + natToF (8 * j)) (L + natToF (8 * j))
      (s + natToF (8 * (j + 1))) true none true)
    (hl : Pos permute m (s + natToF (8 * 16)) (L + natToF (8 * 16)) o false none true) :
    cells m (o + 8) 8 = hashLeaf permute (leafAt m L) := by
  rw [hashLeaf, leafCells_leafAt m h0 h118 h119, ← hiv]
  exact (sliceHash_pos permute m 16 s L o hpos hl).symm

/-! ## A call -/

variable (program : Program)

/-- **A proof was read**: the run called the function at `pc` (`recursion`) with a public input
`x` and a capacity `cap`, and it left the claim `c`. -/
def VerifiedAt (pc : F) (e : Execution) (cap x : List F) (c : BClaim) : Prop :=
  ∃ d fp, After permute program e.memory e.steps d ⟨pc, fp⟩
    ∧ cells e.memory (cell e.memory (fp + 2)) 8 = x
    ∧ cells e.memory (cell e.memory (fp + 3)) 8 = cap
    ∧ claimAt e.memory (cell e.memory (fp + 4)) 21 = c

/-- **Claims were reduced**: the run called the function at `pc` with the claims `cs`, at
points of `k`, and where the one it leaves is, `out`. -/
def ReducedAt (pc : F) (k : ℕ) (e : Execution) (cs : List BClaim) (out : BClaim) : Prop :=
  ∃ d fp, After permute program e.memory e.steps d ⟨pc, fp⟩
    ∧ (List.range (cell e.memory (fp + 3)).val).map
        (fun j => claimAt e.memory (cell e.memory (cell e.memory (fp + 2) + natToF j)) k) = cs
    ∧ claimAt e.memory (cell e.memory (fp + 4)) k = out

end ZkGuest
