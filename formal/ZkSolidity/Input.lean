module

public import ZkLeanVM.Chain.Input
public import ZkLeanVM.Terminal.Keccak

@[expose] public section

/-!
# Inputs to LeanVmGroupedTerminalVerifier.verify

The argument called `pinned` in Solidity goes over the wire. Its configuration must be
selected by the caller independently of the proof. Only the two evaluation claims, the
application root, the root value, the transcript and the opening bytes come from the proof.
-/

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal ZkLeanVM.Chain

abbrev ConfigTable := Nat → Nat → Option WhirConfig

structure Key where
  cfg : WhirConfig
  bytecodeLog : Nat
  initialCapacity : List F
  liftedCapacity : List F
  fixedRoot : List F

/-- The checking table and profile authorize this key. All conditions are independent
of the proof, its dimensions and the actual Fiat–Shamir draws. -/
structure Key.Pinned (k : Key) (table : ConfigTable) (profile : Profile) : Prop where
  capacity : k.initialCapacity.length = 8
  lifted : k.liftedCapacity.length = 8
  root : k.fixedRoot.length = 8
  fits : profile.fits k.cfg.numVariables = true
  valid : (profile.valid && !profile.zkWhir && profile.securityBits ≤ 120) = true
  tableRow : table profile.logInvRate k.cfg.numVariables = some k.cfg
  rate : k.cfg.logInvRate = profile.logInvRate
  first : k.cfg.firstFoldingFactor = profile.firstFoldingFactor
  subsequent : k.cfg.subsequentFoldingFactor = profile.subsequentFoldingFactor
  reduction : k.cfg.rsDomainInitialReductionFactor = profile.rsDomainInitialReductionFactor
  coeffs : k.cfg.maxNumVariablesToSendCoeffs = profile.maxNumVariablesToSendCoeffs
  rounds : k.cfg.rounds.length = k.cfg.nRounds + 1

/-- Solidity's proof after reading the field and extension elements. The openings
are transported in batches and have no entry in the Fiat–Shamir transcript. -/
structure Submission where
  applicationRoot : List F
  spark : BClaim
  lift : BClaim
  rootValue : EF
  transcript : Array F
  openings : List UInt8

def Key.padding (k : Key) : Nat := k.cfg.numVariables - k.bytecodeLog - 6

def Key.sparkPrefix (k : Key) : List EF := List.replicate (k.padding + 1) 0

def Key.liftPrefix (k : Key) : List EF := List.replicate k.padding 0 ++ [1, 0]

/-- The ABI stores the higher-dimensional claim first. The public VM region
stores the Lift first, separated from the other claim by the capacity. -/
def flattenClaim (c : BClaim) : List F :=
  let xs := c.1.flatMap EF.toList ++ c.2.toList
  xs ++ List.replicate (((c.1.length + 1) * 5 + 7) / 8 * 8 - xs.length) 0

def publicNodeInfo (k : Key) (b : Submission) : List F :=
  [1313817649, 2, 0, 0, 0, 0, 0, 0].map natToF ++ flattenClaim b.lift ++ k.liftedCapacity ++
    flattenClaim b.spark ++ b.applicationRoot

def checkClaims (k : Key) (b : Submission) : Bool :=
  b.spark.1.length == k.bytecodeLog + 5 && b.lift.1.length == k.bytecodeLog + 4 &&
  b.applicationRoot.length == 8 && (publicNodeInfo k b).length == 256 &&
  k.bytecodeLog + 6 ≤ k.cfg.numVariables

def fixedClaims (k : Key) (b : Submission) : List SparseStatement :=
  [{ totalNumVariables := k.cfg.numVariables, point := k.sparkPrefix ++ b.spark.1,
     values := [(0, b.spark.2)] },
   { totalNumVariables := k.cfg.numVariables, point := k.liftPrefix ++ b.lift.1,
     values := [(0, b.lift.2)] }]

/-- The first four words contain the tag, count, total encoded length and padding.
The two selectors are zero even when the table prefix has a nonzero bit. -/
def observeClaims (k : Key) (b : Submission) : List F :=
  let n := k.cfg.numVariables
  let header := [n, n, 1, 0].map natToF
  [0x32574f31, 2, 24 + 10 * n, 0].map natToF ++
    header ++ k.sparkPrefix.flatMap EF.toList ++ b.spark.1.flatMap EF.toList ++
      [0] ++ b.spark.2.toList ++
    header ++ k.liftPrefix.flatMap EF.toList ++ b.lift.1.flatMap EF.toList ++
      [0] ++ b.lift.2.toList

/-- The input handed to the existing Lean verifier. -/
def Submission.region (b : Submission) (k : Key) : Region :=
  nodeRegion b.lift b.spark k.liftedCapacity b.applicationRoot

def Submission.fixed (b : Submission) (k : Key) : Fixed where
  numVariables := k.cfg.numVariables
  root := k.fixedRoot
  statements := nodeStatements k.cfg.numVariables b.spark b.lift
  bindings := [(16 + (flatClaim b.lift).length, k.sparkPrefix), (8, k.liftPrefix)]
  programPrefix := List.replicate k.padding 0 ++ [1, 1]

theorem cells_length (es : List EF) : (es.flatMap EF.toList).length = es.length * 5 := by
  induction es with
  | nil => rfl
  | cons a es ih => simp [ih, EF.toList] <;> omega

theorem flattenClaim_eq (c : BClaim) : flattenClaim c = flatClaim c := by
  simp only [flattenClaim, flatClaim, List.flatMap_append, List.flatMap_singleton]
  congr 2
  rw [List.length_append, cells_length, show (EF.toList c.2).length = 5 from rfl]
  omega

theorem publicNodeInfo_eq (k : Key) (b : Submission) :
    publicNodeInfo k b = (b.region k).values := by
  rw [publicNodeInfo, flattenClaim_eq, flattenClaim_eq]
  rfl

structure Checked (k : Key) (b : Submission) : Prop where
  spark : b.spark.1.length = k.bytecodeLog + 5
  lift : b.lift.1.length = k.bytecodeLog + 4
  application : b.applicationRoot.length = 8
  region : (b.region k).values.length = 256
  size : k.bytecodeLog + 6 ≤ k.cfg.numVariables

theorem checkClaims_iff {k : Key} {b : Submission} :
    checkClaims k b = true ↔ Checked k b := by
  simp only [checkClaims, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, publicNodeInfo_eq]
  exact ⟨fun ⟨⟨⟨⟨a, c⟩, x⟩, r⟩, s⟩ => ⟨a, c, x, r, s⟩,
    fun h => ⟨⟨⟨⟨h.spark, h.lift⟩, h.application⟩, h.region⟩, h.size⟩⟩

namespace Checked

variable {k : Key} {b : Submission}

theorem spark_size (h : Checked k b) :
    (k.sparkPrefix ++ b.spark.1).length = k.cfg.numVariables := by
  have := h.size
  simp only [Key.sparkPrefix, Key.padding, List.length_append, List.length_replicate, h.spark]
  omega

theorem lift_size (h : Checked k b) :
    (k.liftPrefix ++ b.lift.1).length = k.cfg.numVariables := by
  have := h.size
  simp only [Key.liftPrefix, Key.padding, List.length_append, List.length_replicate, h.lift,
    List.length_cons, List.length_nil]
  omega

theorem statements (h : Checked k b) :
    (b.fixed k).statements = fixedClaims k b := by
  have e₀ : k.cfg.numVariables - b.spark.1.length - 1 = k.padding := by
    unfold Key.padding
    rw [h.spark]
    omega
  have e₁ : k.cfg.numVariables - b.lift.1.length - 2 = k.padding := by
    unfold Key.padding
    rw [h.lift]
    omega
  have pre : k.sparkPrefix = List.replicate k.padding 0 ++ [0] :=
    List.replicate_succ' ..
  simp only [Submission.fixed, nodeStatements, e₀, e₁, denseStatement, fixedClaims]
  rw [show List.replicate k.padding (0 : EF) ++ 0 :: b.spark.1 =
    k.sparkPrefix ++ b.spark.1 by rw [pre, List.append_assoc]; rfl,
    show List.replicate k.padding (0 : EF) ++ 1 :: 0 :: b.lift.1 =
    k.liftPrefix ++ b.lift.1 by rw [Key.liftPrefix, List.append_assoc]; rfl,
    h.spark_size, h.lift_size]

theorem region_valid (h : Checked k b) : (b.region k).valid = true := by
  rw [Region.valid, h.region, show (b.region k).start = 4096 from rfl]
  decide +kernel

theorem fixed_valid (h : Checked k b) : (b.fixed k).valid = true := by
  have hp : (b.fixed k).programPrefix.length = k.padding + 2 := by
    simp [Submission.fixed]
  have hn : k.padding + 2 ≤ k.cfg.numVariables := by
    have := h.size
    unfold Key.padding
    omega
  have tail : (b.fixed k).programPrefix.drop k.padding = [1, 1] := by
    simpa only [List.length_replicate, Submission.fixed] using (List.drop_left (l₁ := List.replicate k.padding (0 : EF)) (l₂ := [1, 1]))
  have head : (b.fixed k).programPrefix.take k.padding = List.replicate k.padding 0 := by
    simpa only [List.length_replicate, Submission.fixed] using (List.take_left (l₁ := List.replicate k.padding (0 : EF)) (l₂ := [1, 1]))
  rw [Fixed.valid, h.statements, hp, Nat.add_sub_cancel, head, tail]
  simp [fixedClaims, h.spark_size, h.lift_size, show (b.fixed k).numVariables = k.cfg.numVariables
    from rfl, show (b.fixed k).bindings.length = 2 from rfl, hn, List.all_replicate]

/-- Taking the unpadded part of a claim recovers exactly the cells checked at its offset. -/
private theorem slice_claim (c : BClaim) (after : List F) :
    ((flatClaim c ++ after).take ((c.1 ++ [c.2]).flatMap EF.toList).length) =
      (c.1 ++ [c.2]).flatMap EF.toList := by
  rw [flatClaim, List.append_assoc, List.take_left]

theorem bound (cap : k.liftedCapacity.length = 8) (h : Checked k b) :
    (b.fixed k).bound (b.region k).values = true := by
  let tag := [0x4e4f4431, 2, 0, 0, 0, 0, 0, 0].map natToF
  have hs : (b.region k).values.drop (16 + (flatClaim b.lift).length) =
      flatClaim b.spark ++ b.applicationRoot := by
    let before := tag ++ flatClaim b.lift ++ k.liftedCapacity
    have len : before.length = 16 + (flatClaim b.lift).length := by
      simp only [before, List.length_append, cap, show tag.length = 8 from rfl]
      omega
    change (before ++ flatClaim b.spark ++ b.applicationRoot).drop _ = _
    rw [← len, List.append_assoc, List.drop_left]
  have hl : (b.region k).values.drop 8 =
      flatClaim b.lift ++ (k.liftedCapacity ++ flatClaim b.spark ++ b.applicationRoot) := by
    change (tag ++ flatClaim b.lift ++ k.liftedCapacity ++ flatClaim b.spark ++
      b.applicationRoot).drop tag.length = _
    simp only [List.append_assoc, List.drop_left]
  rw [Fixed.bound, h.statements]
  change (List.zip (fixedClaims k b)
    [(16 + (flatClaim b.lift).length, k.sparkPrefix), (8, k.liftPrefix)]).all _ = true
  simp only [fixedClaims, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
    List.map_cons, List.map_nil, List.drop_left, hs, hl, slice_claim,
    Bool.and_eq_true, List.isPrefixOf_iff_prefix, beq_iff_eq]
  simp

theorem observation (h : Checked k b) :
    statementObservation (b.fixed k).statements = observeClaims k b := by
  rw [h.statements]
  simp only [statementObservation, fixedClaims, List.flatMap_cons, List.flatMap_nil,
    h.spark_size, h.lift_size, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.length_append, List.length_map, List.length_cons, List.length_nil,
    cells_length, show b.spark.2.toList.length = 5 from rfl,
    show b.lift.2.toList.length = 5 from rfl]
  simp only [observeClaims, List.flatMap_append, List.append_assoc, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]
  congr 4
  omega

end Checked

end ZkSolidity
