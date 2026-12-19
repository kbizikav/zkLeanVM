module

public import ZkSolidity.Program

@[expose] public section

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal ZkLeanVM.Chain

/-- Solidity's proof after reading the field and extension elements. The openings
are transported in batches and have no entry in the Fiat–Shamir transcript. -/
structure Submission where
  applicationRoot : List F
  spark : BClaim
  lift : BClaim
  rootValue : EF
  transcript : Array F
  openings : List UInt8

/-- The public region stores Lift first. The Fiat–Shamir observation starts with Spark. -/
-- BEGIN solc (tools/gen_solidity.py)
def flattenClaim (c : BClaim) : List F :=
  let xs := c.1.flatMap EF.toList ++ c.2.toList
  xs ++ List.replicate (((c.1.length + 1) * 5 + 7) / 8 * 8 - xs.length) 0

def publicNodeInfo (p : Abi.Program) (b : Submission) : List F :=
  [1313817649, 2, 0, 0, 0, 0, 0, 0].map natToF ++
    flattenClaim b.lift ++ p.liftedCapacity ++ flattenClaim b.spark ++ b.applicationRoot

def observeClaims (p : Abi.Program) (b : Submission) : List F :=
  let n := p.root.whir.variables
  let padding := n - b.spark.1.length - 1
  [0x32574f31, 2, 24 + 10 * n, 0].map natToF ++
    [natToF n, natToF n, 1, 0] ++
    (List.replicate (padding + 1) (0 : EF)).flatMap EF.toList ++
    b.spark.1.flatMap EF.toList ++
    [0] ++
    b.spark.2.toList ++
    [natToF n, natToF n, 1, 0] ++
    (List.replicate padding (0 : EF)).flatMap EF.toList ++
    (1 : EF).toList ++
    (0 : EF).toList ++
    b.lift.1.flatMap EF.toList ++
    [0] ++
    b.lift.2.toList

def fixedClaims (p : Abi.Program) (b : Submission) : List SparseStatement :=
  let n := p.root.whir.variables
  let lengths := p.fixedPrograms.secondaryStatementPointPrefixLengths
  let bits := p.fixedPrograms.secondaryStatementPointPrefixes
  let spark := bits.take (lengths.getD 0 0) ++ b.spark.1
  let lift := (bits.drop (lengths.getD 0 0)).take (lengths.getD 1 0) ++ b.lift.1
  [{ totalNumVariables := n, point := spark, values := [(0, b.spark.2)] },
   { totalNumVariables := n, point := lift, values := [(0, b.lift.2)] }]

def Abi.FixedPrograms.valid (f : Abi.FixedPrograms) (n : Nat) : Bool :=
  match f.programDimensions with
  | [spark, lift, code] =>
    f.modeTag == 0x32570001 &&
    f.batchingPowBits == 2 &&
    n != 0 && n < 256 && spark + 1 ≤ n && lift + 1 == spark && code == lift &&
    let total := (1 <<< spark) + (1 <<< lift) + (1 <<< code)
    let pad := n - spark - 1
    let a := pad + 1
    let b := pad + 2
    let cells := ((lift + 1) * 5 + 7) / 8 * 8
    f.secondaryActualDataLength == total && total ≤ 1 <<< n &&
    f.secondaryStatementPublicMemoryOffsets == [16 + cells, 8] &&
    f.secondaryStatementPointPrefixLengths == [a, b] &&
    f.secondaryStatementPointPrefixes == ((List.range (a+b)).map fun i =>
      if i == a + pad then 1 else 0) &&
    f.executionBytecodePointPrefix == ((List.range b).map fun i => if i < pad then 0 else 1)
  | _ => false

def checkMemory (p : Abi.Program) (b : Submission) : Bool :=
  let info := publicNodeInfo p b
  let offsets := p.fixedPrograms.secondaryStatementPublicMemoryOffsets
  let check := fun (i : Nat) (c : BClaim) =>
    ((c.1 ++ [c.2]).flatMap EF.toList).isPrefixOf (info.drop (offsets.getD i 0))
  check 0 b.spark && check 1 b.lift
-- END solc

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
    publicNodeInfo k.program b = (b.region k).values := by
  rw [publicNodeInfo, flattenClaim_eq, flattenClaim_eq]
  rfl

theorem fixedClaims_eq (k : Key) (b : Submission) :
    fixedClaims k.program b =
      [{ totalNumVariables := k.cfg.numVariables, point := k.sparkPrefix ++ b.spark.1,
         values := [(0, b.spark.2)] },
       { totalNumVariables := k.cfg.numVariables, point := k.liftPrefix ++ b.lift.1,
         values := [(0, b.lift.2)] }] := by
  have s : k.program.fixedPrograms.secondaryStatementPointPrefixLengths.getD 0 0 = k.sparkPrefix.length := rfl
  have l : k.program.fixedPrograms.secondaryStatementPointPrefixLengths.getD 1 0 = k.liftPrefix.length := rfl
  have bits : k.program.fixedPrograms.secondaryStatementPointPrefixes = k.sparkPrefix ++ k.liftPrefix := rfl
  simp only [fixedClaims, s, l, bits, List.take_left, List.drop_left, List.take_length]
  rfl

structure InputShape (k : Key) (b : Submission) : Prop where
  spark : b.spark.1.length = k.bytecodeLog + 5
  lift : b.lift.1.length = k.bytecodeLog + 4
  application : b.applicationRoot.length = 8
  region : (b.region k).values.length = 256
  size : k.bytecodeLog + 6 ≤ k.cfg.numVariables

namespace InputShape

variable {k : Key} {b : Submission}

theorem spark_size (h : InputShape k b) :
    (k.sparkPrefix ++ b.spark.1).length = k.cfg.numVariables := by
  have := h.size
  simp only [Key.sparkPrefix, Key.padding, List.length_append, List.length_replicate, h.spark]
  omega

theorem lift_size (h : InputShape k b) :
    (k.liftPrefix ++ b.lift.1).length = k.cfg.numVariables := by
  have := h.size
  simp only [Key.liftPrefix, Key.padding, List.length_append, List.length_replicate, h.lift,
    List.length_cons, List.length_nil]
  omega

theorem statements (h : InputShape k b) :
    (b.fixed k).statements = fixedClaims k.program b := by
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
  simp only [Submission.fixed, nodeStatements, e₀, e₁, denseStatement, fixedClaims_eq]
  rw [show List.replicate k.padding (0 : EF) ++ 0 :: b.spark.1 =
    k.sparkPrefix ++ b.spark.1 by rw [pre, List.append_assoc]; rfl,
    show List.replicate k.padding (0 : EF) ++ 1 :: 0 :: b.lift.1 =
    k.liftPrefix ++ b.lift.1 by rw [Key.liftPrefix, List.append_assoc]; rfl,
    h.spark_size, h.lift_size]

theorem region_valid (h : InputShape k b) : (b.region k).valid = true := by
  rw [Region.valid, h.region, show (b.region k).start = 4096 from rfl]
  decide +kernel

theorem fixed_valid (h : InputShape k b) : (b.fixed k).valid = true := by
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
  simp [fixedClaims_eq, h.spark_size, h.lift_size, show (b.fixed k).numVariables = k.cfg.numVariables
    from rfl, show (b.fixed k).bindings.length = 2 from rfl, hn, List.all_replicate]

/-- Taking the unpadded part of a claim recovers exactly the cells checked at its offset. -/
private theorem slice_claim (c : BClaim) (after : List F) :
    ((flatClaim c ++ after).take ((c.1 ++ [c.2]).flatMap EF.toList).length) =
      (c.1 ++ [c.2]).flatMap EF.toList := by
  rw [flatClaim, List.append_assoc, List.take_left]

theorem bound (cap : k.liftedCapacity.length = 8) (h : InputShape k b) :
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
  change (List.zip (fixedClaims k.program b)
    [(16 + (flatClaim b.lift).length, k.sparkPrefix), (8, k.liftPrefix)]).all _ = true
  simp only [fixedClaims_eq, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
    List.map_cons, List.map_nil, List.drop_left, hs, hl, slice_claim,
    Bool.and_eq_true, List.isPrefixOf_iff_prefix, beq_iff_eq]
  simp

theorem observation (h : InputShape k b) :
    statementObservation (b.fixed k).statements = observeClaims k.program b := by
  rw [h.statements]
  simp only [statementObservation, fixedClaims_eq, List.flatMap_cons, List.flatMap_nil,
    h.spark_size, h.lift_size, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.length_append, List.length_map, List.length_cons, List.length_nil,
    cells_length, show b.spark.2.toList.length = 5 from rfl,
    show b.lift.2.toList.length = 5 from rfl]
  have pad : k.cfg.numVariables - b.spark.1.length - 1 = k.padding := by
    unfold Key.padding
    rw [h.spark]
    omega
  have n : k.program.root.whir.variables = k.cfg.numVariables := rfl
  simp only [observeClaims, n, pad, Key.sparkPrefix, Key.liftPrefix, List.flatMap_append,
    List.flatMap_cons, List.append_assoc, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]
  congr 4
  omega

end InputShape

end ZkSolidity
