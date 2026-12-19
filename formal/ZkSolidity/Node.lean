module

public import ZkSolidity.Boundary
public import ZkSolidity.NodeConfig
public import ZkLeanVM.Chain.Table

@[expose] public section

namespace ZkSolidity.Node

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal ZkLeanVM.Chain

/-- The caller selects the execution profile, both capacities and the commitment.
The remaining fields of the second commitment are checked by the contract. -/
def selects (data : ByteArray) (capacity lifted root : List F) : Prop :=
  (Calldata.program data).map (fun p =>
    (p.root, p.liftedCapacity, p.fixedPrograms.expectedSecondaryRoot)) =
    some ((key capacity lifted root).program.root, lifted, root)

private theorem padded_length (c : BClaim) :
    (flattenClaim c).length = ((c.1.length + 1) * 5 + 7) / 8 * 8 := by
  simp only [flattenClaim, List.length_append, cells_length,
    show c.2.toList.length = 5 from rfl, List.length_replicate]
  omega

private theorem fixed_layout {b : Submission} {p : Abi.Program} (capacity : List F)
    (dimensions : b.spark.1.length = p.fixedPrograms.programDimensions.getD 0 0 ∧
      b.lift.1.length = p.fixedPrograms.programDimensions.getD 1 0)
    (app : b.applicationRoot.length = 8) (lifted : p.liftedCapacity.length = 8)
    (size : (publicNodeInfo p b).length = 256) (ok : p.fixedPrograms.valid 23) :
    p.fixedPrograms =
      (key capacity p.liftedCapacity p.fixedPrograms.expectedSecondaryRoot).program.fixedPrograms := by
  simp only [publicNodeInfo, List.length_append, List.length_map, List.length_cons, List.length_nil,
    padded_length, lifted, app, dimensions.1, dimensions.2] at size
  generalize p.fixedPrograms = f at size ok ⊢
  unfold Abi.FixedPrograms.valid at ok
  split at ok
  · next spark lift code dims =>
    rw [dims] at size
    change 8 + ((lift + 1) * 5 + 7) / 8 * 8 + 8 +
      ((spark + 1) * 5 + 7) / 8 * 8 + 8 = 256 at size
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at ok
    have hs : spark = 22 := by omega
    have hl : lift = 21 := by omega
    have hc : code = 21 := by omega
    subst spark lift code
    obtain ⟨tag, work, _, _, _, _, _, total, _, offsets, widths, points, bytes⟩ := ok
    cases f
    simp only [Nat.one_shiftLeft] at tag work dims total offsets widths points bytes
    subst_vars
    rfl
  · contradiction

private theorem require_passed {c : Bool} {s t : State} {a : Unit}
    (ok : (expect c).run s = some (a,t)) : c := by
  rw [run_expect] at ok
  split at ok
  · assumption
  · contradiction

/-- The public memory size and commitment layout force the two claim dimensions
to be 22 and 21. The selector need not provide their padding or offsets. -/
theorem selected_program {capacity lifted root : List F} {data : ByteArray}
    (chosen : selects data capacity lifted root) (ok : Calldata.returned data) :
    Calldata.program data = some (key capacity lifted root).program := by
  obtain ⟨p, supplied, fields⟩ := Option.map_eq_some_iff.mp chosen
  obtain ⟨config, lift, fixed⟩ := Prod.mk.inj fields |>.imp_right Prod.mk.inj
  obtain ⟨_, b, _, _, accepted⟩ := Calldata.submitted supplied ok
  obtain ⟨⟨_, t⟩, result, _⟩ := (Option.any_eq_true ..).mp accepted
  obtain ⟨_, _, claims, _⟩ := run_bind.mp result
  unfold claimProof at claims
  obtain ⟨_, _, dims, more⟩ := run_bind.mp claims
  obtain ⟨_, _, app, more⟩ := run_bind.mp more
  obtain ⟨_, _, size, more⟩ := run_bind.mp more
  obtain ⟨_, _, valid, _⟩ := run_bind.mp more
  have dimensions := require_passed dims
  simp only [Bool.and_eq_true, beq_iff_eq] at dimensions
  have layout := require_passed valid
  rw [config] at layout
  have shape := fixed_layout capacity dimensions (beq_iff_eq.mp (require_passed app))
    (Calldata.program_lengths supplied).2.1 (beq_iff_eq.mp (require_passed size)) layout
  rw [supplied, show p = ⟨p.root, p.fixedPrograms, p.liftedCapacity⟩ from rfl,
    config, shape, lift, fixed]
  rfl

theorem checked_row : nodeTable profile.logInvRate config.numVariables = some config := by
  rfl

theorem pinned {capacity lifted root : List F} (hc : capacity.length = 8)
    (hl : lifted.length = 8) (hr : root.length = 8) :
    (key capacity lifted root).Pinned nodeTable profile where
  capacity := hc
  lifted := hl
  root := hr
  fits := by change profile.fits config.numVariables = true; decide +kernel
  valid := by decide +kernel
  tableRow := checked_row
  rate := rfl
  first := rfl
  subsequent := rfl
  reduction := rfl
  coeffs := rfl
  rounds := by change config.rounds.length = config.nRounds + 1; decide +kernel

/-- For the exported Node shape no assumption about a WHIR row remains. -/
theorem returned_implies_verifyTerminal {capacity lifted root : List F}
    {data : ByteArray} (chosen : selects data capacity lifted root)
    (ok : Calldata.returned data) :
    let k := key capacity lifted root
    ∃ b out, Calldata.proof data = some (Calldata.encodeProof b) ∧
      Calldata.decode k data = some b ∧ trace keccak256 k b = some out ∧
      out.transcript = b.transcript ∧
      verifyTerminal (hashK keccak256) nodeTable profile capacity 17
        b.applicationRoot (b.region k) (b.fixed k) out = true := by
  have program := selected_program chosen ok
  obtain ⟨hc, hl, hr⟩ := Calldata.program_lengths program
  exact Calldata.returned_implies_verifyTerminal (pinned hc hl hr) program ok

end ZkSolidity.Node
