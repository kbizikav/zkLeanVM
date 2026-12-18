module

public import ZkGuest.ReaderFields
public import ZkLeanVM.Logup.Claims

@[expose] public section

/-! The values rebuilt by the host at the two GKR checks, on the actual guest receipts. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {program : Program}

def columnRead (m : Memory) (fp : F) (program : Program) : VerifierM Id ColumnData :=
  logupClaims (nextEFs (m := Id) Poseidon.permute) (gammaAt m false fp) (betaAt m false fp)
    (evalEq (betaAt m false fp)) 19 program.bytecode liftTables (busClaims m fp).2.1

def reported (m : Memory) (fp : F) (program : Program) : ColumnData :=
  let beta := betaAt m false fp
  let point := (busClaims m fp).2.1
  let lay := Logup.layout 19 17 liftTables
  let c := columnsAt m fp
  (c, Logup.claimsNum LinearSem.id point 23 19 17 lay.2 liftTables c,
    Logup.claimsDen LinearSem.id (gammaAt m false fp) (evalEq beta) point 23 19 17 18
      lay beta program.bytecode liftTables c)

theorem Span.ret {α : Type} {fs new n b d} {p : VerifierM Id α} {x}
    (h : Span m fs new b d n p x) : ∃ s s', Ret p s x s' := by
  let front := cells m (cell m (fs + 16)) n
  let s : State := { State.start [] ⟨front.toArray, []⟩ with sponge := cells m fs 16, rateFresh := b }
  have r := h.2 s [] rfl rfl (by change front.toArray.toList.drop 0 = front ++ []; simp)
  refine ⟨s, shifted m s new d n, ?_⟩
  change (p.run s).run = some (x, _)
  rw [r]
  rfl

theorem lift_log : logupNVars 19 17 liftTables = 23 := by decide +kernel

theorem lift_order : sortTablesByHeight liftTables = liftTables := by
  apply List.mergeSort_of_pairwise
  simp [liftTables, tables, List.pairwise_cons]

theorem lift_pad : max 17 (((sortTablesByHeight liftTables).head?.map (·.2)).getD 0) = 18 := by
  rw [lift_order]
  rfl

set_option maxHeartbeats 800000 in
theorem column_span {opened : F → Prop} (post : Rec.Spec Poseidon.permute m opened fp)
    (width : program.bytecode.length = 2 ^ 21) :
    InN m (cell m (cell m (fp + 70) + 16)) columnCells ∧
    Span m (cell m (fp + 70)) (cell m (fp + 4552)) false true columnCells
      (columnRead m fp program) (reported m fp program) := by
  have supply := column_feed post
  obtain ⟨⟨c, num, den⟩, read, fields⟩ := (consume_claims (nextEFs (m := Id) Poseidon.permute)
    (gammaAt m false fp)
    (betaAt m false fp) (evalEq (betaAt m false fp)) 19 program.bytecode liftTables
    (busClaims m fp).2.1 lift_shape).run supply
  obtain ⟨s, t, hret⟩ := read.ret
  have wf : PermWF (m := Id) Poseidon.permute := by
    intro x y h
    change Poseidon.permute x = y at h
    subst y
    rfl
  obtain ⟨point, _, _, _, _, hnum, hden⟩ := Logup.ret_logupClaims (n := VerifierM Id)
    LinearSem.id (gammaAt m false fp) (evalEq (betaAt m false fp)) (busClaims m fp).2.1
    (nextEFs (m := Id) Poseidon.permute)
    (fun _ _ _ _ hl => (ret_nextEFs (m := Id) Poseidon.permute wf hl).1)
    (betaAt m false fp) 19 program.bytecode liftTables lift_shape hret
  have hc : c = columnsAt m fp := fields.unique expected_values point
  subst c
  have lb : Nat.log2 program.bytecode.length - 4 = 17 := by rw [width]; rfl
  rw [lb, lift_log] at hnum hden
  rw [lift_pad] at hden
  have eq : (columnsAt m fp, num, den) = reported m fp program :=
    Prod.ext rfl (Prod.ext hnum hden)
  rw [← eq]
  exact ⟨supply.bounds, read⟩

end ZkGuest.Reader
