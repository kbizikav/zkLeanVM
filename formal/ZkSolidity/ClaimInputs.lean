module

public import ZkSolidity.Execution
import ZkLeanVM.Layout
import ZkSolidity.TranscriptProof

@[expose] public section

/-! # Claim slots and public statements passed to the opening check -/

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

private theorem getElem?_set_other_slots {α : Type} {i : Nat} {ids : List Nat} (hi : i ∉ ids)
    (rows slots : List α) :
    ((ids.zip rows).foldl (fun a p => a.set p.1 p.2) slots)[i]? = slots[i]? := by
  induction ids generalizing rows slots with
  | nil => rfl
  | cons j js ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      simp only [List.mem_cons, not_or] at hi
      rw [List.zip_cons_cons, List.foldl_cons, ih hi.2, List.getElem?_set_ne (Ne.symm hi.1)]

private theorem read_back_slots {α : Type} (default : α) {ids : List Nat} {rows slots : List α}
    (distinct : ids.Nodup) (bound : ∀ i ∈ ids, i < slots.length)
    (len : rows.length = ids.length) :
    (ids.map fun i => ((ids.zip rows).foldl (fun a p => a.set p.1 p.2) slots).getD i default)
      = rows := by
  induction ids generalizing rows slots with
  | nil => simp_all
  | cons i ids ih =>
    cases rows with
    | nil => contradiction
    | cons row rows =>
      obtain ⟨unused, rest⟩ := List.nodup_cons.mp distinct
      rw [List.map_cons, List.zip_cons_cons, List.foldl_cons,
        List.getD_eq_getElem?_getD, getElem?_set_other_slots unused,
        List.getElem?_set_self (bound i List.mem_cons_self)]
      exact congrArg (row :: ·) (ih rest (by
        intro j hj
        rw [List.length_set]
        exact bound j (List.mem_cons_of_mem _ hj)) (Nat.succ.inj len))

theorem orderedClaims_storeClaims {d : Dimensions} {rows : List (List EF)}
    (len : rows.length = d.order.length) : orderedClaims d (storeClaims d rows) = rows := by
  apply read_back_slots _ (d.order_perm.symm.nodup (by decide)) _ len
  intro i hi
  rw [List.length_replicate]
  exact List.mem_range.mp (show i ∈ List.range 5 from d.order_perm.mem_iff.mp hi)

theorem readClaims_replays (d : Dimensions) :
    Replays (readClaims d) (d.helpers.1.mapM fun s => readEFs s.claimCount) := by
  rw [readClaims, ← d.kinds, List.mapM_map]
  apply Replays.mapM
  intro sec mem
  simp only [Function.comp_apply, (Dimensions.counts mem).1]
  exact readExtension_replays _

/-- The sizes come from the reads, before the constraint helper receives the rows. -/
theorem readClaims_shape {d : Dimensions} {s t : State} {rows : List (List EF)}
    (run : (readClaims d).run s = some (rows, t)) :
    rows.length = d.helpers.1.length ∧
      ∀ a ∈ d.helpers.1.zip rows, a.2.length = Dimensions.claimCount a.1.kind := by
  obtain ⟨_, _, read⟩ := (readClaims_replays d).terminal_run run
  have widths := ret_mapM (fun sec : Section => readEFs sec.claimCount)
    (fun sec row => row.length = sec.claimCount) (fun _ _ _ _ => ret_readEFs) _ read
  refine ⟨widths.length_eq.symm, ?_⟩
  rintro ⟨sec, row⟩ mem
  exact (List.forall₂_zip widths mem).trans (Dimensions.counts (List.of_mem_zip mem).1).1.symm

theorem publicStatements_eq {k : Key} {b : Submission} (h : InputShape k b)
    {pub region : List EF} (hp : pub.length = 3) (hr : region.length = 8) :
    publicStatements k.program b pub region =
    [{ totalNumVariables := k.cfg.numVariables, point := pub,
       values := [(0, evalMultilinearByEvals (b.applicationRoot.map EF.ofBase) pub)] },
     { totalNumVariables := k.cfg.numVariables, point := region,
       values := [((b.region k).start / (b.region k).values.length,
         evalMultilinearByEvals ((b.region k).values.map EF.ofBase) region)] }] := by
  rw [publicStatements, publicNodeInfo_eq, h.region,
    show 4096 >>> Nat.log2 256 = 4096 / 256 by decide +kernel,
    ZkLeanVM.dotProduct_evalEq pub _ (by rw [List.length_map, h.application, hp]; rfl),
    ZkLeanVM.dotProduct_evalEq region _ (by rw [List.length_map, h.region, hr]; rfl)]
  rfl

end ZkSolidity
