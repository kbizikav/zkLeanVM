module

public import ZkSolidity.Execution
public import ZkSolidity.WhirProof
public import ZkSolidity.Evaluation
import ZkLeanVM.Layout

@[expose] public section

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

/-- At the last call the suffix must be empty. Before that call `Sim` allows
any suffix and the two byte cursors must still agree on the transcript. -/
def Final (p : Action Unit) (q : KM Id Unit) : Prop :=
  ∀ ⦃s t⦄, p.run s = some ((), t) → finished t →
    ∃ paths, t.tr.openings = s.tr.openings ++ paths ∧
      runK q {s.tr with openings := paths} = some ((), {t.tr with openings := []})

namespace Final

variable {α : Type} {p : Action Unit} {q : KM Id Unit}

theorem finish (h : Sim p q) : Final p (q >>= fun _ => consumed) := by
  intro s t run ok
  obtain ⟨paths, eq, replay⟩ := h run
  specialize replay []
  rw [List.append_nil] at replay
  simp only [finished, Bool.and_eq_true] at ok
  refine ⟨paths, eq, ?_⟩
  rw [runK_bind, replay, Option.bind_some, consumed]
  have e : runK (get : KM Id KState) { t.tr with openings := [] } =
      some ({ t.tr with openings := [] }, { t.tr with openings := [] }) := rfl
  simp only [runK_bind, e, Option.bind_some, runK_check, ok.1, List.isEmpty_nil, Bool.and_self, ↓reduceIte]

theorem bind' {a : Action α} {b : KM Id α} {f : α → Action Unit} {g : α → KM Id Unit}
    (step : Sim a b) (next : ∀ {s x u}, a.run s = some (x, u) → Final (f x) (g x)) :
    Final (a >>= f) (b >>= g) := by
  intro s t run ok
  obtain ⟨x, u, hs, hu⟩ := run_bind.mp run
  obtain ⟨xs, ex, hx⟩ := step hs
  obtain ⟨ys, ey, hy⟩ := next hs hu ok
  refine ⟨xs ++ ys, by rw [ey, ex, List.append_assoc], ?_⟩
  rw [runK_bind, hx]
  exact hy

theorem bind {a : Action α} {b : KM Id α} {f : α → Action Unit} {g : α → KM Id Unit}
    (step : Sim a b) (next : ∀ x, Final (f x) (g x)) :
    Final (a >>= f) (b >>= g) :=
  bind' step fun _ => next _

theorem left (c : Bool) (h : c = true → Final p q) : Final (expect c >>= fun _ => p) q := by
  cases c with
  | false => intro s t run; rw [StateT.run_bind, run_expect] at run; cases run
  | true => exact h rfl

theorem right {c : Bool} (hc : c = true) (h : Final p q) : Final p (need c >>= fun _ => q) := by
  subst c
  rw [need, ite_eq_left rfl, pure_bind]
  exact h

end Final

private theorem untouched {α : Type} {i : Nat} {ids : List Nat} (hi : i ∉ ids)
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

private theorem read_back {α : Type} (default : α) {ids : List Nat} {rows slots : List α}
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
        List.getD_eq_getElem?_getD, untouched unused, List.getElem?_set_self (bound i List.mem_cons_self)]
      exact congrArg (row :: ·) (ih rest (by
        intro j hj
        rw [List.length_set]
        exact bound j (List.mem_cons_of_mem _ hj)) (Nat.succ.inj len))

theorem stored_rows {d : Dimensions} {rows : List (List EF)}
    (len : rows.length = d.order.length) : orderedClaims d (storeClaims d rows) = rows := by
  apply read_back _ (d.order_perm.symm.nodup (by decide)) _ len
  intro i hi
  rw [List.length_replicate]
  exact List.mem_range.mp (show i ∈ List.range 5 from d.order_perm.mem_iff.mp hi)

theorem readClaims_eq (d : Dimensions) :
    readClaims d = d.helpers.1.mapM (fun s => readExtension (Dimensions.claimCount s.kind)) := by
  rw [readClaims, ← d.kinds, List.mapM_map]
  rfl

/-- These widths come from transcript reads, before constructing the
compressed rows passed to the constraints contract. -/
theorem readClaims_width {d : Dimensions} {s t : State} {rows : List (List EF)}
    (run : (readClaims d).run s = some (rows, t)) :
    ∀ a ∈ d.helpers.1.zip rows, a.2.length = Dimensions.claimCount a.1.kind := by
  rw [readClaims_eq] at run
  generalize d.helpers.1 = sections at *
  induction sections generalizing s rows with
  | nil => simp
  | cons sec rest ih =>
    rw [List.mapM_cons] at run
    obtain ⟨row, u, h, more⟩ := run_bind.mp run
    obtain ⟨xs, _, hxs, eq⟩ := run_bind.mp more
    cases eq
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact readExtension_length h
    · exact ih hxs _ ha

theorem readClaims_sim (d : Dimensions) :
    Sim (readClaims d) (d.helpers.1.mapM fun s => readEFs s.claimCount) := by
  rw [readClaims_eq]
  suffices h : ∀ xs : List Section, (∀ x ∈ xs, x ∈ d.helpers.1) →
      Sim (xs.mapM fun s => readExtension (Dimensions.claimCount s.kind))
        (xs.mapM fun s => readEFs s.claimCount) from h _ fun _ h => h
  intro xs
  induction xs with
  | nil => intro; exact Sim.pure []
  | cons s xs ih =>
    intro h
    rw [List.mapM_cons, List.mapM_cons, (Dimensions.counts (h _ List.mem_cons_self)).1]
    apply (readExtension_sim _).bind
    intro row
    apply (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))).bind
    exact fun _ => Sim.pure _

theorem publicStatements_eq {k : Key} {b : Submission} (h : Checked k b)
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
