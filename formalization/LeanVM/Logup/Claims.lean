module

public import LeanVM.Run

@[expose] public section

/-!
# What `logupClaims` computes

`logupClaims` rebuilds the two GKR claims from the evaluations the proof gives, in loops over the
tables, their buses and each bus's lookups. Here: the two values it returns, as sums over the
tables and their lookups (`ret_logupClaims`), whatever monad it runs in and whether the values
are field elements or forms (`LinearSem`).
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier

set_option linter.overlappingInstances false in
/-- A monad of computations that, from a state, may return a value and leave a state. -/
class RetMonad (n : Type → Type) [Monad n] [Alternative n] (σ : outParam Type) where
  ret : {α : Type} → n α → σ → α → σ → Prop
  ret_pure : ∀ {α : Type} (a b : α) (s s' : σ),
    ret (@Pure.pure n (@Applicative.toPure n Monad.toApplicative) α a) s b s' ↔ b = a ∧ s' = s
  ret_bind : ∀ {α β : Type} (x : n α) (f : α → n β) (s : σ) (b : β) (s' : σ),
    ret (x >>= f) s b s' ↔ ∃ a s₁, ret x s a s₁ ∧ ret (f a) s₁ b s'
  /-- `logupClaims` takes its `pure` from `Alternative`: it is the monad's. -/
  pure_eq : ∀ {α : Type} (a : α),
    @Pure.pure n (@Applicative.toPure n Alternative.toApplicative) α a
      = @Pure.pure n (@Applicative.toPure n Monad.toApplicative) α a

instance {m : Type → Type} [Monad m] [MonadSupport m] : RetMonad (VerifierM m) State :=
  ⟨Ret, ret_pure, ret_bind, fun _ => rfl⟩

set_option linter.overlappingInstances false in
open RetMonad in
/-- A loop whose body always continues, each pass a step of `Step`: the steps along the list. -/
theorem RetMonad.forIn_list {n : Type → Type} [Monad n] [Alternative n] {σ : Type} [RetMonad n σ] {β γ : Type}
    (f : γ → β → n (ForInStep β)) (Step : γ → β → β → Prop) :
    ∀ (l : List γ), (∀ x ∈ l, ∀ r s r' s', ret (f x r) s r' s' →
        ∃ r'', r' = ForInStep.yield r'' ∧ Step x r r'') →
      ∀ (init : β) (s : σ) (b : β) (s' : σ), ret (forIn l init f) s b s' → IterOn Step l init b
  | [], _, init, s, b, s', h => by
    rw [List.forIn_nil, ret_pure] at h
    rw [h.1]
    exact IterOn.nil init
  | x :: l, hf, init, s, b, s', h => by
    rw [List.forIn_cons, ret_bind] at h
    obtain ⟨r', s₁, hbody, hrest⟩ := h
    obtain ⟨r'', rfl, hstep⟩ := hf x (by simp) init s r' s₁ hbody
    exact IterOn.cons hstep
      (RetMonad.forIn_list f Step l (fun y hy => hf y (by simp [hy])) r'' s₁ b s' hrest)

/-- What a linear value stands for. -/
structure LinearSem (V : Type) [LinearValue V] where
  sem : V → EF
  sem_const : ∀ c, sem (LinearValue.const c) = c
  sem_addScaled : ∀ acc scale other,
    sem (LinearValue.addScaled acc scale other) = sem acc + scale * sem other

/-- A field element stands for itself. -/
def LinearSem.id : LinearSem EF := ⟨fun x => x, fun _ => rfl, fun _ _ _ => rfl⟩

namespace Logup

variable {V : Type} [LinearValue V] (S : LinearSem V)
variable (gamma : EF) (betaEq gkrPoint : List EF) (nVars : ℕ)

/-- `eq` of a block's index, on the coordinates before the block's. -/
def prefAt (offset h : ℕ) : EF := eqAtIndex gkrPoint (offset >>> h) (nVars - h)

/-- The verifier's `addDenominator`: `acc + pref (gamma - fingerPrint domainSep data)`, each
datum a constant plus a value. -/
def addDen (acc : V) (pref domainSep : EF) (data : List (EF × Option V)) : V :=
  (List.zip betaEq data).foldl
    (fun acc x => match x.2.2 with
      | some value => LinearValue.addScaled acc (0 - pref * x.1) value
      | none => acc)
    (LinearValue.addScaled acc
      (pref * (gamma - fingerPrint domainSep (data.map (·.1)) betaEq)) (LinearValue.const 1))

omit [LinearValue V] in
theorem dotProduct_add (v : V → EF) : ∀ (b : List EF) (data : List (EF × Option V)),
    Verifier.dotProduct b (data.map fun d => d.1 + (d.2.map v).getD 0)
      = Verifier.dotProduct b (data.map (·.1))
        + ((List.zip b data).map fun x => x.1 * (x.2.2.map v).getD 0).sum := by
  intro b
  induction b with
  | nil => intro data; simp [Verifier.dotProduct, sum_eq]
  | cons x b ih =>
    intro data
    cases data with
    | nil => simp [Verifier.dotProduct, sum_eq]
    | cons d data =>
      have := ih data
      simp only [Verifier.dotProduct, sum_eq, List.map_cons, List.zipWith_cons_cons,
        List.sum_cons, List.zip_cons_cons] at this ⊢
      rw [this]
      ring

theorem sem_addDen (acc : V) (pref domainSep : EF) (data : List (EF × Option V)) :
    S.sem (addDen gamma betaEq acc pref domainSep data)
      = S.sem acc + pref * (gamma
        - fingerPrint domainSep (data.map fun d => d.1 + (d.2.map S.sem).getD 0) betaEq) := by
  have hfold : ∀ (l : List (EF × EF × Option V)) (acc : V),
      S.sem (l.foldl (fun acc x => match x.2.2 with
          | some value => LinearValue.addScaled acc (0 - pref * x.1) value
          | none => acc) acc)
        = S.sem acc - pref * (l.map fun x => x.1 * (x.2.2.map S.sem).getD 0).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih =>
      intro acc
      obtain ⟨b, c, value⟩ := x
      rw [List.foldl_cons, ih]
      cases value with
      | none => simp
      | some value =>
        simp only [S.sem_addScaled, List.map_cons, List.sum_cons, Option.map_some,
          Option.getD_some]
        ring
  rw [addDen, hfold, S.sem_addScaled, S.sem_const, fingerPrint, fingerPrint, dotProduct_add]
  ring

/-! ## A table's lookups -/

/-- The columns of a lookup not read yet. -/
def missingCols (bus : Bus) (i : ℕ) (known : List (ℕ × V)) : List ℕ :=
  (bus.columnsAt i).filter fun c => !(known.any (·.1 == c))

/-- A lookup's data: the address column is shifted by the lookup's index. -/
def termData (bus : Bus) (i : ℕ) (known : List (ℕ × V)) : List (EF × Option V) :=
  (((bus.columnsAt i).map fun c => (known.find? (·.1 == c)).map (·.2)).zipIdx).map
    fun (value, k) => (if k = 0 then EF.ofBase (natToF i) else 0, value)

/-- One pass of the loop over a bus's lookups, on the numerator, the denominator, the offset and
the columns read; `read` is what the pass reads. -/
def termStep (h : ℕ) (bus : Bus) (i : ℕ) (r : V × V × ℕ × List (ℕ × V)) (read : List V) :
    V × V × ℕ × List (ℕ × V) :=
  let known := r.2.2.2 ++ List.zip (missingCols bus i r.2.2.2) read
  (LinearValue.addScaled r.1 (prefAt gkrPoint nVars r.2.2.1 h) (LinearValue.const 1),
    addDen gamma betaEq r.2.1 (prefAt gkrPoint nVars r.2.2.1 h) (EF.ofBase (natToF bus.domainSep))
      (termData bus i known),
    r.2.2.1 + 2 ^ h, known)

/-- A column's evaluation among those read, zero if it was not. -/
def valOf (known : List (ℕ × V)) (c : ℕ) : EF :=
  ((known.find? (·.1 == c)).map fun x => S.sem x.2).getD 0

/-- The tuple of lookup `i` of a bus, at the column evaluations `val`. -/
def lookupTuple (bus : Bus) (i : ℕ) (val : ℕ → EF) : List EF :=
  (bus.columnsAt i).zipIdx.map fun (c, k) => (if k = 0 then EF.ofBase (natToF i) else 0) + val c

theorem lookupTuple_congr {bus : Bus} {i : ℕ} {val val' : ℕ → EF}
    (h : ∀ c ∈ bus.columnsAt i, val c = val' c) : lookupTuple bus i val = lookupTuple bus i val' := by
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨c, k⟩ := x
  simp only
  rw [h c (List.fst_mem_of_mem_zipIdx hx)]

theorem termData_sem (bus : Bus) (i : ℕ) (known : List (ℕ × V)) :
    ((termData bus i known).map fun d => d.1 + (d.2.map S.sem).getD 0)
      = lookupTuple bus i (valOf S known) := by
  simp only [termData, lookupTuple, List.zipIdx_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨c, k⟩ := x
  simp [valOf, Function.comp_def]

omit [LinearValue V] in
theorem find?_of_prefix {l l' : List (ℕ × V)} (hp : l <+: l') {p : ℕ × V → Bool}
    (h : (l.find? p).isSome) : l'.find? p = l.find? p := by
  obtain ⟨m, rfl⟩ := hp
  rw [List.find?_append]
  cases hf : l.find? p with
  | none => simp [hf] at h
  | some x => simp

theorem valOf_of_prefix {l l' : List (ℕ × V)} (hp : l <+: l') {c : ℕ}
    (h : (l.find? (·.1 == c)).isSome) : valOf S l' c = valOf S l c := by
  rw [valOf, valOf, find?_of_prefix hp h]

omit [LinearValue V] in
/-- After a pass, every column of the lookup is among those read. -/
theorem found_step (known : List (ℕ × V)) (cols : List ℕ) (read : List V)
    (hread : read.length = (cols.filter fun c => !(known.any (·.1 == c))).length) :
    ∀ c ∈ cols, ((known ++ List.zip (cols.filter fun c => !(known.any (·.1 == c))) read).find?
      (·.1 == c)).isSome := by
  intro c hc
  rw [List.find?_isSome]
  by_cases hk : known.any (·.1 == c)
  · obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp hk
    exact ⟨x, by simp [hx], hxc⟩
  · have hmem : c ∈ cols.filter fun c => !(known.any (·.1 == c)) := by
      rw [List.mem_filter]
      exact ⟨hc, by cases hb : known.any (·.1 == c) <;> simp_all⟩
    obtain ⟨k, hk', hget⟩ := List.getElem_of_mem hmem
    have hk'' : k < (List.zip (cols.filter fun c => !(known.any (·.1 == c))) read).length := by
      rw [List.length_zip]; omega
    refine ⟨(List.zip (cols.filter fun c => !(known.any (·.1 == c))) read)[k], ?_, ?_⟩
    · exact List.mem_append_right _ (List.getElem_mem hk'')
    · rw [List.getElem_zip]
      simp [hget]

/-- The numerators of a list of lookups, laid out from `off`: each is one. -/
def termsNum (h : ℕ) : List (Bus × ℕ) → ℕ → EF
  | [], _ => 0
  | _ :: rest, off => prefAt gkrPoint nVars off h + termsNum h rest (off + 2 ^ h)

/-- The denominators of a list of lookups, laid out from `off`. -/
def termsDen (h : ℕ) (val : ℕ → EF) : List (Bus × ℕ) → ℕ → EF
  | [], _ => 0
  | (bus, i) :: rest, off =>
    prefAt gkrPoint nVars off h
        * (gamma - fingerPrint (EF.ofBase (natToF bus.domainSep)) (lookupTuple bus i val) betaEq)
      + termsDen h val rest (off + 2 ^ h)

theorem termsNum_append (h : ℕ) : ∀ (l₁ l₂ : List (Bus × ℕ)) (off : ℕ),
    termsNum gkrPoint nVars h (l₁ ++ l₂) off
      = termsNum gkrPoint nVars h l₁ off + termsNum gkrPoint nVars h l₂ (off + l₁.length * 2 ^ h)
  | [], l₂, off => by simp [termsNum]
  | x :: l₁, l₂, off => by
    simp only [List.cons_append, termsNum, termsNum_append h l₁ l₂, List.length_cons]
    rw [show off + 2 ^ h + l₁.length * 2 ^ h = off + (l₁.length + 1) * 2 ^ h by ring]
    ring

theorem termsDen_append (h : ℕ) (val : ℕ → EF) : ∀ (l₁ l₂ : List (Bus × ℕ)) (off : ℕ),
    termsDen gamma betaEq gkrPoint nVars h val (l₁ ++ l₂) off
      = termsDen gamma betaEq gkrPoint nVars h val l₁ off
        + termsDen gamma betaEq gkrPoint nVars h val l₂ (off + l₁.length * 2 ^ h)
  | [], l₂, off => by simp [termsDen]
  | (bus, i) :: l₁, l₂, off => by
    simp only [List.cons_append, termsDen, termsDen_append h val l₁ l₂, List.length_cons]
    rw [show off + 2 ^ h + l₁.length * 2 ^ h = off + (l₁.length + 1) * 2 ^ h by ring]
    ring

theorem termsDen_congr (h : ℕ) {val val' : ℕ → EF} : ∀ (l : List (Bus × ℕ)) (off : ℕ),
    (∀ x ∈ l, ∀ c ∈ x.1.columnsAt x.2, val c = val' c) →
    termsDen gamma betaEq gkrPoint nVars h val l off
      = termsDen gamma betaEq gkrPoint nVars h val' l off
  | [], _, _ => rfl
  | (bus, i) :: l, off, hv => by
    simp only [termsDen]
    rw [lookupTuple_congr (hv (bus, i) (by simp)),
      termsDen_congr h l _ fun x hx => hv x (by simp [hx])]

/-- What the passes over the lookups `terms` do to the numerator, the denominator, the offset
and the columns read. -/
def Lk (h : ℕ) (terms : List (Bus × ℕ)) (r r' : V × V × ℕ × List (ℕ × V)) : Prop :=
  r.2.2.2 <+: r'.2.2.2 ∧ r'.2.2.1 = r.2.2.1 + terms.length * 2 ^ h
    ∧ ((∀ x ∈ terms, ∀ c ∈ x.1.columnsAt x.2, (r'.2.2.2.find? (·.1 == c)).isSome)
      ∧ (∀ p ∈ r'.2.2.2, p ∈ r.2.2.2 ∨ ∃ x ∈ terms, p.1 ∈ x.1.columnsAt x.2)
      ∧ r'.2.2.2.length
        ≤ r.2.2.2.length + (terms.map fun x => (x.1.columnsAt x.2).length).sum)
    ∧ S.sem r'.1 = S.sem r.1 + termsNum gkrPoint nVars h terms r.2.2.1
    ∧ ∀ known, r'.2.2.2 <+: known →
      S.sem r'.2.1 = S.sem r.2.1
        + termsDen gamma betaEq gkrPoint nVars h (valOf S known) terms r.2.2.1

theorem Lk.nil (h : ℕ) (r : V × V × ℕ × List (ℕ × V)) :
    Lk S gamma betaEq gkrPoint nVars h [] r r :=
  ⟨List.prefix_refl _, by simp, ⟨by simp, fun _ hp => Or.inl hp, by simp⟩, by simp [termsNum],
    fun _ _ => by simp [termsDen]⟩

theorem Lk.append {h : ℕ} {l₁ l₂ : List (Bus × ℕ)} {r r' r'' : V × V × ℕ × List (ℕ × V)}
    (h₁ : Lk S gamma betaEq gkrPoint nVars h l₁ r r')
    (h₂ : Lk S gamma betaEq gkrPoint nVars h l₂ r' r'') :
    Lk S gamma betaEq gkrPoint nVars h (l₁ ++ l₂) r r'' := by
  obtain ⟨p₁, o₁, f₁, n₁, d₁⟩ := h₁
  obtain ⟨p₂, o₂, f₂, n₂, d₂⟩ := h₂
  refine ⟨p₁.trans p₂, ?_, ?_, ?_, ?_⟩
  · rw [o₂, o₁, List.length_append]; ring
  · refine ⟨fun x hx c hc => ?_, fun p hp => ?_, ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · have := f₁.1 x hx c hc
        rw [find?_of_prefix p₂ this]; exact this
      · exact f₂.1 x hx c hc
    · rcases f₂.2.1 p hp with h | ⟨x, hx, hc⟩
      · rcases f₁.2.1 p h with h | ⟨x, hx, hc⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_append_left _ hx, hc⟩
      · exact Or.inr ⟨x, List.mem_append_right _ hx, hc⟩
    · have h1 := f₁.2.2
      have h2 := f₂.2.2
      rw [List.map_append, List.sum_append]
      omega
  · rw [n₂, n₁, termsNum_append, o₁]; ring
  · intro known hk
    rw [d₂ known hk, d₁ known (p₂.trans hk), termsDen_append, o₁]; ring

theorem Lk.single (h : ℕ) (bus : Bus) (i : ℕ) (r : V × V × ℕ × List (ℕ × V)) (read : List V)
    (hread : read.length = (missingCols bus i r.2.2.2).length) :
    Lk S gamma betaEq gkrPoint nVars h [(bus, i)] r
      (termStep gamma betaEq gkrPoint nVars h bus i r read) := by
  have hfound := found_step r.2.2.2 (bus.columnsAt i) read hread
  refine ⟨List.prefix_append _ _, by simp [termStep], ?_, ?_, ?_⟩
  · refine ⟨fun x hx c hc => ?_, fun p hp => ?_, ?_⟩
    · obtain rfl : x = (bus, i) := by simpa using hx
      exact hfound c hc
    · have hp' : p ∈ r.2.2.2 ++ List.zip (missingCols bus i r.2.2.2) read := hp
      rcases List.mem_append.mp hp' with hp' | hp'
      · exact Or.inl hp'
      · exact Or.inr ⟨(bus, i), by simp,
          (List.mem_filter.mp (List.of_mem_zip (a := p.1) (b := p.2) hp').1).1⟩
    · show (r.2.2.2 ++ List.zip (missingCols bus i r.2.2.2) read).length ≤ _
      have := List.length_filter_le (fun c => !(r.2.2.2.any (·.1 == c))) (bus.columnsAt i)
      simp only [List.length_append, List.length_zip, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, missingCols]
      omega
  · simp [termStep, termsNum, S.sem_addScaled, S.sem_const]
  · intro known hk
    simp only [termStep, termsDen, sem_addDen, termData_sem, add_zero]
    have hk' : r.2.2.2 ++ (missingCols bus i r.2.2.2).zip read <+: known := hk
    rw [lookupTuple_congr fun c hc => (valOf_of_prefix S hk' (hfound c hc)).symm]

/-- The passes over the lookups of a bus. -/
theorem Lk.of_iter {h : ℕ} {bus : Bus} : ∀ {l : List ℕ} {r r' : V × V × ℕ × List (ℕ × V)},
    IterOn (fun i r r' => Lk S gamma betaEq gkrPoint nVars h [(bus, i)] r r') l r r' →
    Lk S gamma betaEq gkrPoint nVars h (l.map (bus, ·)) r r' := by
  intro l r r' hiter
  induction hiter with
  | nil b => exact Lk.nil S gamma betaEq gkrPoint nVars h b
  | cons hstep _ ih => exact Lk.append S gamma betaEq gkrPoint nVars hstep ih

/-- The lookups of a list of buses, in the order the verifier lays them out. -/
def busTerms (buses : List Bus) : List (Bus × ℕ) :=
  buses.flatMap fun bus => (List.range' 0 bus.nTerms).map (bus, ·)

/-- The numerator, the denominator, the offset and the columns read, of the state of the loop
over a table's buses. -/
def proj (r : V × V × ℕ × List V × List V × List (ℕ × V)) : V × V × ℕ × List (ℕ × V) :=
  (r.1, r.2.1, r.2.2.1, r.2.2.2.2.2)

/-- What the passes over the lookups `terms` do to the state of the loop over a table's buses:
the precompile values are kept. -/
def BusStep (h : ℕ) (terms : List (Bus × ℕ))
    (r r' : V × V × ℕ × List V × List V × List (ℕ × V)) : Prop :=
  r'.2.2.2.1 = r.2.2.2.1 ∧ r'.2.2.2.2.1 = r.2.2.2.2.1
    ∧ Lk S gamma betaEq gkrPoint nVars h terms (proj r) (proj r')

/-- The passes over the buses. -/
theorem BusStep.of_iter {h : ℕ} :
    ∀ {l : List Bus} {r r' : V × V × ℕ × List V × List V × List (ℕ × V)},
    IterOn (fun bus r r' => BusStep S gamma betaEq gkrPoint nVars h (busTerms [bus]) r r') l r r' →
    BusStep S gamma betaEq gkrPoint nVars h (busTerms l) r r' := by
  intro l r r' hiter
  induction hiter with
  | nil b => exact ⟨rfl, rfl, Lk.nil S gamma betaEq gkrPoint nVars h _⟩
  | @cons bus l a b c hstep _ ih =>
    have : busTerms (bus :: l) = busTerms [bus] ++ busTerms l := by simp [busTerms]
    rw [this]
    exact ⟨ih.1.trans hstep.1, ih.2.1.trans hstep.2.1,
      Lk.append S gamma betaEq gkrPoint nVars hstep.2.2 ih.2.2⟩

/-! ## The tables -/

/-- A table's buses are its precompile bus, then lookups. -/
def TableShape (t : Table) : Prop :=
  ∃ pb lookups, t.buses = pb :: lookups ∧ pb.cols = [] ∧ ∀ b ∈ lookups, b.cols ≠ []

/-- One pass of the loop that lays out the tables' sections: the next offset, and the offsets
by name. -/
def layoutStep (r : ℕ × List (String × ℕ)) (x : Table × ℕ) : ℕ × List (String × ℕ) :=
  (r.1 + x.1.nBusInteractions * 2 ^ x.2, r.2 ++ [(x.1.name, r.1)])

/-- The end of the tables' sections, and each section's offset by name: tallest table first,
after the memory and the bytecode. -/
def layout (logMemory logBytecode : ℕ) (tables : List (Table × ℕ)) : ℕ × List (String × ℕ) :=
  (sortTablesByHeight tables).foldl layoutStep
    (2 ^ logMemory
      + 2 ^ max logBytecode (((sortTablesByHeight tables).head?.map (·.2)).getD 0), [])

/-- A table's offset in a layout. -/
def offsetOf (lay : List (String × ℕ)) (name : String) : ℕ :=
  ((lay.find? (·.1 == name)).map (·.2)).getD 0

theorem layout_of_iter : ∀ {l : List (Table × ℕ)} {r r' : ℕ × List (String × ℕ)},
    IterOn (fun x r r' => r' = layoutStep r x) l r r' → r' = l.foldl layoutStep r := by
  intro l r r' hiter
  induction hiter with
  | nil b => rfl
  | cons hstep _ ih => rw [ih, hstep, List.foldl_cons]

/-- The tables' numerators: each table's precompile numerator `p`, then its lookups. -/
def tablesNum (offs : String → ℕ) : List (Table × ℕ) → List EF → EF
  | x :: rest, p :: ps =>
    prefAt gkrPoint nVars (offs x.1.name) x.2 * p
      + termsNum gkrPoint nVars x.2 (busTerms x.1.buses.tail) (offs x.1.name + 2 ^ x.2)
      + tablesNum offs rest ps
  | _, _ => 0

/-- The tables' denominators: each table's precompile denominator `p`, then its lookups at the
column evaluations read. -/
def tablesDen (offs : String → ℕ) : List (Table × ℕ) → List EF → List (List (ℕ × V)) → EF
  | x :: rest, p :: ps, known :: ks =>
    prefAt gkrPoint nVars (offs x.1.name) x.2 * p
      + termsDen gamma betaEq gkrPoint nVars x.2 (valOf S known) (busTerms x.1.buses.tail)
          (offs x.1.name + 2 ^ x.2)
      + tablesDen offs rest ps ks
  | _, _, _ => 0

/-- The columns of a table's lookups, each lookup's counted. -/
def lookupCols (t : Table) : ℕ :=
  ((busTerms t.buses.tail).map fun y => (y.1.columnsAt y.2).length).sum

/-- Every column of a table's lookups is among the columns read, no other column is, and no more
are read than the lookups have. -/
def Found (x : Table × ℕ) (known : List (ℕ × V)) : Prop :=
  (∀ y ∈ busTerms x.1.buses.tail, ∀ c ∈ y.1.columnsAt y.2, (known.find? (·.1 == c)).isSome)
    ∧ (∀ p ∈ known, ∃ y ∈ busTerms x.1.buses.tail, p.1 ∈ y.1.columnsAt y.2)
    ∧ known.length ≤ lookupCols x.1

/-- What the pass over a table does: a precompile numerator and denominator and the table's
column evaluations are read, and the table's fractions added. -/
def TableStep (offs : String → ℕ) (x : Table × ℕ)
    (R R' : V × V × ℕ × List V × List V × List (List (ℕ × V))) : Prop :=
  ∃ nmr dnm known, R'.2.2.2.1 = R.2.2.2.1 ++ [nmr] ∧ R'.2.2.2.2.1 = R.2.2.2.2.1 ++ [dnm]
    ∧ R'.2.2.2.2.2 = R.2.2.2.2.2 ++ [known] ∧ Found x known
    ∧ S.sem R'.1 = S.sem R.1 + (prefAt gkrPoint nVars (offs x.1.name) x.2 * S.sem nmr
        + termsNum gkrPoint nVars x.2 (busTerms x.1.buses.tail) (offs x.1.name + 2 ^ x.2))
    ∧ S.sem R'.2.1 = S.sem R.2.1 + (prefAt gkrPoint nVars (offs x.1.name) x.2 * S.sem dnm
        + termsDen gamma betaEq gkrPoint nVars x.2 (valOf S known) (busTerms x.1.buses.tail)
            (offs x.1.name + 2 ^ x.2))

theorem tables_of_iter {offs : String → ℕ} :
    ∀ {l : List (Table × ℕ)} {R R' : V × V × ℕ × List V × List V × List (List (ℕ × V))},
    IterOn (TableStep S gamma betaEq gkrPoint nVars offs) l R R' →
    ∃ (ns ds : List V) (ks : List (List (ℕ × V))), ns.length = l.length ∧ ds.length = l.length
      ∧ ks.length = l.length ∧ R'.2.2.2.1 = R.2.2.2.1 ++ ns ∧ R'.2.2.2.2.1 = R.2.2.2.2.1 ++ ds
      ∧ R'.2.2.2.2.2 = R.2.2.2.2.2 ++ ks ∧ List.Forall₂ Found l ks
      ∧ S.sem R'.1 = S.sem R.1 + tablesNum gkrPoint nVars offs l (ns.map S.sem)
      ∧ S.sem R'.2.1 = S.sem R.2.1
          + tablesDen S gamma betaEq gkrPoint nVars offs l (ds.map S.sem) ks := by
  intro l R R' hiter
  induction hiter with
  | nil b => exact ⟨[], [], [], rfl, rfl, rfl, by simp, by simp, by simp, List.Forall₂.nil,
      by simp [tablesNum], by simp [tablesDen]⟩
  | cons hstep _ ih =>
    obtain ⟨nmr, dnm, known, hn, hd, hk, hf, hnum, hden⟩ := hstep
    obtain ⟨ns, ds, ks, lns, lds, lks, en, ed, ek, hfs, hnum', hden'⟩ := ih
    refine ⟨nmr :: ns, dnm :: ds, known :: ks, by simp [lns], by simp [lds], by simp [lks],
      by rw [en, hn]; simp, by rw [ed, hd]; simp, by rw [ek, hk]; simp,
      List.Forall₂.cons hf hfs, ?_, ?_⟩
    · rw [hnum', hnum]; simp only [List.map_cons, tablesNum]; ring
    · rw [hden', hden]; simp only [List.map_cons, tablesDen]; ring

/-- The bytecode's fingerprint at the point: the instruction's fields, its index, and the
bytecode's domain separator. -/
def bytecodeFp (beta : List EF) (bytecode : List F) (logBytecode : ℕ) : EF :=
  evalMultilinearByEvals (bytecode.map EF.ofBase) (lastN gkrPoint logBytecode ++ lastN beta 4)
      * prod ((beta.take (beta.length - 4)).map (1 - ·))
    + mleOfIndex (lastN gkrPoint logBytecode) * betaEq.getD 12 0 + betaEq.getLastD 0 * EF.ofBase 2

/-- The numerator `logupClaims` returns: the memory's, the bytecode's and the tables'
fractions' numerators, each against `eq` of its block. -/
def claimsNum (logMemory lb : ℕ) (lay : List (String × ℕ)) (tables : List (Table × ℕ))
    (claims : LogupClaims V) : EF :=
  0 + (0 - prefAt gkrPoint nVars 0 logMemory) * S.sem claims.memoryAccEval
    + (0 - prefAt gkrPoint nVars (2 ^ logMemory) lb) * S.sem claims.bytecodeAccEval
    + tablesNum gkrPoint nVars (offsetOf lay) tables (claims.precompileNums.map S.sem)

/-- The denominator `logupClaims` returns; past the last block the denominators are one. -/
def claimsDen (logMemory lb lbPad : ℕ) (lay : ℕ × List (String × ℕ)) (beta : List EF)
    (bytecode : List F) (tables : List (Table × ℕ)) (claims : LogupClaims V) : EF :=
  0 + prefAt gkrPoint nVars 0 logMemory * (gamma
        - fingerPrint 1 [mleOfIndex (lastN gkrPoint logMemory) + 0,
            0 + S.sem claims.memoryEval] betaEq)
    + (prefAt gkrPoint nVars (2 ^ logMemory) lb
          * (gamma - bytecodeFp betaEq gkrPoint beta bytecode lb)
        + prefAt gkrPoint nVars (2 ^ logMemory) lbPad
          * mleOfZerosThenOnes (2 ^ lb) (lastN gkrPoint lbPad)) * 1
    + tablesDen S gamma betaEq gkrPoint nVars (offsetOf lay.2) tables
        (claims.precompileDens.map S.sem) claims.columnEvals
    + mleOfZerosThenOnes lay.1 gkrPoint * 1

set_option linter.overlappingInstances false in
open RetMonad in
/-- **What `logupClaims` returns**: one precompile numerator and denominator and one list of
column evaluations for each table, and as numerator and denominator the sums of the memory's,
the bytecode's and the tables' fractions, each against `eq` of its block. -/
theorem ret_logupClaims {n : Type → Type} [Monad n] [Alternative n] {σ : Type} [RetMonad n σ]
    (next : ℕ → n (List V)) (hnext : ∀ k s l s', ret (next k) s l s' → l.length = k)
    (beta : List EF) (logMemory : ℕ) (bytecode : List F) (tables : List (Table × ℕ))
    (hshape : ∀ x ∈ tables, TableShape x.1) {s s' : σ} {claims : LogupClaims V} {num den : V}
    (h : ret (logupClaims next gamma beta betaEq logMemory bytecode tables gkrPoint) s
      (claims, num, den) s') :
    let lb := Nat.log2 bytecode.length - 4
    let lbPad := max lb (((sortTablesByHeight tables).head?.map (·.2)).getD 0)
    let nVars := logupNVars logMemory lb tables
    let lay := layout logMemory lb tables
    claims.gkrPoint = gkrPoint ∧ claims.precompileNums.length = tables.length
      ∧ claims.precompileDens.length = tables.length
      ∧ claims.columnEvals.length = tables.length
      ∧ List.Forall₂ Found tables claims.columnEvals
      ∧ S.sem num = claimsNum S gkrPoint nVars logMemory lb lay.2 tables claims
      ∧ S.sem den = claimsDen S gamma betaEq gkrPoint nVars logMemory lb lbPad lay beta bytecode
          tables claims := by
  intro lb lbPad nVars lay
  unfold logupClaims at h
  simp only [RetMonad.pure_eq, RetMonad.ret_bind, RetMonad.ret_pure] at h
  obtain ⟨memAcc, _, ⟨_, _, _, _⟩, mem, _, ⟨_, _, _, _⟩, bcAcc, _, ⟨_, _, _, _⟩, lay', _, hlay,
    R, _, htables, hout, _⟩ := h
  -- the layout
  have hlay' : lay' = lay := layout_of_iter (RetMonad.forIn_list _
    (fun x r r' => r' = layoutStep r x) _ (fun x _ r s r' s' hb => by
      rw [RetMonad.ret_pure] at hb
      exact ⟨_, hb.1, rfl⟩) _ _ _ _ hlay)
  subst hlay'
  -- the tables
  have hiter := RetMonad.forIn_list _
    (TableStep S gamma betaEq gkrPoint nVars (offsetOf lay.2)) tables
    (fun x hx R s R' s' hb => by
      simp only [RetMonad.ret_bind, RetMonad.ret_pure] at hb
      obtain ⟨Q, s₁, hbuses, rfl, _⟩ := hb
      obtain ⟨pb, lookups, hbuses_eq, hpb, hlookups⟩ := hshape x hx
      rw [hbuses_eq, List.forIn_cons, RetMonad.ret_bind] at hbuses
      obtain ⟨q₁, s₂, hfirst, hrest⟩ := hbuses
      -- the precompile bus
      rw [show pb.cols.isEmpty = true by simp [hpb]] at hfirst
      simp only [↓reduceIte, RetMonad.ret_bind, RetMonad.ret_pure] at hfirst
      obtain ⟨nmr, _, ⟨_, _, _, _⟩, dnm, _, ⟨_, _, _, _⟩, rfl, _⟩ := hfirst
      -- the lookups
      have hbus := BusStep.of_iter S gamma betaEq gkrPoint nVars (h := x.2)
        (RetMonad.forIn_list _
          (fun bus r r' => BusStep S gamma betaEq gkrPoint nVars x.2 (busTerms [bus]) r r')
          lookups (fun bus hbus r s r' s' hb => by
            rw [show bus.cols.isEmpty = false by simpa using hlookups bus hbus] at hb
            simp only [Bool.false_eq_true, ↓reduceIte, RetMonad.ret_bind, RetMonad.ret_pure,
              Std.Legacy.Range.forIn_eq_forIn_range'] at hb
            obtain ⟨q, s₃, hterms, rfl, _⟩ := hb
            have hlk := Lk.of_iter S gamma betaEq gkrPoint nVars (h := x.2) (bus := bus)
              (RetMonad.forIn_list _
                (fun i r r' => Lk S gamma betaEq gkrPoint nVars x.2 [(bus, i)] r r') _
                (fun i _ r s r' s' hb => by
                  simp only [RetMonad.ret_bind, RetMonad.ret_pure] at hb
                  obtain ⟨read, _, hread, rfl, _⟩ := hb
                  exact ⟨termStep gamma betaEq gkrPoint nVars x.2 bus i r read, rfl,
                    Lk.single S gamma betaEq gkrPoint nVars x.2 bus i r read
                      (hnext _ _ _ _ hread)⟩) _ _ _ _ hterms)
            refine ⟨_, rfl, rfl, rfl, ?_⟩
            have hterms_eq : busTerms [bus] = (List.range' 0 [:bus.nTerms].size 1).map (bus, ·) := by
              simp [busTerms, Std.Legacy.Range.size]
            rw [hterms_eq]
            exact hlk) _ _ _ _ hrest)
      obtain ⟨hpn, hpd, _, _, hfound, hnum, hden⟩ := hbus
      refine ⟨_, rfl, nmr, dnm, Q.2.2.2.2.2, hpn, hpd, rfl, ?_, ?_, ?_⟩
      · have htail : x.1.buses.tail = lookups := by rw [hbuses_eq]; rfl
        rw [Found, htail]
        exact ⟨hfound.1, fun p hp => (hfound.2.1 p hp).resolve_left List.not_mem_nil, by
          have := hfound.2.2
          simpa [lookupCols, htail, proj] using this⟩
      · have htail : x.1.buses.tail = lookups := by rw [hbuses_eq]; rfl
        rw [htail]
        have := hnum
        simp only [proj, S.sem_addScaled] at this
        rw [this, add_assoc]; rfl
      · have htail : x.1.buses.tail = lookups := by rw [hbuses_eq]; rfl
        rw [htail]
        have := hden Q.2.2.2.2.2 (List.prefix_refl _)
        simp only [proj, S.sem_addScaled] at this
        rw [this, add_assoc]; rfl) _ _ _ _ htables
  obtain ⟨ns, ds, ks, lns, lds, lks, en, ed, ek, hfound, hnum, hden⟩ :=
    tables_of_iter S gamma betaEq gkrPoint nVars hiter
  simp only [Prod.mk.injEq] at hout
  obtain ⟨rfl, rfl, rfl⟩ := hout
  simp only [List.nil_append] at en ed ek
  refine ⟨rfl, by simp [en, lns], by simp [ed, lds], by simp [ek, lks], by rw [ek]; exact hfound,
    ?_, ?_⟩
  · unfold claimsNum
    simp only [en]
    rw [hnum]
    simp only [S.sem_addScaled, S.sem_const]
    rfl
  · unfold claimsDen
    simp only [ed, ek]
    rw [S.sem_addScaled, S.sem_const, hden]
    have hmem := sem_addDen S gamma betaEq (LinearValue.const 0)
      (prefAt gkrPoint nVars 0 logMemory) 1
      [(mleOfIndex (lastN gkrPoint logMemory), none), (0, some mem)]
    rw [S.sem_const] at hmem
    rw [S.sem_addScaled, S.sem_const]
    exact congrArg (fun z => z + _ + _ + _) hmem

end Logup

end LeanVM
