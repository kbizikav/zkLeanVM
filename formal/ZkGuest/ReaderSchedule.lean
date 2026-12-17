module

public import ZkGuest.ReaderFeed

@[expose] public section

/-! The columns already seen in a table determine how many elements each lookup reads. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {α β σ : Type}

/-- This projection forgets the field arithmetic but keeps the state that chooses later reads. -/
def schedule (step : α → σ → List ℕ × σ) : List α → σ → List ℕ × σ
  | [], s => ([], s)
  | a :: l, s =>
    let head := step a s
    let rest := schedule step l head.2
    (head.1 ++ rest.1, rest.2)

def yielded (p : List EF → β → Prop) (vs : List EF) (r : ForInStep β) :=
  ∃ y, r = .yield y ∧ p vs y

theorem Consumes.mono {ns : List ℕ} {p : VerifierM Id α} {post out : List EF → α → Prop}
    (h : Consumes ns p post) (sub : ∀ vs x, post vs x → out vs x) : Consumes ns p out := by
  constructor
  intro m fs new b d n vs input
  obtain ⟨x, run, ok⟩ := h.run input
  exact ⟨x, run, sub vs x ok⟩

variable {τ : Type}

/-- The prefix of values already stored in the table stays fixed, as does
the pair of precompile arrays when the body is a lookup. -/
def Added (key : β → σ) (data : β → List EF) (keep : β → τ) (x : β) (last : σ)
    (vs : List EF) (z : β) : Prop :=
  key z = last ∧ data z = data x ++ vs ∧ keep z = keep x

theorem Consumes.each (next : α → σ → List ℕ × σ) (key : β → σ) (data : β → List EF)
    (keep : β → τ)
    {body : α → β → VerifierM Id (ForInStep β)} {l : List α} {x : β} {start : σ}
    (init : key x = start)
    (h : ∀ a ∈ l, ∀ y, Consumes (next a (key y)).1 (body a y)
      (yielded (Added key data keep y (next a (key y)).2))) :
    Consumes (schedule next l start).1 (forIn l x body)
      (Added key data keep x (schedule next l start).2) := by
  subst start
  induction l generalizing x with
  | nil =>
    rw [List.forIn_nil, schedule]
    exact .done ⟨rfl, (List.append_nil _).symm, rfl⟩
  | cons a l ih =>
    rw [List.forIn_cons, schedule]
    refine (h a List.mem_cons_self x).bind ?_
    rintro vs _ ⟨y, rfl, eq, vals, same⟩
    rw [← eq]
    refine (ih (x := y) (fun b hb => h b (List.mem_cons_of_mem _ hb))).mono ?_
    rintro ws z ⟨keys, more, stays⟩
    exact ⟨keys, by rw [more, vals, List.append_assoc], stays.trans same⟩

theorem Consumes.silent {body : α → β → VerifierM Id (ForInStep β)} {l : List α} {x : β}
    (h : ∀ a y, ∃ z, body a y = pure (.yield z)) :
    Consumes [] (forIn l x body) (fun vs _ => vs = []) := by
  induction l generalizing x with
  | nil => rw [List.forIn_nil]; exact .done rfl
  | cons a l ih =>
    obtain ⟨z, eq⟩ := h a x
    rw [List.forIn_cons, eq, pure_bind]
    exact ih

def unseen (cols known : List ℕ) : List ℕ := cols.filter fun i => !(known.contains i)

def queryStep (bus : Bus) (i : ℕ) (known : List ℕ) : List ℕ × List ℕ :=
  let missing := unseen (bus.columnsAt i) known
  ([missing.length], known ++ missing)

def busStep (bus : Bus) (known : List ℕ) : List ℕ × List ℕ :=
  if bus.cols.isEmpty then ([1, 1], known)
  else schedule (queryStep bus) (List.range' 0 bus.nTerms) known

def tableReads (t : Table) : List ℕ := (schedule busStep t.buses []).1

theorem missing_keys (cols : List ℕ) (known : List (ℕ × EF)) :
    (cols.filter fun c => !(known.any (·.1 == c))) = unseen cols (known.map Prod.fst) := by
  unfold unseen
  congr 1
  funext c
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_map]

theorem updated_keys (known : List (ℕ × EF)) (cols : List ℕ) (vs : List EF)
    (hv : vs.length = cols.length) :
    (known ++ cols.zip vs).map Prod.fst = known.map Prod.fst ++ cols := by
  rw [List.map_append, List.map_fst_zip hv.ge]

end ZkGuest.Reader
