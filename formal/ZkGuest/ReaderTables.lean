module

public import ZkGuest.ReaderSchedule
public import ZkLeanVM.Logup.Claims

@[expose] public section

/-! The verifier stores one precompile pair and a list of distinct column evaluations per table. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {V : Type} {M : Type → Type} [Monad M] {readN : ℕ → M (List V)}

abbrev Cols (V : Type) := List (ℕ × V)
abbrev TableState (V : Type) := V × V × ℕ × List V × List V × List (Cols V)
abbrev BusState (V : Type) := V × V × ℕ × List V × List V × Cols V
abbrev LookupState (V : Type) := V × V × ℕ × Cols V

def tableKeys (t : Table) := (schedule busStep t.buses []).2

def AddedTable (t : Table) (x : TableState V) (vs : List V) (y : TableState V) :=
  ∃ n d row, (row : Cols V).map Prod.fst = tableKeys t ∧ vs = n :: d :: row.map Prod.snd ∧
    y.2.2.2.1 = x.2.2.2.1 ++ [n] ∧ y.2.2.2.2.1 = x.2.2.2.2.1 ++ [d] ∧
    y.2.2.2.2.2 = x.2.2.2.2.2 ++ [row]

inductive TableValues {V : Type} :
    List (Table × ℕ) → List V → List V → List V → List (Cols V) → Prop where
  | nil : TableValues [] [] [] [] []
  | cons {t : Table × ℕ} {ts ns ds n d vs rows} {row : Cols V}
      (keys : row.map Prod.fst = tableKeys t.1)
      (tail : TableValues ts vs ns ds rows) :
      TableValues (t :: ts) ((n :: d :: row.map Prod.snd) ++ vs) (n :: ns) (d :: ds) (row :: rows)

def AddedTables (ts : List (Table × ℕ)) (x : TableState V) (vs : List V) (y : TableState V) :=
  ∃ ns ds rows, TableValues ts vs ns ds rows ∧ y.2.2.2.1 = x.2.2.2.1 ++ ns ∧
    y.2.2.2.2.1 = x.2.2.2.2.1 ++ ds ∧ y.2.2.2.2.2 = x.2.2.2.2.2 ++ rows

def busKeys (s : BusState V) := s.2.2.2.2.2.map Prod.fst

def busValues (s : BusState V) := s.2.2.2.2.2.map Prod.snd

def precompiles (s : BusState V) := (s.2.2.2.1, s.2.2.2.2.1)

def lookupKeys (s : LookupState V) := s.2.2.2.map Prod.fst

def lookupValues (s : LookupState V) := s.2.2.2.map Prod.snd

theorem updated_values (known : Cols V) (cols : List ℕ) (vs : List V)
    (hv : vs.length = cols.length) :
    (known ++ cols.zip vs).map Prod.snd = known.map Prod.snd ++ vs := by
  rw [List.map_append, List.map_snd_zip hv.le]

theorem TableValues.unique {ts : List (Table × ℕ)} {v w ns ds ns' ds' : List V}
    {rows rows' : List (Cols V)} (a : TableValues ts v ns ds rows) (b : TableValues ts w ns' ds' rows')
    (eq : v = w) : ns = ns' ∧ ds = ds' ∧ rows = rows' := by
  induction a generalizing w ns' ds' rows' with
  | nil => cases b; exact ⟨rfl, rfl, rfl⟩
  | @cons t ts ns ds n d vs rs row keys tail ih =>
    cases b with
    | @cons _ _ _ _ _ _ ws _ other cols rest =>
      have len : row.length = other.length := by
        have h := congrArg List.length (keys.trans cols.symm)
        simpa only [List.length_map] using h
      obtain ⟨head, last⟩ := List.append_inj eq (by simp only [List.length_cons, List.length_map, len])
      simp only [List.cons.injEq] at head
      have same := (List.zip_of_prod keys head.2.2).trans (List.zip_of_prod cols rfl).symm
      obtain ⟨l, r, both⟩ := ih rest last
      rw [head.1, head.2.1, same, l, r, both]
      exact ⟨rfl, rfl, rfl⟩

theorem TableValues.prepend {t : Table × ℕ} {ts : List (Table × ℕ)} {v ns ds : List V}
    {rows : List (Cols V)} (n d : V) (row : List V) (h : row.length = (tableKeys t.1).length)
    (tail : TableValues ts v ns ds rows) :
    TableValues (t :: ts) ((n :: d :: row) ++ v) (n :: ns) (d :: ds)
      (((tableKeys t.1).zip row) :: rows) := by
  have step := TableValues.cons (n := n) (d := d) (t := t) (List.map_fst_zip h.ge) tail
  rwa [List.map_snd_zip h.le] at step

end ZkGuest.Reader
