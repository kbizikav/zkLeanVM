module

public import ZkLeanVM.Evm.Journal
public import ZkLeanVM.Evm.Logic

@[expose] public section

/-! # Journals at a successful return

A committed transaction has no continuation. A normal Yul result may
still be followed by the rest of a block or by the caller. Keeping the
two postconditions separate lets a branch force an exact final journal.
-/

namespace ZkLeanVM.Evm

variable {env : Env} {m : Machine} {l : List Word} {P Q : List Effect → Prop}

def JournalResult {α : Type} (P Q : List Effect → Prop) (get : α → Machine) :
    Except Halt α → Prop
  | .ok r => Q (get r).journal
  | .error (.committed _ j) => P j
  | .error _ => True

def JournalSpec (P Q : List Effect → Prop) (env : Env) (ss : List Stmt) (l : List Word)
    (m : Machine) : Prop :=
  ∀ n, JournalResult P Q (·.2.2) (execs n env ss l.toArray m)

namespace JournalSpec

private theorem advance {α β : Type} {x : Except Halt α} {f : α → Except Halt β}
    {R : α → Prop} {get : β → Machine} (h : Spec (fun _ => False) x R)
    (k : ∀ a, R a → JournalResult P Q get (f a)) : JournalResult P Q get (x >>= f) := by
  cases x with
  | ok a => exact k a (h.1 _ rfl)
  | error e =>
    cases e with
    | committed => exact False.elim (h.2.2 _ _ rfl)
    | _ => trivial

theorem later {ss : List Stmt} (h : ∀ j, Extends env m.journal j → P j) :
    JournalSpec P P env ss l m := by
  intro n
  cases he : execs n env ss l.toArray m with
  | ok r => exact h _ (Recorded.extends_block he)
  | error e =>
    cases e with
    | committed => exact h _ (Recorded.extends_commit he)
    | _ => trivial

theorem sequence {xs ys : List Stmt}
    (h : SExecs (fun _ => False) env xs l m fun fl l' m' =>
      match fl with
      | .next => JournalSpec P Q env ys l' m'
      | _ => Q m'.journal) :
    JournalSpec P Q env (xs ++ ys) l m := by
  intro n
  rw [execs_append]
  refine advance (h n) ?_
  rintro ⟨fl, l', m'⟩ hp
  cases fl
  · exact hp (n - xs.length)
  all_goals exact hp

theorem cut {xs ys : List Stmt}
    (h : SExecs (fun _ => False) env xs l m fun fl l' m' =>
      fl = .next ∧ JournalSpec P Q env ys l' m') :
    JournalSpec P Q env (xs ++ ys) l m := by
  refine sequence fun n => (h n).mono ?_
  rintro ⟨_, _, _⟩ ⟨rfl, next⟩
  exact next

theorem append {xs ys : List Stmt} (h : JournalSpec P Q env xs l m)
    (k : ∀ l' m', Q m'.journal → JournalSpec P Q env ys l' m') :
    JournalSpec P Q env (xs ++ ys) l m := by
  intro n
  rw [execs_append]
  have hp := h n
  cases he : execs n env xs l.toArray m with
  | error e =>
    rw [he] at hp
    exact hp
  | ok r =>
    obtain ⟨fl, l', m'⟩ := r
    rw [he] at hp
    cases fl
    · exact k l'.toList m' hp (n - xs.length)
    all_goals exact hp

private theorem single {s : Stmt}
    (h : ∀ n, JournalResult P Q (·.2.2) (exec n env s l.toArray m)) :
    JournalSpec P Q env [s] l m := by
  intro n
  cases n with
  | zero => simp only [execs]; trivial
  | succ n =>
    simp only [execs]
    have hp := h n
    cases he : exec n env s l.toArray m with
    | error e => rw [he] at hp; exact hp
    | ok r =>
      obtain ⟨fl, l', m'⟩ := r
      rw [he] at hp
      cases fl
      · cases n <;> simp only [execs] <;> first | exact hp | trivial
      all_goals exact hp

theorem ite {c : Expr} {yes no tail : List Stmt}
    (k : ∀ l' m', Q m'.journal → JournalSpec P Q env tail l' m')
    (h : SEval1 (fun _ => False) env c l m fun v t =>
      (v ≠ 0 → JournalSpec P Q env yes l t) ∧ (v = 0 → JournalSpec P Q env no l t)) :
    JournalSpec P Q env (.ite c yes no :: tail) l m := by
  refine append (xs := [.ite c yes no]) (ys := tail) (single ?_) k
  intro n
  cases n with
  | zero => simp only [exec]; trivial
  | succ n =>
    simp only [exec]
    refine advance (h n) ?_
    rintro ⟨vs, m'⟩ hs
    split
    · rename_i v m'' he
      cases he
      split
      · exact hs.2 ‹_› n
      · exact hs.1 ‹_› n
    · trivial

theorem closed_branch {c : Expr} {yes no tail : List Stmt}
    (h : SEval1 (fun _ => False) env c l m fun v t =>
      (v ≠ 0 → JournalSpec P (fun _ => False) env yes l t) ∧
      (v = 0 → JournalSpec P (fun _ => False) env no l t)) :
    JournalSpec P (fun _ => False) env (.ite c yes no :: tail) l m :=
  ite (fun _ _ => False.elim) h

/-- The caller resumes after either fallthrough or a local `leave`. -/
theorem invoke {i : Nat} {g : Fun} {args : List Expr} {tail : List Stmt} {A : List Effect → Prop}
    (hg : env.self.funs i = some g)
    (k : ∀ m', A m'.journal → JournalSpec P Q env tail l m')
    (h : SArgs (fun _ => False) env args l m fun vs t => vs.length = g.params →
      JournalSpec P A env g.body (vs ++ List.replicate (g.vars - g.params) 0) t) :
    JournalSpec P Q env (.expr (.call i args) :: tail) l m := by
  intro n
  cases n with
  | zero => simp only [execs]; trivial
  | succ n =>
    simp only [execs]
    cases n with
    | zero => simp only [exec]; trivial
    | succ n =>
      simp only [exec]
      cases n with
      | zero => simp only [eval]; trivial
      | succ n =>
        simp only [eval, hg]
        cases ha : evalArgs n env args l.toArray m with
        | error e =>
          cases e with
          | committed => exact False.elim ((h n).2.2 _ _ ha)
          | _ => trivial
        | ok r =>
          obtain ⟨vs, t⟩ := r
          have hp := (h n).1 _ ha
          cases n with
          | zero => simp only [bind, Except.bind, call]; trivial
          | succ n =>
            by_cases hvs : vs.length = g.params
            · simp only [bind, Except.bind, call, hvs, ne_eq, not_true_eq_false, ite_false]
              have hs := hp hvs n
              cases he : execs n env g.body (vs ++ List.replicate (g.vars - g.params) 0).toArray t with
              | ok r => rw [he] at hs; exact k _ hs (n + 3)
              | error e => rw [he] at hs; cases e <;> exact hs
            · simp only [bind, Except.bind, call, ite_eq_left hvs]; trivial

theorem return_empty {tail : List Stmt} (h : P m.journal) :
    JournalSpec P Q env (.expr (.op .ret [.lit 0, .lit 0]) :: tail) l m := by
  intro n
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => trivial
  | _ + 6 =>
    simp only [execs, exec, eval, evalArgs, bind, Except.bind, pureOp, memOp, finish]
    cases env.context with
    | none => trivial
    | some => exact h

theorem transaction {world : Word → Option Contract} {c : Contract} {data out : Array UInt8}
    {value : Word} {ctx : Context} {n : Nat} {j : List Effect}
    (done : ∀ j, Q j → P j)
    (h : JournalSpec P Q ⟨data, value, c, world, some ctx⟩ c.main (List.replicate c.vars 0)
      { memory := #[], returndata := #[] })
    (he : runTransaction n world c data value ctx = .committed out j) : P j := by
  have ht := h n
  simp only [List.toArray_replicate] at ht
  simp only [runTransaction] at he
  split at he
  · rename_i hok
    cases he
    rw [hok] at ht
    exact done _ ht
  · rename_i herr
    subst he
    rw [herr] at ht
    exact ht

end JournalSpec

/-- A prefix of the chronological journal satisfied the predicate. -/
def Reached (P : List Effect → Prop) (j : List Effect) : Prop :=
  ∃ later earlier, j = later ++ earlier ∧ P earlier

theorem Reached.now (h : P m.journal) : Reached P m.journal := ⟨[], _, rfl, h⟩

theorem Reached.later {j j' : List Effect} (h : Reached P j) (he : Extends env j j') :
    Reached P j' := by
  obtain ⟨extra, rfl⟩ := he.suffix
  obtain ⟨xs, past, rfl, hp⟩ := h
  exact ⟨extra ++ xs, past, by rw [List.append_assoc], hp⟩

def Checked {α : Type} (P : List Effect → Prop) (get : α → Machine) :=
  JournalResult (Reached P) (Reached P) get

def Checkpoint (P : List Effect → Prop) := JournalSpec (Reached P) (Reached P)

namespace Checkpoint

theorem done {ss : List Stmt} (h : Reached P m.journal) : Checkpoint P env ss l m :=
  JournalSpec.later fun _ he => h.later he

theorem cut {xs ys : List Stmt}
    (h : SExecs (fun _ => False) env xs l m fun fl l' m' =>
      fl = .next ∧ Checkpoint P env ys l' m') :
    Checkpoint P env (xs ++ ys) l m :=
  JournalSpec.cut h

theorem append {xs ys : List Stmt} (h : Checkpoint P env xs l m) :
    Checkpoint P env (xs ++ ys) l m :=
  JournalSpec.append h fun _ _ hp => done hp

theorem ite {c : Expr} {yes no tail : List Stmt}
    (h : SEval1 (fun _ => False) env c l m fun v t =>
      (v ≠ 0 → Checkpoint P env yes l t) ∧ (v = 0 → Checkpoint P env no l t)) :
    Checkpoint P env (.ite c yes no :: tail) l m :=
  JournalSpec.ite (fun _ _ hp => done hp) h

theorem invoke {i : Nat} {g : Fun} {args : List Expr} {tail : List Stmt}
    (hg : env.self.funs i = some g)
    (h : SArgs (fun _ => False) env args l m fun vs t => vs.length = g.params →
      Checkpoint P env g.body (vs ++ List.replicate (g.vars - g.params) 0) t) :
    Checkpoint P env (.expr (.call i args) :: tail) l m :=
  JournalSpec.invoke hg (fun _ hp => done hp) h

theorem transaction {world : Word → Option Contract} {c : Contract} {data out : Array UInt8}
    {value : Word} {ctx : Context} {n : Nat} {j : List Effect}
    (h : Checkpoint P ⟨data, value, c, world, some ctx⟩ c.main (List.replicate c.vars 0)
      { memory := #[], returndata := #[] })
    (he : runTransaction n world c data value ctx = .committed out j) : Reached P j :=
  JournalSpec.transaction (fun _ hp => hp) h he

end Checkpoint

namespace JournalSpec

private theorem laterTurns {c : Expr} {post body : List Stmt} {vars : Array Word} {n : Nat}
    (h : ∀ j, Extends env m.journal j → P j) :
    JournalResult P P (·.2.2) (turns n env c post body vars m) := by
  have hp := later (ss := [.loop c post body]) (l := vars.toList) h (n + 2)
  simp only [execs, exec, Array.toArray_toList] at hp
  cases he : turns n env c post body vars m with
  | error e => rw [he] at hp; exact hp
  | ok r =>
    obtain ⟨fl, _, _⟩ := r
    rw [he] at hp
    cases fl <;> exact hp

private theorem resume {A : List Effect → Prop} {α β : Type} {x : Except Halt α}
    {f : α → Except Halt β} {read : α → Machine} {get : β → Machine}
    (hit : ∀ j, Reached A j → P j) (h : Checked A read x)
    (k : ∀ a, Reached A (read a).journal → JournalResult P P get (f a)) :
    JournalResult P P get (x >>= f) := by
  cases x with
  | ok a => exact k a h
  | error e => cases e <;> first | exact hit _ h | trivial

/-- The invariant is needed only until a persistent journal prefix is established. -/
theorem loop {c : Expr} {post body : List Stmt} {A : List Effect → Prop}
    (I : List Word → Machine → Prop) (initial : I l m) (hit : ∀ j, Reached A j → P j)
    (step : ∀ a t, I a t → SEval1 (fun _ => False) env c a t fun v u =>
      (v = 0 → P u.journal) ∧ (v ≠ 0 →
        SExecs (fun _ => False) env body a u
          (turnEnd (fun _ => False) env post I (fun _ _ s => P s.journal)) ∨
        Checkpoint A env body a u)) :
    JournalSpec P P env [.loop c post body] l m := by
  refine single ?_
  intro n
  cases n with
  | zero => simp only [exec]; trivial
  | succ n =>
    simp only [exec]
    induction n generalizing l m with
    | zero => simp only [turns]; trivial
    | succ n ih =>
      simp only [turns]
      refine advance (step l m initial n) ?_
      rintro ⟨vs, t⟩ hs
      split
      · rename_i v u he
        cases he
        by_cases hv : v = 0
        · simp only [hv, ite_true]; exact hs.1 hv
        simp only [hv, ite_false]
        rcases hs.2 hv with bodyStep | reached
        · refine advance (bodyStep n) ?_
          rintro ⟨fl, a, u⟩ hb
          cases fl
          case brk => exact hb
          case leave => exact hb
          all_goals
            refine advance (hb n) ?_
            rintro ⟨fl', b, s⟩ hp
            cases fl' <;> first | exact ih (hp rfl) | trivial
        · refine resume hit (reached n) ?_
          rintro ⟨fl, a, u⟩ hb
          cases fl
          case brk => exact hit _ hb
          case leave => exact hit _ hb
          all_goals
            refine resume hit (Checkpoint.done (ss := post) (l := a.toList) (env := env) hb n) ?_
            rintro ⟨fl', b, s⟩ hp
            cases fl' <;> first | exact laterTurns fun j ext => hit j (hp.later ext) | trivial
      · trivial

end JournalSpec
end ZkLeanVM.Evm
