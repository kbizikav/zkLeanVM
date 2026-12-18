module

public import ZkLeanVM.Evm.Journal
public import ZkLeanVM.Evm.Logic

@[expose] public section

/-! # A checkpoint reached before a successful return

`Reached P` says that some initial segment of the chronological effects satisfied
`P`. Executing additional code cannot invalidate the fact that the checkpoint
was reached. The rules handle both normal fallthrough and an explicit return.
-/

namespace ZkLeanVM.Evm

def Reached (P : List Effect → Prop) (j : List Effect) : Prop :=
  ∃ later earlier, j = later ++ earlier ∧ P earlier

variable {env : Env} {m : Machine} {l : List Word} {P : List Effect → Prop}

theorem Reached.now (h : P m.journal) : Reached P m.journal := ⟨[], _, rfl, h⟩

theorem Reached.later {j j' : List Effect} (h : Reached P j) (he : Extends env j j') :
    Reached P j' := by
  obtain ⟨extra, rfl⟩ := he.suffix
  obtain ⟨xs, past, rfl, hp⟩ := h
  exact ⟨extra ++ xs, past, by rw [List.append_assoc], hp⟩

def Checked {α : Type} (P : List Effect → Prop) (get : α → Machine) :
    Except Halt α → Prop
  | .ok r => Reached P (get r).journal
  | .error (.committed _ j) => Reached P j
  | .error _ => True

def Checkpoint (P : List Effect → Prop) (env : Env) (ss : List Stmt) (l : List Word)
    (m : Machine) : Prop :=
  ∀ n, Checked P (·.2.2) (execs n env ss l.toArray m)

namespace Checkpoint

private theorem advance {α β : Type} {x : Except Halt α} {f : α → Except Halt β}
    {Q : α → Prop} {get : β → Machine} (h : Spec (fun _ => False) x Q)
    (k : ∀ a, Q a → Checked P get (f a)) : Checked P get (x >>= f) := by
  cases x with
  | ok a => exact k a (h.1 _ rfl)
  | error e =>
    cases e with
    | committed => exact False.elim (h.2.2 _ _ rfl)
    | _ => trivial

theorem done {ss : List Stmt} (h : Reached P m.journal) : Checkpoint P env ss l m := by
  intro n
  cases he : execs n env ss l.toArray m with
  | ok r => exact h.later (Recorded.extends_block he)
  | error e =>
    cases e with
    | committed => exact h.later (Recorded.extends_commit he)
    | _ => trivial

theorem cut {xs ys : List Stmt}
    (h : SExecs (fun _ => False) env xs l m fun fl l' m' =>
      fl = .next ∧ Checkpoint P env ys l' m') :
    Checkpoint P env (xs ++ ys) l m := by
  intro n
  rw [execs_append]
  refine advance (h n) ?_
  rintro ⟨fl, l', m'⟩ ⟨hf, hp⟩
  cases hf
  exact hp (n - xs.length)

theorem append {xs ys : List Stmt} (h : Checkpoint P env xs l m) :
    Checkpoint P env (xs ++ ys) l m := by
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
    · have ha := done (P := P) (env := env) (ss := ys) (l := l'.toList) (m := m') hp
      exact ha (n - xs.length)
    all_goals exact hp

private theorem single {s : Stmt}
    (h : ∀ n, Checked P (·.2.2) (exec n env s l.toArray m)) :
    Checkpoint P env [s] l m := by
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
    (h : SEval1 (fun _ => False) env c l m fun v t =>
      (v ≠ 0 → Checkpoint P env yes l t) ∧ (v = 0 → Checkpoint P env no l t)) :
    Checkpoint P env (.ite c yes no :: tail) l m := by
  refine append (xs := [.ite c yes no]) (ys := tail) (single ?_)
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

theorem invoke {i : Nat} {g : Fun} {args : List Expr} {tail : List Stmt}
    (hg : env.self.funs i = some g)
    (h : SArgs (fun _ => False) env args l m fun vs t => vs.length = g.params →
      Checkpoint P env g.body (vs ++ List.replicate (g.vars - g.params) 0) t) :
    Checkpoint P env (.expr (.call i args) :: tail) l m := by
  refine append (xs := [.expr (.call i args)]) (ys := tail) (single ?_)
  intro n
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
            | ok r => rw [he] at hs; exact hs
            | error e => rw [he] at hs; exact hs
          · simp only [bind, Except.bind, call, ite_eq_left hvs]; trivial

theorem transaction {world : Word → Option Contract} {c : Contract} {data out : Array UInt8}
    {value : Word} {ctx : Context} {n : Nat} {j : List Effect}
    (h : Checkpoint P ⟨data, value, c, world, some ctx⟩ c.main (List.replicate c.vars 0)
      { memory := #[], returndata := #[] })
    (he : runTransaction n world c data value ctx = .committed out j) : Reached P j := by
  have ht := h n
  simp only [List.toArray_replicate] at ht
  simp only [runTransaction] at he
  split at he
  · rename_i hok
    cases he
    rw [hok] at ht
    exact ht
  · rename_i herr
    subst he
    rw [herr] at ht
    exact ht

end Checkpoint
end ZkLeanVM.Evm
