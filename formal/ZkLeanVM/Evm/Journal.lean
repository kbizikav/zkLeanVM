module

public import ZkLeanVM.Evm.Yul

@[expose] public section

/-!
# The provenance of a transaction's reads and responses

The newest entry is first. A read uses only older writes and the initial state.
A static call to known code has a corresponding execution on the input recorded for it.
Ordinary call responses come from the supplied environment.
-/

namespace ZkLeanVM.Evm

theorem load_store (s : Word → Option Word) (k v : Word) (past : List Effect) :
    load s k (.store k v :: past) = some v := by simp [load]

theorem load_other (s : Word → Option Word) {k slot : Word} (v : Word) (past : List Effect)
    (h : slot ≠ k) : load s k (.store slot v :: past) = load s k past := by simp [load, h]

def StaticResponse (world : Word → Option Contract) (req : Request) (res : Response) : Prop :=
  req.value = 0 ∧ match world req.target with
  | none => res = ⟨true, #[]⟩
  | some code => ∃ n, run n world code req.data =
      if res.success then .returned res.data else .reverted res.data

def Consistent (env : Env) (past : List Effect) : Effect → Prop
  | .read k v => (env.context.bind fun ctx => load ctx.storage k past) = some v
  | .store .. | .emit .. => True
  | .invoke true req res => StaticResponse env.world req res
  | .invoke false req res => (env.context.bind fun ctx => ctx.invoke past req) = some res

inductive Extends (env : Env) (before : List Effect) : List Effect → Prop
  | same : Extends env before before
  | step {e past} : Consistent env past e → Extends env before past →
      Extends env before (e :: past)

theorem Extends.suffix {env : Env} {before after : List Effect} (h : Extends env before after) :
    ∃ added, after = added ++ before := by
  induction h with
  | same => exact ⟨[], rfl⟩
  | @step e _ _ _ ih =>
    obtain ⟨added, rfl⟩ := ih
    exact ⟨e :: added, rfl⟩

abbrev Recorded (env : Env) := Extends env []

namespace Recorded

variable {env : Env} {m : Machine}

theorem at_entry {after past : List Effect} {e : Effect} (h : Recorded env (after ++ e :: past)) :
    Consistent env past e := by
  induction after with
  | nil => cases h with | step he => exact he
  | cons _ _ ih => cases h with | step _ ht => exact ih ht

private def Keeps {α : Type} (env : Env) (start : List Effect) (get : α → Machine) : Except Halt α → Prop
  | .ok r => Extends env start (get r).journal
  | .error (.committed _ j) => Extends env start j
  | .error _ => True

variable {start : List Effect}

private theorem Keeps.bind {α β : Type} {f : α → Machine} {g : β → Machine}
    {x : Except Halt α} {k : α → Except Halt β} (h : Keeps env start f x)
    (hk : ∀ a, Extends env start (f a).journal → Keeps env start g (k a)) :
    Keeps env start g (x >>= k) := by
  cases x with
  | ok a => exact hk a h
  | error e => cases e <;> exact h

private abbrev Values (env : Env) (start : List Effect) := Keeps (α := List Word × Machine) env start Prod.snd
private abbrev Steps (env : Env) (start : List Effect) := Keeps (α := Flow × Array Word × Machine) env start (·.2.2)

private theorem external {ctx : Context} (hc : env.context = some ctx)
    (h : Extends env start m.journal) (o : Op) (vs : List Word) :
    Values env start (contextual ctx m o vs) := by
  unfold contextual
  split
  · exact h
  · exact h
  · exact h
  · exact h
  · split
    · exact h
    · trivial
  · split
    · rename_i v hv
      exact .step (by simp only [Consistent, hc, Option.bind_some, hv]) h
    · trivial
  · exact .step trivial h
  · simp only
    split
    · trivial
    · split
      · rename_i reply hr
        exact .step (by simp only [Consistent, hc, Option.bind_some]; exact hr) h
      · trivial
  · split
    · trivial
    · split
      · trivial
      · exact .step trivial h
  · trivial

private theorem memory (h : Extends env start m.journal) {o : Op} {vs : List Word}
    {x : Except Halt (List Word × Machine)} (hx : memOp env m o vs = some x) :
    Values env start x := by
  unfold memOp at hx
  split at hx
  all_goals first
    | cases hx; exact h
    | contradiction
    | split at hx <;> cases hx <;> first
      | exact h
      | trivial
      | unfold finish; split <;> first | exact h | trivial
    | cases hc : env.context <;> simp only [hc, Option.map_none, Option.map_some,
        Option.some.injEq, reduceCtorEq] at hx
      subst x
      exact external hc h _ _

private theorem result (h : Extends env start m.journal) {a p n q s : Word} {ok : Bool}
    {data : Array UInt8}
    (hs : StaticResponse env.world ⟨a, 0, (readBytes m.memory p.toNat n.toNat).toArray⟩ ⟨ok, data⟩) :
    Extends env start (staticResult env m a p n q s ok data).journal := by
  unfold staticResult
  simp only
  split
  · exact h
  · exact .step hs h

private structure Sound (env : Env) (start : List Effect) (n : Nat) : Prop where
  expr : ∀ e vars m, Extends env start m.journal → Values env start (eval n env e vars m)
  args : ∀ es vars m, Extends env start m.journal → Values env start (evalArgs n env es vars m)
  func : ∀ g vs m, Extends env start m.journal → Values env start (call n env g vs m)
  stmt : ∀ s vars m, Extends env start m.journal → Steps env start (exec n env s vars m)
  block : ∀ ss vars m, Extends env start m.journal → Steps env start (execs n env ss vars m)
  loop : ∀ c post body vars m, Extends env start m.journal → Steps env start (turns n env c post body vars m)

private theorem exprStep {n : Nat} (ih : Sound env start n) (e : Expr) (vars : Array Word)
    (h : Extends env start m.journal) : Values env start (eval (n+1) env e vars m) := by
  cases e <;> simp only [eval]
  · exact h
  · exact h
  · exact h
  · refine Keeps.bind (ih.args _ _ _ h) ?_
    rintro ⟨vs, t⟩ ht
    split
    · exact ht
    · split
      · exact memory ht ‹_›
      · split
        · rename_i p len _ _ _ _ _
          split
          · trivial
          · split
            · rename_i ha
              exact result ht ⟨rfl, by simp only [ha]⟩
            · rename_i c hc
              simp only
              cases hr : run n env.world c (readBytes t.memory p.toNat len.toNat).toArray with
              | returned data | reverted data =>
                exact result ht ⟨rfl, by simp only [hc]; exact ⟨n, hr⟩⟩
              | _ => trivial
        · trivial
  · refine Keeps.bind (ih.args _ _ _ h) ?_
    rintro ⟨vs, t⟩ ht
    split
    · trivial
    · exact ih.func _ _ _ ht

private theorem sound (env : Env) (start : List Effect) (n : Nat) : Sound env start n := by
  induction n with
  | zero =>
    constructor <;> intros <;> simp only [eval, evalArgs, call, exec, execs, turns] <;> trivial
  | succ n ih =>
    constructor
    · exact fun e vars _ h => exprStep ih e vars h
    · intro es vars m h
      cases es <;> simp only [evalArgs]
      · exact h
      · refine Keeps.bind (ih.args _ _ _ h) ?_
        rintro ⟨vs, t⟩ ht
        refine Keeps.bind (ih.expr _ _ _ ht) ?_
        rintro ⟨values, u⟩ hu
        split
        · rename_i he
          cases he
          exact hu
        · trivial
    · intro g vs m h
      simp only [call]
      split
      · trivial
      · exact Keeps.bind (ih.block _ _ _ h) fun _ hv => hv
    · intro s vars m h
      cases s <;> simp only [exec]
      · refine Keeps.bind (ih.expr _ _ _ h) ?_
        rintro ⟨vs, t⟩ ht
        split
        · exact ht
        · trivial
      · exact Keeps.bind (ih.expr _ _ _ h) fun _ hv => hv
      · refine Keeps.bind (ih.expr _ _ _ h) ?_
        rintro ⟨vs, t⟩ ht
        split
        · rename_i he
          cases he
          split <;> exact ih.block _ _ _ ht
        · trivial
      · exact ih.loop _ _ _ _ _ h
      · exact h
      · exact h
      · exact h
    · intro ss vars m h
      cases ss <;> simp only [execs]
      · exact h
      · refine Keeps.bind (ih.stmt _ _ _ h) ?_
        rintro ⟨fl, l, t⟩ ht
        cases fl
        · exact ih.block _ _ _ ht
        all_goals exact ht
    · intro c post body vars m h
      simp only [turns]
      refine Keeps.bind (ih.expr _ _ _ h) ?_
      rintro ⟨vs, t⟩ ht
      split
      · rename_i he
        cases he
        split
        · exact ht
        · refine Keeps.bind (ih.block _ _ _ ht) ?_
          rintro ⟨fl, l, u⟩ hu
          cases fl
          case brk => exact hu
          case leave => exact hu
          all_goals
            refine Keeps.bind (ih.block _ _ _ hu) ?_
            rintro ⟨endFlow, l', v⟩ hv
            cases endFlow <;> first | exact ih.loop _ _ _ _ _ hv | trivial
      · trivial

theorem extends_block {n : Nat} {ss : List Stmt} {l l' : Array Word} {m' : Machine} {fl : Flow}
    (h : execs n env ss l m = .ok (fl, l', m')) : Extends env m.journal m'.journal := by
  have he := (sound env m.journal n).block ss l m .same
  rw [h] at he
  exact he

theorem extends_commit {n : Nat} {ss : List Stmt} {l : Array Word} {out : Array UInt8}
    {j : List Effect} (h : execs n env ss l m = .error (.committed out j)) :
    Extends env m.journal j := by
  have he := (sound env m.journal n).block ss l m .same
  rw [h] at he
  exact he

theorem transaction {n : Nat} {world : Word → Option Contract} {c : Contract}
    {data out : Array UInt8} {value : Word} {ctx : Context} {j : List Effect}
    (h : runTransaction n world c data value ctx = .committed out j) :
    Recorded ⟨data, value, c, world, some ctx⟩ j := by
  have ht := (sound ⟨data, value, c, world, some ctx⟩ [] n).block c.main
    (Array.replicate c.vars 0) { memory := #[], returndata := #[] } .same
  simp only [runTransaction] at h
  split at h
  · rename_i he
    cases h
    rw [he] at ht
    exact ht
  · rename_i he
    subst h
    rw [he] at ht
    exact ht

theorem checked {j : List Effect} (h : Recorded env j) {req : Request} {data : Array UInt8}
    {callee : Contract} (he : Effect.invoke true req ⟨true, data⟩ ∈ j)
    (hw : env.world req.target = some callee) :
    req.value = 0 ∧ ∃ n, run n env.world callee req.data = .returned data := by
  obtain ⟨later, earlier, rfl⟩ := List.append_of_mem he
  have hh := h.at_entry
  simpa only [Consistent, StaticResponse, hw, ↓reduceIte] using hh

theorem read {later earlier : List Effect} {k v : Word} {ctx : Context}
    (h : Recorded env (later ++ .read k v :: earlier)) (hc : env.context = some ctx) :
    load ctx.storage k earlier = some v := by
  simpa only [Consistent, hc, Option.bind_some] using h.at_entry

theorem invoked {later earlier : List Effect} {req : Request} {res : Response} {ctx : Context}
    (h : Recorded env (later ++ .invoke false req res :: earlier)) (hc : env.context = some ctx) :
    ctx.invoke earlier req = some res := by
  simpa only [Consistent, hc, Option.bind_some] using h.at_entry

end Recorded
end ZkLeanVM.Evm
