module

public import ZkLeanVM.Evm.Logic

@[expose] public section

/-!
# Checking a read-only prefix

A checked block can only extend the journal with reads or static calls.
It must continue normally on success. A designated local can only be
assigned a literal that agrees with its prescribed value. The scan depth is a bound on the syntax and
the helper calls it unfolds, independent of the execution fuel and loop counts.
-/

namespace ZkLeanVM.Evm

def ReadOnly : List Effect → Prop
  | [] => True
  | .read .. :: past | .invoke true .. :: past => ReadOnly past
  | _ => False

theorem ReadOnly.load {j : List Effect} (h : ReadOnly j) (s : Word → Option Word) (k : Word) :
    Evm.load s k j = s k := by
  induction j with
  | nil => rfl
  | cons e _ ih =>
    cases e with
    | invoke flag _ _ => cases flag <;> first | contradiction | exact ih h
    | _ => first | contradiction | exact ih h

namespace ReadOnly

def Fixed (slot : Option (Nat × Word)) (l : Array Word) : Prop :=
  ∀ pair, slot = some pair → l.getD pair.1 0 = pair.2

def permits : Op → Bool
  | .sstore | .call | .ret => false
  | o => (logTopics o).isNone

def assigns (slot : Option (Nat × Word)) (xs : List Nat) (e : Expr) : Bool :=
  match slot with
  | none => true
  | some (i, w) => !xs.contains i || match e with
    | .lit k => xs == [i] && decide (BitVec.ofNat 256 k = w)
    | _ => false

mutual
def expr (funs : Nat → Option Fun) : Nat → Expr → Bool
  | 0, _ => false
  | k+1, .op o es => permits o && es.all (expr funs k)
  | k+1, .call f es => es.all (expr funs k) && match funs f with
    | none => false
    | some g => g.body.all (stmt funs k none)
  | _+1, _ => true

def stmt (funs : Nat → Option Fun) : Nat → Option (Nat × Word) → Stmt → Bool
  | 0, _, _ => false
  | k+1, slot, .set xs e => expr funs k e && assigns slot xs e
  | k+1, _, .expr e => expr funs k e
  | k+1, slot, .ite c yes no | k+1, slot, .loop c yes no =>
    expr funs k c && yes.all (stmt funs k slot) && no.all (stmt funs k slot)
  | _+1, _, _ => false
end

private abbrev Values (x : Except Halt (List Word × Machine)) : Prop :=
  Spec (fun _ => False) x fun r => ReadOnly r.2.journal

private abbrev Steps (size : Nat) (slot : Option (Nat × Word)) (x : Except Halt (Flow × Array Word × Machine)) : Prop :=
  Spec (fun _ => False) x fun r => r.1 = .next ∧ Fixed slot r.2.1 ∧ r.2.1.size = size ∧ ReadOnly r.2.2.journal

variable {m : Machine} {env : Env} {o : Op}

private theorem external (ctx : Context) (h : ReadOnly m.journal) (ho : permits o = true)
    (vs : List Word) : Values (contextual ctx m o vs) := by
  unfold contextual
  split
  · exact Spec.ok h
  · exact Spec.ok h
  · exact Spec.ok h
  · exact Spec.ok h
  · split
    · exact Spec.ok h
    · exact Spec.bad
  · split
    · exact Spec.ok h
    · exact Spec.bad
  · contradiction
  · contradiction
  · split
    · exact Spec.bad
    · rename_i he
      cases o <;> simp [permits, logTopics] at ho he
  · exact Spec.bad

private theorem memory (h : ReadOnly m.journal) (ho : permits o = true) {vs : List Word}
    {x : Except Halt (List Word × Machine)} (hx : memOp env m o vs = some x) :
    Values x := by
  unfold memOp at hx
  split at hx
  all_goals first
    | cases hx; exact Spec.ok h
    | contradiction
    | split at hx <;> cases hx <;> first | exact Spec.ok h | exact Spec.reverted
    | cases hc : env.context <;> simp only [hc, Option.map_none, Option.map_some,
        Option.some.injEq, reduceCtorEq] at hx
      subst x
      exact external _ h ho _

private theorem static {a p n q s : Word} {ok : Bool} {data : Array UInt8}
    (h : ReadOnly m.journal) :
    ReadOnly (staticResult env m a p n q s ok data).journal := by
  unfold staticResult
  simp only
  split <;> exact h

private theorem set_size {l l' : Array Word} {xs : List Nat} {vs : List Word}
    (he : setVars l xs vs = some l') : l'.size = l.size := by
  induction xs generalizing l vs with
  | nil => cases vs <;> cases he; rfl
  | cons x xs ih =>
    cases vs with
    | nil => cases he
    | cons v vs =>
      simp only [setVars] at he
      exact (ih he).trans (Array.size_setIfInBounds ..)

private theorem unchanged {l l' : Array Word} {xs : List Nat} {vs : List Word} {i : Nat}
    (hx : i ∉ xs) (he : setVars l xs vs = some l') : l'.getD i 0 = l.getD i 0 := by
  induction xs generalizing l vs with
  | nil => cases vs <;> cases he; rfl
  | cons x xs ih =>
    cases vs with
    | nil => cases he
    | cons v vs =>
      simp only [List.mem_cons, not_or] at hx
      simp only [setVars] at he
      rw [ih hx.2 he]
      by_cases hlt : x < l.size <;> simp [Array.getD_eq_getD_getElem?, Array.setIfInBounds, hlt, Ne.symm hx.1]

private theorem assign {slot : Option (Nat × Word)} {l l' : Array Word} {xs : List Nat} {vs : List Word}
    {e : Expr} {n : Nat} {m' : Machine}
    (hz : Fixed slot l) (ha : assigns slot xs e = true)
    (he : eval n env e l m = .ok (vs, m')) (hl : setVars l xs vs = some l') :
    Fixed slot l' := by
  rintro ⟨i, w⟩ hi
  subst slot
  dsimp only
  by_cases hx : i ∈ xs
  · cases e <;> simp [assigns, hx] at ha
    obtain ⟨rfl, rfl⟩ := ha
    have hold : l.getD i 0 = _ := hz _ rfl
    cases n <;> simp only [eval, reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, _⟩ := he
    simp only [setVars, Option.some.injEq] at hl
    subst l'
    by_cases hlt : i < l.size
    · simp [Array.getD_eq_getD_getElem?, Array.setIfInBounds, hlt]
    · simp only [Array.setIfInBounds, hlt, ↓reduceDIte]
      exact hold
  · exact (unchanged hx hl).trans (hz _ rfl)

private theorem bind {α β : Type} {x : Except Halt α} {f : α → Except Halt β}
    {P : α → Prop} {Q : β → Prop} (h : Spec (fun _ => False) x P)
    (k : ∀ a, x = .ok a → P a → Spec (fun _ => False) (f a) Q) :
    Spec (fun _ => False) (x >>= f) Q :=
  Spec.bind ⟨fun a ha => k a ha (h.1 a ha), h.2⟩

private structure Sound (env : Env) (n : Nat) : Prop where
  eval : ∀ k e l m, expr env.self.funs k e → ReadOnly m.journal →
    Values (Evm.eval n env e l m)
  args : ∀ k es l m, es.all (expr env.self.funs k) → ReadOnly m.journal →
    Values (evalArgs n env es l m)
  func : ∀ k g vs m, g.body.all (stmt env.self.funs k none) → ReadOnly m.journal →
    Values (call n env g vs m)
  one : ∀ k slot s l m, stmt env.self.funs k slot s → Fixed slot l → ReadOnly m.journal →
    Steps l.size slot (exec n env s l m)
  block : ∀ k slot ss l m, ss.all (stmt env.self.funs k slot) → Fixed slot l → ReadOnly m.journal →
    Steps l.size slot (execs n env ss l m)
  loop : ∀ k slot c post body l m, expr env.self.funs k c →
    post.all (stmt env.self.funs k slot) → body.all (stmt env.self.funs k slot) →
    Fixed slot l → ReadOnly m.journal → Steps l.size slot (turns n env c post body l m)

private theorem exprStep {n : Nat} (ih : Sound env n) {k : Nat} {e : Expr} {vars : Array Word}
    (he : expr env.self.funs k e) (h : ReadOnly m.journal) :
    Values (eval (n+1) env e vars m) := by
  cases k with
  | zero => cases he
  | succ k =>
    cases e <;> simp only [eval]
    · exact Spec.ok h
    · exact Spec.ok h
    · exact Spec.ok h
    · simp only [expr, Bool.and_eq_true] at he
      refine bind (ih.args k _ _ _ he.2 h) ?_
      rintro ⟨vs, t⟩ _ ht
      split
      · exact Spec.ok ht
      · split
        · exact memory ht he.1 ‹_›
        · split
          · rename_i p len _ _ _ _ _
            split
            · exact Spec.reverted
            · split
              · exact Spec.ok (static ht)
              · rename_i c hc
                simp only
                cases hr : run n env.world c (readBytes t.memory p.toNat len.toNat).toArray with
                | returned | reverted => exact Spec.ok (static ht)
                | committed | bad => exact Spec.bad
                | fuel => exact Spec.fuel
          · exact Spec.bad
    · simp only [expr, Bool.and_eq_true] at he
      refine bind (ih.args k _ _ _ he.1 h) ?_
      rintro ⟨vs, t⟩ _ ht
      split
      · exact Spec.bad
      · rename_i g hg
        rw [hg] at he
        exact ih.func k _ _ _ he.2 ht

private theorem sound (env : Env) (n : Nat) : Sound env n := by
  induction n with
  | zero =>
    constructor <;> intros <;> simp only [eval, evalArgs, call, exec, execs, turns] <;> exact Spec.fuel
  | succ n ih =>
    constructor
    · exact fun _ _ _ _ => exprStep ih
    · intro k es l m hs h
      cases es <;> simp only [evalArgs]
      · exact Spec.ok h
      · simp only [List.all_cons, Bool.and_eq_true] at hs
        refine bind (ih.args _ _ _ _ hs.2 h) ?_
        rintro ⟨vs, t⟩ _ ht
        refine bind (ih.eval _ _ _ _ hs.1 ht) ?_
        rintro ⟨ws, u⟩ _ hu
        split
        · rename_i he
          cases he
          exact Spec.ok hu
        · exact Spec.bad
    · intro k g vs m hg h
      simp only [call]
      split
      · exact Spec.bad
      · exact bind (ih.block _ _ _ _ _ hg (by intro _ he; cases he) h)
          fun _ _ p => Spec.ok p.2.2.2
    · intro k slot s l m hs hz h
      cases k with
      | zero => cases hs
      | succ k =>
        cases s <;> simp only [stmt, Bool.and_eq_true] at hs <;> try contradiction
        · simp only [exec]
          refine bind (ih.eval _ _ _ _ hs.1 h) ?_
          rintro ⟨vs, t⟩ he ht
          split
          · exact Spec.ok ⟨rfl, assign hz hs.2 he ‹_›, set_size ‹_›, ht⟩
          · exact Spec.bad
        · simp only [exec]
          exact bind (ih.eval _ _ _ _ hs h) fun _ _ ht => Spec.ok ⟨rfl, hz, rfl, ht⟩
        · simp only [exec]
          refine bind (ih.eval _ _ _ _ hs.1.1 h) ?_
          rintro ⟨vs, t⟩ _ ht
          split
          · rename_i he
            cases he
            split
            · exact ih.block _ _ _ _ _ hs.2 hz ht
            · exact ih.block _ _ _ _ _ hs.1.2 hz ht
          · exact Spec.bad
        · simp only [exec]
          exact ih.loop _ _ _ _ _ _ _ hs.1.1 hs.1.2 hs.2 hz h
    · intro k slot ss l m hs hz h
      cases ss <;> simp only [execs]
      · exact Spec.ok ⟨rfl, hz, rfl, h⟩
      · simp only [List.all_cons, Bool.and_eq_true] at hs
        refine bind (ih.one _ _ _ _ _ hs.1 hz h) ?_
        rintro ⟨fl, l', t⟩ _ ⟨hf, hz', he, ht⟩
        change l'.size = l.size at he
        rw [← he]
        cases hf
        exact ih.block _ _ _ _ _ hs.2 hz' ht
    · intro k slot c post body l m hc hp hb hz h
      simp only [turns]
      refine bind (ih.eval _ _ _ _ hc h) ?_
      rintro ⟨vs, t⟩ _ ht
      split
      · rename_i he
        cases he
        split
        · exact Spec.ok ⟨rfl, hz, rfl, ht⟩
        · refine bind (ih.block _ _ _ _ _ hb hz ht) ?_
          rintro ⟨fl, l', u⟩ _ ⟨hf, hz', he', hu⟩
          cases hf
          refine bind (ih.block _ _ _ _ _ hp hz' hu) ?_
          rintro ⟨fl', l'', v⟩ _ ⟨hf', hz'', he'', hv⟩
          change l'.size = l.size at he'
          change l''.size = l'.size at he''
          rw [← he', ← he'']
          cases hf'
          exact ih.loop _ _ _ _ _ _ _ hc hp hb hz'' hv
      · exact Spec.bad

theorem checked {k : Nat} {slot : Option (Nat × Word)} {ss : List Stmt} {l : List Word}
    (hs : ss.all (stmt env.self.funs k slot)) (hz : Fixed slot l.toArray)
    (h : ReadOnly m.journal) :
    SExecs (fun _ => False) env ss l m fun fl l' m' =>
      fl = .next ∧ Fixed slot l'.toArray ∧ l'.length = l.length ∧ ReadOnly m'.journal := by
  intro n
  exact ((sound env n).block k slot ss _ m hs hz h).mono fun _ p => by simpa using p

end ReadOnly
end ZkLeanVM.Evm
