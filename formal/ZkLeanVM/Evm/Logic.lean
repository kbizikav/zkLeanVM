module

public import ZkLeanVM.Evm.Yul

@[expose] public section

/-!
# What a run of Yul gives, when it gives something

Rules to read a contract's code by: of a run that has a result, the result is what the rules
say; of a run that returns data, the data is. Nothing is said of a run that reverts or that
lacks fuel, so that what is proved of a contract is of the calls it accepts. The rules are the
model's (`Yul.lean`) one step at a time, the fuel gone from them: an expression, an instruction,
a statement and the ones after it, a call of a function, a loop by what its turns keep. The
variables are a list, so that a rule's reading or setting of one computes.

`yul_run` applies them as far as they go without a choice; `yul_run using h` also enters a call
of a function (`h`: the functions the code calls are the contract's), up to the call's values,
where the rule is the theorem proved of that function. Both stop at a loop, which asks what its
turns keep.
-/

namespace ZkLeanVM.Evm

variable {α β : Type} {R : Array UInt8 → Prop}

/-- A run that has a result has one of which `P` holds, and one that returns data returns data
of which `R` holds. -/
def Spec (R : Array UInt8 → Prop) (x : Except Halt α) (P : α → Prop) : Prop :=
  (∀ a, x = .ok a → P a) ∧ (∀ d, x = .error (.returned d) → R d) ∧
    ∀ d j, x = .error (.committed d j) → R d

theorem Spec.ok {a : α} {P : α → Prop} (h : P a) : Spec R (.ok a) P :=
  ⟨fun _ e => (by cases e; exact h), nofun, nofun⟩

theorem Spec.returned {d : Array UInt8} {P : α → Prop} (h : R d) :
    Spec R (.error (.returned d)) P :=
  ⟨nofun, (fun _ e => by cases e; exact h), nofun⟩

theorem Spec.finish {d : Array UInt8} {P : α → Prop} {env : Env} {m : Machine} (h : R d) :
    Spec R (.error (Evm.finish env m d)) P := by
  unfold Evm.finish
  split
  · exact Spec.returned h
  · exact ⟨nofun, nofun, fun _ _ e => by cases e; exact h⟩

theorem Spec.reverted {d : Array UInt8} {P : α → Prop} : Spec R (.error (.reverted d)) P :=
  ⟨nofun, nofun, nofun⟩

theorem Spec.fuel {P : α → Prop} : Spec R (.error .fuel) P :=
  ⟨nofun, nofun, nofun⟩

theorem Spec.bad {P : α → Prop} : Spec R (.error .bad) P :=
  ⟨nofun, nofun, nofun⟩

theorem Spec.bind {x : Except Halt α} {f : α → Except Halt β} {P : β → Prop}
    (h : Spec R x fun a => Spec R (f a) P) : Spec R (x >>= f) P := by
  cases x with
  | error e =>
    change Spec R (.error e) P
    simpa [Spec] using h
  | ok a => exact h.1 a rfl

theorem Spec.mono {x : Except Halt α} {P Q : α → Prop} (h : Spec R x P) (hpq : ∀ a, P a → Q a) :
    Spec R x Q :=
  ⟨fun a ha => hpq a (h.1 a ha), h.2⟩

/-- A step that fails past the memory, and otherwise goes on. -/
theorem Spec.far {c : Bool} {d : Array UInt8} {a : α} {P : α → Prop} (h : c = false → P a) :
    Spec R (if c = true then .error (.reverted d) else .ok a) P := by
  cases c with
  | true => exact Spec.reverted
  | false => exact Spec.ok (h rfl)

/-- Of one value. -/
def one (Q : Word → Machine → Prop) : List Word → Machine → Prop
  | [v], m => Q v m
  | _, _ => True

/-- What holds of an expression's one value and of the memory after it. -/
def SEval1 (R : Array UInt8 → Prop) (env : Env) (e : Expr) (l : List Word) (m : Machine)
    (Q : Word → Machine → Prop) : Prop :=
  ∀ n, Spec R (eval n env e l.toArray m) fun r => one Q r.1 r.2

def SArgs (R : Array UInt8 → Prop) (env : Env) (es : List Expr) (l : List Word) (m : Machine)
    (Q : List Word → Machine → Prop) : Prop :=
  ∀ n, Spec R (evalArgs n env es l.toArray m) fun r => Q r.1 r.2

/-- What holds after statements: of how they end, of the variables, of the memory. -/
def SExecs (R : Array UInt8 → Prop) (env : Env) (ss : List Stmt) (l : List Word) (m : Machine)
    (Q : Flow → List Word → Machine → Prop) : Prop :=
  ∀ n, Spec R (execs n env ss l.toArray m) fun r => Q r.1 r.2.1.toList r.2.2

def STurns (R : Array UInt8 → Prop) (env : Env) (c : Expr) (post body : List Stmt)
    (l : List Word) (m : Machine) (Q : Flow → List Word → Machine → Prop) : Prop :=
  ∀ n, Spec R (turns n env c post body l.toArray m) fun r => Q r.1 r.2.1.toList r.2.2

/-- What holds of a function's values on these arguments. -/
def SCall (R : Array UInt8 → Prop) (env : Env) (g : Fun) (vs : List Word) (m : Machine)
    (Q : List Word → Machine → Prop) : Prop :=
  ∀ n, Spec R (call n env g vs m) fun r => Q r.1 r.2

/-- After statements that went on to the next: the rest; otherwise their end. -/
def andThen (R : Array UInt8 → Prop) (env : Env) (ss : List Stmt)
    (Q : Flow → List Word → Machine → Prop) : Flow → List Word → Machine → Prop
  | .next, l, m => SExecs R env ss l m Q
  | fl, l, m => Q fl l m

/-- After a loop's body: the loop's end at a `break` or a `leave`, otherwise what is done
between turns, which keeps `I`. -/
def turnEnd (R : Array UInt8 → Prop) (env : Env) (post : List Stmt)
    (I : List Word → Machine → Prop) (Q : Flow → List Word → Machine → Prop) :
    Flow → List Word → Machine → Prop
  | .brk, l, m => Q .next l m
  | .leave, l, m => Q .leave l m
  | _, l, m => SExecs R env post l m fun fl l' m' => fl = .next → I l' m'

/-- Variables set to values, as many of the ones as of the others. -/
def setList (l : List Word) : List Nat → List Word → Option (List Word)
  | [], [] => some l
  | x :: xs, v :: vs => setList (l.set x v) xs vs
  | _, _ => none

theorem setVars_toArray (l : List Word) (xs : List Nat) (vs : List Word) :
    setVars l.toArray xs vs = (setList l xs vs).map List.toArray := by
  induction xs generalizing l vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs => simp only [setVars, setList, List.setIfInBounds_toArray, ih]

theorem getD_toArray (l : List Word) (x : Nat) : l.toArray.getD x 0 = l.getD x 0 := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-! ## The memory -/

def Machine.load (m : Machine) (p : Word) : Word := wordOfBytes (readBytes m.memory p.toNat 32)

/-- Bytes written. -/
def Machine.write (m : Machine) (p : Nat) (bs : List UInt8) : Machine :=
  { m with memory := writeBytes m.memory p bs }

def Machine.store (m : Machine) (p v : Word) : Machine := m.write p.toNat (bytesOfWord v)

/-- A call of another contract: its result is of a run of that contract's code. -/
def staticSpec (env : Env) (m : Machine) (Q : List Word → Machine → Prop)
    (address inAt inSize outAt outSize : Word) : Prop :=
  tooFar inAt inSize = false → tooFar outAt outSize = false →
  match env.world address with
  | none => Q [1] (staticResult env m address inAt inSize outAt outSize true #[])
  | some callee => ∀ n out,
    (run n env.world callee (readBytes m.memory inAt.toNat inSize.toNat).toArray = .returned out →
      Q [1] (staticResult env m address inAt inSize outAt outSize true out)) ∧
    (run n env.world callee (readBytes m.memory inAt.toNat inSize.toNat).toArray = .reverted out →
      Q [0] (staticResult env m address inAt inSize outAt outSize false out))

/-- What an instruction gives on its arguments. -/
def OpSpec (R : Array UInt8 → Prop) (env : Env) (o : Op) (vs : List Word) (m : Machine)
    (Q : List Word → Machine → Prop) : Prop :=
  match pureOp o vs with
  | some v => Q [v] m
  | none =>
    match memOp env m o vs with
    | some x => Spec R x fun r => Q r.1 r.2
    | none =>
      match o, vs with
      | .staticcall, [_, address, inAt, inSize, outAt, outSize] =>
        staticSpec env m Q address inAt inSize outAt outSize
      | _, _ => True

variable {env : Env} {l : List Word} {m : Machine}

/-! ## Expressions -/

theorem SEval1.mono {e : Expr} {Q Q' : Word → Machine → Prop} (h : SEval1 R env e l m Q)
    (hq : ∀ v m', Q v m' → Q' v m') : SEval1 R env e l m Q' := by
  intro n
  refine (h n).mono ?_
  rintro ⟨vs, m'⟩ hv
  match vs, hv with
  | [v], hv => exact hq v m' hv
  | [], _ => trivial
  | _ :: _ :: _, _ => trivial

theorem SEval1.lit {k : Nat} {Q : Word → Machine → Prop} (h : Q (BitVec.ofNat 256 k) m) :
    SEval1 R env (.lit k) l m Q := by
  intro n
  cases n with
  | zero => simp only [eval]; exact Spec.fuel
  | succ n => simp only [eval]; exact Spec.ok h

theorem SEval1.var {x : Nat} {Q : Word → Machine → Prop} (h : Q (l.getD x 0) m) :
    SEval1 R env (.var x) l m Q := by
  intro n
  cases n with
  | zero => simp only [eval]; exact Spec.fuel
  | succ n => simp only [eval, getD_toArray]; exact Spec.ok h

theorem SEval1.imm {k : Nat} {Q : Word → Machine → Prop} (h : Q (env.self.imm k) m) :
    SEval1 R env (.imm k) l m Q := by
  intro n
  cases n with
  | zero => simp only [eval]; exact Spec.fuel
  | succ n => simp only [eval]; exact Spec.ok h

theorem SArgs.nil {Q : List Word → Machine → Prop} (h : Q [] m) : SArgs R env [] l m Q := by
  intro n
  cases n with
  | zero => simp only [evalArgs]; exact Spec.fuel
  | succ n => simp only [evalArgs]; exact Spec.ok h

/-- The arguments, from the last to the first. -/
theorem SArgs.cons {e : Expr} {es : List Expr} {Q : List Word → Machine → Prop}
    (h : SArgs R env es l m fun vs m' => SEval1 R env e l m' fun v m'' => Q (v :: vs) m'') :
    SArgs R env (e :: es) l m Q := by
  intro n
  cases n with
  | zero => simp only [evalArgs]; exact Spec.fuel
  | succ n =>
    simp only [evalArgs]
    refine Spec.bind ((h n).mono ?_)
    rintro ⟨vs, m'⟩ he
    refine Spec.bind ((he n).mono ?_)
    rintro ⟨r, m''⟩ hr
    split
    · rename_i v m3 heq
      cases heq
      exact Spec.ok hr
    · exact Spec.bad

/-- An instruction, by what it gives on its arguments' values. -/
theorem spec_op {o : Op} {args : List Expr} {Q : List Word → Machine → Prop}
    (h : SArgs R env args l m fun vs m' => OpSpec R env o vs m' Q) (n : Nat) :
    Spec R (eval n env (.op o args) l.toArray m) fun r => Q r.1 r.2 := by
  cases n with
  | zero => simp only [eval]; exact Spec.fuel
  | succ n =>
    simp only [eval]
    refine Spec.bind ((h n).mono ?_)
    rintro ⟨vs, m'⟩ hop
    simp only [OpSpec] at hop
    cases hp : pureOp o vs with
    | some v => simp only [hp] at hop ⊢; exact Spec.ok hop
    | none =>
      simp only [hp] at hop ⊢
      cases hm : memOp env m' o vs with
      | some x => simp only [hm] at hop ⊢; exact hop
      | none =>
        simp only [hm] at hop ⊢
        split
        · rename_i address inAt inSize outAt outSize
          simp only [staticSpec] at hop
          split
          · exact Spec.reverted
          · rename_i hfar
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hfar
            have hop := hop hfar.1 hfar.2
            split
            · rename_i hw; simp only [hw] at hop; exact Spec.ok hop
            · rename_i callee hw
              simp only [hw] at hop
              cases hr : run n env.world callee
                  (readBytes m'.memory inAt.toNat inSize.toNat).toArray with
              | returned out => exact Spec.ok ((hop n out).1 hr)
              | reverted out => exact Spec.ok ((hop n out).2 hr)
              | fuel => exact Spec.fuel
              | committed | bad => exact Spec.bad
        · exact Spec.bad

/-- A call of a function, by what holds of the function on its arguments' values. -/
theorem spec_call {f : Nat} {g : Fun} {args : List Expr} {Q : List Word → Machine → Prop}
    (hg : env.self.funs f = some g) (h : SArgs R env args l m fun vs m' => SCall R env g vs m' Q)
    (n : Nat) : Spec R (eval n env (.call f args) l.toArray m) fun r => Q r.1 r.2 := by
  cases n with
  | zero => simp only [eval]; exact Spec.fuel
  | succ n =>
    simp only [eval]
    refine Spec.bind ((h n).mono ?_)
    rintro ⟨vs, m'⟩ hc
    simp only [hg]
    exact hc n

theorem SEval1.call {f : Nat} {g : Fun} {args : List Expr} {Q : Word → Machine → Prop}
    (hg : env.self.funs f = some g)
    (h : SArgs R env args l m fun vs m' => SCall R env g vs m' (one Q)) :
    SEval1 R env (.call f args) l m Q :=
  spec_call hg h

/-- An instruction of one argument that reads no memory. -/
theorem SEval1.pure1 {o : Op} {e : Expr} {f : Word → Word} {Q : Word → Machine → Prop}
    (ho : ∀ a, pureOp o [a] = some (f a)) (h : SEval1 R env e l m fun a m' => Q (f a) m') :
    SEval1 R env (.op o [e]) l m Q :=
  spec_op (SArgs.cons (SArgs.nil (h.mono fun a m' hq => by
    simp only [OpSpec, ho]; exact hq)))

theorem SEval1.pure2 {o : Op} {e1 e2 : Expr} {f : Word → Word → Word}
    {Q : Word → Machine → Prop} (ho : ∀ a b, pureOp o [a, b] = some (f a b))
    (h : SEval1 R env e2 l m fun b m' => SEval1 R env e1 l m' fun a m'' => Q (f a b) m'') :
    SEval1 R env (.op o [e1, e2]) l m Q :=
  spec_op (SArgs.cons (SArgs.cons (SArgs.nil (h.mono fun b m' h1 => h1.mono fun a m'' hq => by
    simp only [OpSpec, ho]; exact hq))))

theorem SEval1.pure3 {o : Op} {e1 e2 e3 : Expr} {f : Word → Word → Word → Word}
    {Q : Word → Machine → Prop} (ho : ∀ a b c, pureOp o [a, b, c] = some (f a b c))
    (h : SEval1 R env e3 l m fun c m' => SEval1 R env e2 l m' fun b m'' =>
      SEval1 R env e1 l m'' fun a m3 => Q (f a b c) m3) :
    SEval1 R env (.op o [e1, e2, e3]) l m Q :=
  spec_op (SArgs.cons (SArgs.cons (SArgs.cons (SArgs.nil (h.mono fun c m' h1 =>
    h1.mono fun b m'' h2 => h2.mono fun a m3 hq => by simp only [OpSpec, ho]; exact hq)))))

/-- A shift by a constant. -/
theorem SEval1.shlLit {k : Nat} {e : Expr} {Q : Word → Machine → Prop} (hk : k < 2 ^ 256)
    (h : SEval1 R env e l m fun a m' => Q (a <<< k) m') :
    SEval1 R env (.op .shl [.lit k, e]) l m Q :=
  SEval1.pure2 (fun _ _ => rfl) (h.mono fun a m' hq => SEval1.lit (by
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]))

theorem SEval1.shrLit {k : Nat} {e : Expr} {Q : Word → Machine → Prop} (hk : k < 2 ^ 256)
    (h : SEval1 R env e l m fun a m' => Q (a >>> k) m') :
    SEval1 R env (.op .shr [.lit k, e]) l m Q :=
  SEval1.pure2 (fun _ _ => rfl) (h.mono fun a m' hq => SEval1.lit (by
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]))

/-- A remainder by a constant that is not zero. -/
theorem SEval1.modLit {k : Nat} {e : Expr} {Q : Word → Machine → Prop}
    (hk : BitVec.ofNat 256 k ≠ 0) (h : SEval1 R env e l m fun a m' => Q (a % BitVec.ofNat 256 k) m') :
    SEval1 R env (.op .mod [e, .lit k]) l m Q :=
  SEval1.pure2 (fun _ _ => rfl) (SEval1.lit (h.mono fun a m' hq => by
    simp only [hk, ite_false]; exact hq))

theorem SEval1.divLit {k : Nat} {e : Expr} {Q : Word → Machine → Prop}
    (hk : BitVec.ofNat 256 k ≠ 0) (h : SEval1 R env e l m fun a m' => Q (a / BitVec.ofNat 256 k) m') :
    SEval1 R env (.op .div [e, .lit k]) l m Q :=
  SEval1.pure2 (fun _ _ => rfl) (SEval1.lit (h.mono fun a m' hq => by
    simp only [hk, ite_false]; exact hq))

/-- A product's remainder, the factor and the modulus constants. -/
theorem SEval1.mulmodLit {s k : Nat} {e : Expr} {Q : Word → Machine → Prop} (hs : s < 2 ^ 256)
    (hk : k < 2 ^ 256) (hk0 : BitVec.ofNat 256 k ≠ 0)
    (h : SEval1 R env e l m fun a m' => Q (BitVec.ofNat 256 (a.toNat * s % k)) m') :
    SEval1 R env (.op .mulmod [e, .lit s, .lit k]) l m Q :=
  SEval1.pure3 (fun _ _ _ => rfl) (SEval1.lit (SEval1.lit (h.mono fun a m' hq => by
    simp only [hk0, ite_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hk]
    exact hq)))

theorem SEval1.mload {e : Expr} {Q : Word → Machine → Prop}
    (h : SEval1 R env e l m fun p m' => tooFar p 32 = false → Q (m'.load p) m') :
    SEval1 R env (.op .mload [e]) l m Q :=
  spec_op (SArgs.cons (SArgs.nil (h.mono fun p m' hq => by
    simp only [OpSpec, pureOp, memOp]; exact Spec.far hq)))

theorem SEval1.caller {ctx : Context} {Q : Word → Machine → Prop}
    (hc : env.context = some ctx) (h : Q ctx.sender m) :
    SEval1 R env (.op .caller []) l m Q :=
  spec_op (SArgs.nil (by
    simp only [OpSpec, pureOp, memOp, hc, Option.map_some, contextual]
    exact Spec.ok h))

theorem SEval1.sload {e : Expr} {ctx : Context} {Q : Word → Machine → Prop}
    (hc : env.context = some ctx)
    (h : SEval1 R env e l m fun k t => ∀ v, load ctx.storage k t.journal = some v →
      Q v { t with journal := .read k v :: t.journal }) :
    SEval1 R env (.op .sload [e]) l m Q :=
  spec_op (SArgs.cons (SArgs.nil (h.mono fun k t hq => by
    simp only [OpSpec, pureOp, memOp, hc, Option.map_some, contextual]
    split
    · exact Spec.ok (hq _ ‹_›)
    · exact Spec.bad)))

theorem SEval1.keccak256 {e1 e2 : Expr} {Q : Word → Machine → Prop}
    (h : SEval1 R env e2 l m fun n m' => SEval1 R env e1 l m' fun p m'' => tooFar p n = false →
      Q (wordOfBytes (Terminal.keccak256 (readBytes m''.memory p.toNat n.toNat))) m'') :
    SEval1 R env (.op .keccak256 [e1, e2]) l m Q :=
  spec_op (SArgs.cons (SArgs.cons (SArgs.nil (h.mono fun n m' h1 => h1.mono fun p m'' hq => by
    simp only [OpSpec, pureOp, memOp]; exact Spec.far hq))))

theorem SEval1.calldataload {e : Expr} {Q : Word → Machine → Prop}
    (h : SEval1 R env e l m fun i m' =>
      Q (wordOfBytes (readBytes env.calldata i.toNat 32)) m') :
    SEval1 R env (.op .calldataload [e]) l m Q :=
  spec_op (SArgs.cons (SArgs.nil (h.mono fun i m' hq => by
    simp only [OpSpec, pureOp, memOp]; exact Spec.ok hq)))

theorem SEval1.calldatasize {Q : Word → Machine → Prop}
    (h : Q (BitVec.ofNat 256 env.calldata.size) m) : SEval1 R env (.op .calldatasize []) l m Q :=
  spec_op (SArgs.nil (by simp only [OpSpec, pureOp, memOp]; exact Spec.ok h))

theorem SEval1.returndatasize {Q : Word → Machine → Prop}
    (h : Q (BitVec.ofNat 256 m.returndata.size) m) :
    SEval1 R env (.op .returndatasize []) l m Q :=
  spec_op (SArgs.nil (by simp only [OpSpec, pureOp, memOp]; exact Spec.ok h))

theorem SEval1.callvalue {Q : Word → Machine → Prop} (h : Q env.callvalue m) :
    SEval1 R env (.op .callvalue []) l m Q :=
  spec_op (SArgs.nil (by simp only [OpSpec, pureOp, memOp]; exact Spec.ok h))

theorem SEval1.gas {Q : Word → Machine → Prop} (h : Q env.gas m) :
    SEval1 R env (.op .gas []) l m Q :=
  spec_op (SArgs.nil (by simp only [OpSpec, pureOp, memOp]; exact Spec.ok h))

theorem SEval1.staticcall {e1 e2 e3 e4 e5 e6 : Expr} {Q : Word → Machine → Prop}
    (h : SEval1 R env e6 l m fun outSize m1 => SEval1 R env e5 l m1 fun outAt m2 =>
      SEval1 R env e4 l m2 fun inSize m3 => SEval1 R env e3 l m3 fun inAt m4 =>
      SEval1 R env e2 l m4 fun address m5 => SEval1 R env e1 l m5 fun _ m6 =>
      staticSpec env m6 (one Q) address inAt inSize outAt outSize) :
    SEval1 R env (.op .staticcall [e1, e2, e3, e4, e5, e6]) l m Q :=
  spec_op (SArgs.cons (SArgs.cons (SArgs.cons (SArgs.cons (SArgs.cons (SArgs.cons (SArgs.nil
    (h.mono fun _ _ h1 => h1.mono fun _ _ h2 => h2.mono fun _ _ h3 => h3.mono fun _ _ h4 =>
      h4.mono fun _ _ h5 => h5.mono fun _ _ hq => by
        simp only [OpSpec, pureOp, memOp]; exact hq))))))))

/-! ## Functions -/

/-- A function's values, by its body's run on its arguments and on zeros. -/
theorem SCall.intro {g : Fun} {vs : List Word} {Q : List Word → Machine → Prop}
    (h : SExecs R env g.body (vs ++ List.replicate (g.vars - g.params) 0) m
      fun _ l' m' => Q (g.rets.map fun x => l'.getD x 0) m') :
    SCall R env g vs m Q := by
  intro n
  cases n with
  | zero => simp only [call]; exact Spec.fuel
  | succ n =>
    simp only [call]
    split
    · exact Spec.bad
    · refine Spec.bind ((h n).mono ?_)
      rintro ⟨fl, locals, m'⟩ hq
      refine Spec.ok ?_
      simp only [← getD_toArray] at hq
      exact hq

theorem SCall.mono {g : Fun} {vs : List Word} {Q Q' : List Word → Machine → Prop}
    (h : SCall R env g vs m Q) (hq : ∀ rs m', Q rs m' → Q' rs m') : SCall R env g vs m Q' :=
  fun n => (h n).mono fun r => hq r.1 r.2

/-! ## Statements -/

theorem execs_append (n : Nat) (env : Env) (a b : List Stmt) (l : Array Word) (m : Machine) :
    execs n env (a ++ b) l m =
      (do match ← execs n env a l m with
          | (.next, l', m') => execs (n - a.length) env b l' m'
          | r => pure r) := by
  induction n generalizing a l m with
  | zero => simp only [execs]; rfl
  | succ n ih =>
    cases a with
    | nil => simp only [List.nil_append, List.length_nil, Nat.sub_zero, execs]; rfl
    | cons x xs =>
      simp only [List.cons_append, List.length_cons, Nat.succ_sub_succ_eq_sub, execs]
      cases exec n env x l m with
      | error _ => rfl
      | ok r =>
        rcases r with ⟨fl, l', m'⟩
        cases fl with
        | next => exact ih xs l' m'
        | _ => rfl

/-- Sequence two verified blocks. Non-local control flow skips the second block. -/
theorem SExecs.sequence {xs ys : List Stmt} {P Q : Flow → List Word → Machine → Prop}
    (h : SExecs R env xs l m P)
    (next : ∀ fl l' t, P fl l' t → andThen R env ys Q fl l' t) :
    SExecs R env (xs ++ ys) l m Q := by
  intro n
  rw [execs_append]
  refine Spec.bind ((h n).mono ?_)
  rintro ⟨fl, vars, t⟩ hp
  have ht := next fl vars.toList t hp
  cases fl with
  | next => exact ht (n - xs.length)
  | _ => exact Spec.ok ht

/-- In an inlined block the suffix has the fuel left by the prefix. Only a normal
fall-through runs that suffix. -/
theorem SExecs.append {R : Array UInt8 → Prop} {env : Env} {a b : List Stmt}
    {l : List Word} {m : Machine} {Q : Flow → List Word → Machine → Prop}
    (h : SExecs R env a l m (andThen R env b Q)) :
    SExecs R env (a ++ b) l m Q :=
  h.sequence fun _ _ _ hp => hp

theorem SExecs.nil {Q : Flow → List Word → Machine → Prop} (h : Q .next l m) :
    SExecs R env [] l m Q := by
  intro n
  cases n with
  | zero => simp only [execs]; exact Spec.fuel
  | succ n => simp only [execs]; exact Spec.ok h

/-- The first statement, by what `exec` gives of it. -/
theorem SExecs.cons {s : Stmt} {ss : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (h : ∀ n, Spec R (exec n env s l.toArray m) fun r => andThen R env ss Q r.1 r.2.1.toList r.2.2) :
    SExecs R env (s :: ss) l m Q := by
  intro n
  cases n with
  | zero => simp only [execs]; exact Spec.fuel
  | succ n =>
    simp only [execs]
    refine Spec.bind ((h n).mono ?_)
    rintro ⟨fl, vars', m'⟩ hr
    cases fl with
    | next => exact hr n
    | brk => exact Spec.ok hr
    | cont => exact Spec.ok hr
    | leave => exact Spec.ok hr

/-- Variables set to an expression's values. -/
theorem SExecs.setOf {xs : List Nat} {e : Expr} {ss : List Stmt}
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ n, Spec R (eval n env e l.toArray m) fun r =>
      ∀ l', setList l xs r.1 = some l' → SExecs R env ss l' r.2 Q) :
    SExecs R env (.set xs e :: ss) l m Q := by
  refine SExecs.cons fun n => ?_
  cases n with
  | zero => simp only [exec]; exact Spec.fuel
  | succ n =>
    simp only [exec]
    refine Spec.bind ((h n).mono ?_)
    rintro ⟨vs, m'⟩ hs
    simp only [setVars_toArray]
    cases hv : setList l xs vs with
    | none => exact Spec.bad
    | some l' => exact Spec.ok (hs l' hv)

/-- One variable set to an expression's value, which gets a name. -/
theorem SExecs.set1 {x : Nat} {e : Expr} {ss : List Stmt}
    {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env e l m fun v m' => ∀ w, w = v → SExecs R env ss (l.set x w) m' Q) :
    SExecs R env (.set [x] e :: ss) l m Q := by
  refine SExecs.setOf fun n => (h n).mono ?_
  rintro ⟨vs, m'⟩ hq l' hv
  match vs, hq, hv with
  | [v], hq, hv =>
    simp only [setList, Option.some.injEq] at hv
    subst hv
    exact hq v rfl

/-- Variables set to a function's values. -/
theorem SExecs.setCall {xs : List Nat} {f : Nat} {g : Fun} {args : List Expr} {ss : List Stmt}
    {Q : Flow → List Word → Machine → Prop} (hg : env.self.funs f = some g)
    (h : SArgs R env args l m fun vs m' => SCall R env g vs m' fun rs m'' =>
      ∀ l', setList l xs rs = some l' → SExecs R env ss l' m'' Q) :
    SExecs R env (.set xs (.call f args) :: ss) l m Q :=
  SExecs.setOf (spec_call
    (Q := fun rs m' => ∀ l', setList l xs rs = some l' → SExecs R env ss l' m' Q) hg h)

/-- A statement that is an expression of no value. -/
theorem SExecs.exprOf {e : Expr} {ss : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (h : ∀ n, Spec R (eval n env e l.toArray m) fun r => SExecs R env ss l r.2 Q) :
    SExecs R env (.expr e :: ss) l m Q := by
  refine SExecs.cons fun n => ?_
  cases n with
  | zero => simp only [exec]; exact Spec.fuel
  | succ n =>
    simp only [exec]
    refine Spec.bind ((h n).mono ?_)
    rintro ⟨vs, m'⟩ hs
    exact Spec.ok hs

theorem SExecs.call0 {f : Nat} {g : Fun} {args : List Expr} {ss : List Stmt}
    {Q : Flow → List Word → Machine → Prop} (hg : env.self.funs f = some g)
    (h : SArgs R env args l m fun vs m' => SCall R env g vs m' fun _ m'' =>
      SExecs R env ss l m'' Q) :
    SExecs R env (.expr (.call f args) :: ss) l m Q :=
  SExecs.exprOf (spec_call (Q := fun _ m' => SExecs R env ss l m' Q) hg h)

theorem SExecs.sstore {e1 e2 : Expr} {ss : List Stmt} {ctx : Context}
    {Q : Flow → List Word → Machine → Prop} (hc : env.context = some ctx)
    (h : SEval1 R env e2 l m fun v m' => SEval1 R env e1 l m' fun k t =>
      SExecs R env ss l { t with journal := .store k v :: t.journal } Q) :
    SExecs R env (.expr (.op .sstore [e1, e2]) :: ss) l m Q :=
  SExecs.exprOf (spec_op (Q := fun _ m' => SExecs R env ss l m' Q)
    (SArgs.cons (SArgs.cons (SArgs.nil (h.mono fun v m' h1 =>
      h1.mono fun k t hq => by
        simp only [OpSpec, pureOp, memOp, hc, Option.map_some, contextual]
        exact Spec.ok hq)))))

theorem SExecs.log2 {offset size first second : Expr} {ss : List Stmt} {ctx : Context}
    {Q : Flow → List Word → Machine → Prop} (hc : env.context = some ctx)
    (h : SEval1 R env second l m fun b m₁ => SEval1 R env first l m₁ fun a m₂ =>
      SEval1 R env size l m₂ fun n m₃ => SEval1 R env offset l m₃ fun p t =>
      tooFar p n = false → SExecs R env ss l
        { t with journal := .emit [a, b] (readBytes t.memory p.toNat n.toNat).toArray :: t.journal } Q) :
    SExecs R env (.expr (.op .log2 [offset, size, first, second]) :: ss) l m Q :=
  SExecs.exprOf (spec_op (Q := fun _ m' => SExecs R env ss l m' Q)
    (SArgs.cons (SArgs.cons (SArgs.cons (SArgs.cons (SArgs.nil
      (h.mono fun b m₁ h₁ => h₁.mono fun a m₂ h₂ => h₂.mono fun n m₃ h₃ =>
        h₃.mono fun p t hq => by
          simp only [OpSpec, pureOp, memOp, hc, Option.map_some, contextual]
          exact Spec.far hq)))))))

theorem SExecs.mstore {e1 e2 : Expr} {ss : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env e2 l m fun v m' => SEval1 R env e1 l m' fun p m'' =>
      tooFar p 32 = false → SExecs R env ss l (m''.store p v) Q) :
    SExecs R env (.expr (.op .mstore [e1, e2]) :: ss) l m Q :=
  SExecs.exprOf (spec_op (Q := fun _ m' => SExecs R env ss l m' Q) (SArgs.cons (SArgs.cons (SArgs.nil (h.mono fun v m' h1 =>
    h1.mono fun p m'' hq => by simp only [OpSpec, pureOp, memOp]; exact Spec.far hq)))))

theorem SExecs.mstore8 {e1 e2 : Expr} {ss : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env e2 l m fun v m' => SEval1 R env e1 l m' fun p m'' =>
      tooFar p 1 = false → SExecs R env ss l (m''.write p.toNat [UInt8.ofNat v.toNat]) Q) :
    SExecs R env (.expr (.op .mstore8 [e1, e2]) :: ss) l m Q :=
  SExecs.exprOf (spec_op (Q := fun _ m' => SExecs R env ss l m' Q) (SArgs.cons (SArgs.cons (SArgs.nil (h.mono fun v m' h1 =>
    h1.mono fun p m'' hq => by simp only [OpSpec, pureOp, memOp]; exact Spec.far hq)))))

theorem SExecs.mcopy {e1 e2 e3 : Expr} {ss : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env e3 l m fun n m' => SEval1 R env e2 l m' fun s m'' =>
      SEval1 R env e1 l m'' fun d m3 => tooFar d n = false → tooFar s n = false →
        SExecs R env ss l (m3.write d.toNat (readBytes m3.memory s.toNat n.toNat)) Q) :
    SExecs R env (.expr (.op .mcopy [e1, e2, e3]) :: ss) l m Q :=
  SExecs.exprOf (spec_op (Q := fun _ m' => SExecs R env ss l m' Q) (SArgs.cons (SArgs.cons (SArgs.cons (SArgs.nil (h.mono fun n m' h1 =>
    h1.mono fun s m'' h2 => h2.mono fun d m3 hq => by
      simp only [OpSpec, pureOp, memOp]
      refine Spec.far fun hc => ?_
      simp only [Bool.or_eq_false_iff] at hc
      exact hq hc.1 hc.2))))))

theorem SExecs.calldatacopy {e1 e2 e3 : Expr} {ss : List Stmt}
    {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env e3 l m fun n m' => SEval1 R env e2 l m' fun s m'' =>
      SEval1 R env e1 l m'' fun d m3 => tooFar d n = false →
        SExecs R env ss l (m3.write d.toNat (readBytes env.calldata s.toNat n.toNat)) Q) :
    SExecs R env (.expr (.op .calldatacopy [e1, e2, e3]) :: ss) l m Q :=
  SExecs.exprOf (spec_op (Q := fun _ m' => SExecs R env ss l m' Q) (SArgs.cons (SArgs.cons (SArgs.cons (SArgs.nil (h.mono fun n m' h1 =>
    h1.mono fun s m'' h2 => h2.mono fun d m3 hq => by
      simp only [OpSpec, pureOp, memOp]; exact Spec.far hq))))))

theorem SExecs.returndatacopy {e1 e2 e3 : Expr} {ss : List Stmt}
    {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env e3 l m fun n m' => SEval1 R env e2 l m' fun s m'' =>
      SEval1 R env e1 l m'' fun d m3 => tooFar d n = false →
        s.toNat + n.toNat ≤ m3.returndata.size →
        SExecs R env ss l (m3.write d.toNat (readBytes m3.returndata s.toNat n.toNat)) Q) :
    SExecs R env (.expr (.op .returndatacopy [e1, e2, e3]) :: ss) l m Q :=
  SExecs.exprOf (spec_op (Q := fun _ m' => SExecs R env ss l m' Q) (SArgs.cons (SArgs.cons (SArgs.cons (SArgs.nil (h.mono fun n m' h1 =>
    h1.mono fun s m'' h2 => h2.mono fun d m3 hq => by
      simp only [OpSpec, pureOp, memOp]
      refine Spec.far fun hc => ?_
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hc
      exact hq hc.1 hc.2))))))

theorem SExecs.pop {e : Expr} {ss : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env e l m fun _ m' => SExecs R env ss l m' Q) :
    SExecs R env (.expr (.op .pop [e]) :: ss) l m Q :=
  SExecs.exprOf (spec_op (Q := fun _ m' => SExecs R env ss l m' Q) (SArgs.cons (SArgs.nil (h.mono fun _ m' hq => by
    simp only [OpSpec, pureOp, memOp]; exact Spec.ok hq))))

/-- A revert: nothing is asked after it. -/
theorem SExecs.revert {e1 e2 : Expr} {ss : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env e2 l m fun _ m' => SEval1 R env e1 l m' fun _ _ => True) :
    SExecs R env (.expr (.op .revert [e1, e2]) :: ss) l m Q :=
  SExecs.exprOf (spec_op (Q := fun _ m' => SExecs R env ss l m' Q) (SArgs.cons (SArgs.cons (SArgs.nil (h.mono fun n m' h1 =>
    h1.mono fun p m'' _ => by
      simp only [OpSpec, pureOp, memOp]
      split
      · exact Spec.reverted
      · exact Spec.reverted)))))

/-- A return: of the data returned. -/
theorem SExecs.ret {e1 e2 : Expr} {ss : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env e2 l m fun n m' => SEval1 R env e1 l m' fun p m'' =>
      tooFar p n = false → R (readBytes m''.memory p.toNat n.toNat).toArray) :
    SExecs R env (.expr (.op .ret [e1, e2]) :: ss) l m Q :=
  SExecs.exprOf (spec_op (Q := fun _ m' => SExecs R env ss l m' Q) (SArgs.cons (SArgs.cons (SArgs.nil (h.mono fun n m' h1 =>
    h1.mono fun p m'' hq => by
      simp only [OpSpec, pureOp, memOp]
      split
      · exact Spec.reverted
      · rename_i hc
        exact Spec.finish (hq (by simpa using hc)))))))

theorem SExecs.ite {c : Expr} {yes no ss : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env c l m fun v m' =>
      (v ≠ 0 → SExecs R env yes l m' (andThen R env ss Q)) ∧
      (v = 0 → SExecs R env no l m' (andThen R env ss Q))) :
    SExecs R env (.ite c yes no :: ss) l m Q := by
  refine SExecs.cons fun n => ?_
  cases n with
  | zero => simp only [exec]; exact Spec.fuel
  | succ n =>
    simp only [exec]
    refine Spec.bind ((h n).mono ?_)
    rintro ⟨vs, m'⟩ hs
    split
    · rename_i v m'' heq
      cases heq
      by_cases hv : v = 0
      · simp only [hv, ite_true]; exact hs.2 hv n
      · simp only [hv, ite_false]; exact hs.1 hv n
    · exact Spec.bad

theorem SExecs.brk {ss : List Stmt} {Q : Flow → List Word → Machine → Prop} (h : Q .brk l m) :
    SExecs R env (.brk :: ss) l m Q := by
  refine SExecs.cons fun n => ?_
  cases n with
  | zero => simp only [exec]; exact Spec.fuel
  | succ n => simp only [exec]; exact Spec.ok h

theorem SExecs.cont {ss : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (h : Q .cont l m) : SExecs R env (.cont :: ss) l m Q := by
  refine SExecs.cons fun n => ?_
  cases n with
  | zero => simp only [exec]; exact Spec.fuel
  | succ n => simp only [exec]; exact Spec.ok h

theorem SExecs.leave {ss : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (h : Q .leave l m) : SExecs R env (.leave :: ss) l m Q := by
  refine SExecs.cons fun n => ?_
  cases n with
  | zero => simp only [exec]; exact Spec.fuel
  | succ n => simp only [exec]; exact Spec.ok h

theorem SExecs.loop {c : Expr} {post body ss : List Stmt}
    {Q : Flow → List Word → Machine → Prop}
    (h : STurns R env c post body l m (andThen R env ss Q)) :
    SExecs R env (.loop c post body :: ss) l m Q := by
  refine SExecs.cons fun n => ?_
  cases n with
  | zero => simp only [exec]; exact Spec.fuel
  | succ n => simp only [exec]; exact h n

/-- A loop, by what its turns keep (`I`): while the condition holds a turn keeps it, and the
loop's end (the condition failing, a `break`, a `leave`) gives what is asked. -/
theorem STurns.inv {c : Expr} {post body : List Stmt} {Q : Flow → List Word → Machine → Prop}
    (I : List Word → Machine → Prop) (h0 : I l m)
    (step : ∀ l m, I l m → SEval1 R env c l m fun v m' =>
      (v = 0 → Q .next l m') ∧ (v ≠ 0 → SExecs R env body l m' (turnEnd R env post I Q))) :
    STurns R env c post body l m Q := by
  intro n
  induction n generalizing l m with
  | zero => simp only [turns]; exact Spec.fuel
  | succ n ih =>
    simp only [turns]
    refine Spec.bind ((step l m h0 n).mono ?_)
    rintro ⟨vs, m'⟩ hs
    split
    · rename_i v m'' heq
      cases heq
      by_cases hv : v = 0
      · simp only [hv, ite_true]; exact Spec.ok (hs.1 hv)
      · simp only [hv, ite_false]
        refine Spec.bind ((hs.2 hv n).mono ?_)
        rintro ⟨fl, vars', m3⟩ hb
        cases fl with
        | brk => exact Spec.ok hb
        | leave => exact Spec.ok hb
        | next =>
          refine Spec.bind ((hb n).mono ?_)
          rintro ⟨fl', vars'', m4⟩ hp
          cases fl' with
          | next => exact ih (hp rfl)
          | brk => exact Spec.bad
          | cont => exact Spec.bad
          | leave => exact Spec.bad
        | cont =>
          refine Spec.bind ((hb n).mono ?_)
          rintro ⟨fl', vars'', m4⟩ hp
          cases fl' with
          | next => exact ih (hp rfl)
          | brk => exact Spec.bad
          | cont => exact Spec.bad
          | leave => exact Spec.bad
    · exact Spec.bad

/-- A call of a contract that returns: what its code's run asks of the data returned. Code that
runs to its end returns nothing. -/
theorem run_returned {world : Word → Option Contract} {c : Contract} {data : Array UInt8}
    {P : Array UInt8 → Prop}
    (h : SExecs P { calldata := data, callvalue := 0, self := c, world := world } c.main
      (List.replicate c.vars 0) { memory := #[], returndata := #[] } fun _ _ _ => P #[])
    {n : Nat} {out : Array UInt8} (hr : run n world c data = .returned out) : P out := by
  cases n with
  | zero => simp only [run] at hr; cases hr
  | succ n =>
    simp only [run] at hr
    split at hr
    · rename_i r hok
      cases hr
      exact (h n).1 r hok
    · rename_i e herr
      subst hr
      exact (h n).2.1 out herr

/-- The same return-data postcondition applies to the stateful entry point.
The journal is checked separately. -/
theorem runTransaction_committed {world : Word → Option Contract} {c : Contract}
    {data : Array UInt8} {value : Word} {ctx : Context} {P : Array UInt8 → Prop}
    (h : SExecs P ⟨data, value, c, world, some ctx⟩ c.main
      (List.replicate c.vars 0) { memory := #[], returndata := #[] } fun _ _ _ => P #[])
    {n : Nat} {out : Array UInt8} {j : List Effect}
    (hr : runTransaction n world c data value ctx = .committed out j) : P out := by
  simp only [runTransaction] at hr
  split at hr
  · rename_i hok
    cases hr
    exact (h n).1 _ hok
  · rename_i herr
    subst hr
    exact (h n).2.2 out j herr

/-! ## Reading code -/

theorem bool_ne_zero {b : Bool} : bool b ≠ 0 ↔ b = true := by cases b <;> decide
theorem bool_eq_zero {b : Bool} : bool b = 0 ↔ b = false := by cases b <;> decide

@[simp] theorem andThen_next {ss : List Stmt} {Q : Flow → List Word → Machine → Prop} :
    andThen R env ss Q .next l m = SExecs R env ss l m Q := rfl
@[simp] theorem andThen_brk {ss : List Stmt} {Q : Flow → List Word → Machine → Prop} :
    andThen R env ss Q .brk l m = Q .brk l m := rfl
@[simp] theorem andThen_cont {ss : List Stmt} {Q : Flow → List Word → Machine → Prop} :
    andThen R env ss Q .cont l m = Q .cont l m := rfl
@[simp] theorem andThen_leave {ss : List Stmt} {Q : Flow → List Word → Machine → Prop} :
    andThen R env ss Q .leave l m = Q .leave l m := rfl
@[simp] theorem turnEnd_brk {post : List Stmt} {I : List Word → Machine → Prop}
    {Q : Flow → List Word → Machine → Prop} : turnEnd R env post I Q .brk l m = Q .next l m := rfl
@[simp] theorem turnEnd_leave {post : List Stmt} {I : List Word → Machine → Prop}
    {Q : Flow → List Word → Machine → Prop} :
    turnEnd R env post I Q .leave l m = Q .leave l m := rfl
@[simp] theorem turnEnd_next {post : List Stmt} {I : List Word → Machine → Prop}
    {Q : Flow → List Word → Machine → Prop} : turnEnd R env post I Q .next l m =
      SExecs R env post l m fun fl l' m' => fl = .next → I l' m' := rfl
@[simp] theorem turnEnd_cont {post : List Stmt} {I : List Word → Machine → Prop}
    {Q : Flow → List Word → Machine → Prop} : turnEnd R env post I Q .cont l m =
      SExecs R env post l m fun fl l' m' => fl = .next → I l' m' := rfl
@[simp] theorem one_one {Q : Word → Machine → Prop} {v : Word} : one Q [v] m = Q v m := rfl

/-- A block's end: what comes after it. -/
macro "yul_end" : tactic => `(tactic| simp only [andThen_next, andThen_brk, andThen_cont,
  andThen_leave, turnEnd_brk, turnEnd_leave, turnEnd_next, turnEnd_cont, one_one])

/-- The variables read and set, computed. -/
macro "yul_vars" : tactic => `(tactic| simp only [List.getD_cons_succ, List.getD_cons_zero,
  List.set_cons_succ, List.set_cons_zero, List.map_cons, List.map_nil] at *)

/-- One rule, where there is no choice and no call of a function. -/
macro "yul_step" : tactic => `(tactic| first
  | refine SEval1.lit ?_ | refine SEval1.var ?_ | refine SEval1.imm ?_
  | refine SEval1.shlLit (by decide) ?_ | refine SEval1.shrLit (by decide) ?_
  | refine SEval1.modLit (by decide) ?_ | refine SEval1.divLit (by decide) ?_
  | refine SEval1.mulmodLit (by decide) (by decide) (by decide) ?_
  | refine SEval1.pure2 (fun _ _ => rfl) ?_ | refine SEval1.pure1 (fun _ => rfl) ?_
  | refine SEval1.pure3 (fun _ _ _ => rfl) ?_
  | refine SEval1.mload ?_ | refine SEval1.keccak256 ?_ | refine SEval1.calldataload ?_
  | refine SEval1.calldatasize ?_ | refine SEval1.returndatasize ?_ | refine SEval1.callvalue ?_
  | refine SEval1.gas ?_ | refine SEval1.staticcall ?_
  | refine SArgs.nil ?_ | refine SArgs.cons ?_
  | refine SExecs.set1 ?_
  | refine SExecs.mstore ?_ | refine SExecs.mstore8 ?_ | refine SExecs.mcopy ?_
  | refine SExecs.calldatacopy ?_ | refine SExecs.returndatacopy ?_ | refine SExecs.pop ?_
  | refine SExecs.revert ?_ | refine SExecs.ret ?_ | refine SExecs.ite ?_
  | (refine SExecs.nil ?_; try yul_end) | (refine SExecs.leave ?_; try yul_end)
  | (refine SExecs.brk ?_; try yul_end) | (refine SExecs.cont ?_; try yul_end)
  | exact trivial
  | refine And.intro (fun _ => ?_) (fun _ => ?_)
  | intro (_ : tooFar _ _ = false)
  | intro _ (_ : _ = _)
  | rw [andThen_next])

/-- Code that calls no function. -/
macro "yul_run" : tactic => `(tactic| repeat' yul_step)

/-- Code whose calls of functions are of the contract's (`h`): up to each call's values. -/
macro "yul_run" " using " h:ident : tactic => `(tactic| repeat' (first
  | yul_step
  | refine SEval1.call (congrFun $h _) ?_
  | refine SExecs.setCall (congrFun $h _) ?_
  | refine SExecs.call0 (congrFun $h _) ?_))

end ZkLeanVM.Evm
