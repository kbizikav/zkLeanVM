module

public import ZkLeanVM.Terminal.Keccak

@[expose] public section

/-!
# Yul, as the Solidity compiler writes the terminal verifier

The terminal verifier's contracts are verified as the optimized Yul the Solidity compiler makes
of them (`solc --ir-optimized`, by `tools/gen_yul.py`): their functions, their memory, their
calls of one another. This is the model of what that code does, and it is assumed: nothing here
is proved of the compiler's assembly or of a chain's execution of it.

The part of Yul and of the EVM the contracts use, and no more: words of 256 bits, a memory of
bytes, the call's data, static calls of contracts whose code is known, and Keccak-256. A
variable is a number, its place among its function's (the generator gives every declaration
its own, so a block's scope is not modelled); a function's arguments are evaluated from the
last to the first. Fuel bounds the depth and the number of loop iterations. Memory past
`2^32` bytes fails. Gas consumption is outside the model.

`runTransaction` also records storage accesses, logs and calls. A successful transaction
exports this journal in reverse order. A revert exports only its data. The caller supplies
the initial state, a fixed value for GAS and the outcomes of non-static calls. This is a
single account's execution, with no callbacks into it. Static calls still run the known code.
-/

namespace ZkLeanVM.Evm

open ZkLeanVM.Terminal

abbrev Word := BitVec 256

/-- The instructions the contracts use. -/
inductive Op where
  | add | sub | mul | div | mod | addmod | mulmod
  | lt | gt | slt | sgt | eq | iszero
  | and | or | xor | not | shl | shr
  | mload | mstore | mstore8 | mcopy | keccak256
  | calldataload | calldatasize | calldatacopy
  | returndatasize | returndatacopy
  | callvalue | gas | staticcall | pop | ret | revert
  | caller | address | chainid | timestamp | extcodesize | sload | sstore | call
  | log0 | log1 | log2 | log3 | log4

inductive Expr where
  | lit (n : Nat)
  | var (x : Nat)
  /-- A value the constructor fixed in the code (`loadimmutable`). -/
  | imm (k : Nat)
  | op (o : Op) (args : List Expr)
  | call (f : Nat) (args : List Expr)

inductive Stmt where
  /-- A declaration or an assignment: of as many variables as the expression gives values. -/
  | set (xs : List Nat) (e : Expr)
  | expr (e : Expr)
  /-- `if`, with what is done otherwise: a `switch` is a chain of these on a variable. -/
  | ite (c : Expr) (yes no : List Stmt)
  /-- A loop, its initialization before it. -/
  | loop (c : Expr) (post body : List Stmt)
  | brk | cont | leave

/-- A function: its parameters are its first variables. -/
structure Fun where
  params : Nat
  rets : List Nat
  vars : Nat
  body : List Stmt

/-- A contract's code as deployed: what a call runs, its functions, the values its constructor
fixed. -/
structure Contract where
  vars : Nat
  main : List Stmt
  funs : Nat → Option Fun
  imm : Nat → Word

structure Request where
  target : Word
  value : Word
  data : Array UInt8
  deriving DecidableEq

structure Response where
  success : Bool
  data : Array UInt8
  deriving DecidableEq

inductive Effect where
  | read (key value : Word)
  | store (key value : Word)
  | emit (topics : List Word) (data : Array UInt8)
  | invoke (isStatic : Bool) (request : Request) (response : Response)
  deriving DecidableEq

/-- Calls to other accounts give only a status and return data here.
Reentrant changes to this account require an explicit nested execution. -/
structure Context where
  account : Word
  sender : Word
  chainId : Word
  time : Word
  gas : Word
  codeSize : Word → Option Word
  storage : Word → Option Word
  invoke : List Effect → Request → Option Response

/-- Newest first. An earlier write overrides the initial storage even when it clears the slot. -/
def load (initial : Word → Option Word) (key : Word) : List Effect → Option Word
  | [] => initial key
  | .store slot v :: rest => if slot = key then some v else load initial key rest
  | _ :: rest => load initial key rest

structure Machine where
  memory : Array UInt8
  returndata : Array UInt8
  journal : List Effect := []

/-- How a call ends, when it does not go on. -/
inductive Halt where
  | returned (data : Array UInt8)
  | committed (data : Array UInt8) (journal : List Effect)
  | reverted (data : Array UInt8)
  | fuel
  /-- Ill-formed code, an unknown storage slot or an unavailable external response. -/
  | bad

inductive Flow where
  | next | brk | cont | leave

/-! ## The memory -/

def maxMemory : Nat := 2 ^ 32

/-- Bytes read: zeros past the end. -/
def readBytes (a : Array UInt8) (p n : Nat) : List UInt8 :=
  (List.range n).map fun i => a.getD (p + i) 0

/-- Bytes written, the memory grown with zeros to hold them. -/
def writeBytes (a : Array UInt8) (p : Nat) (bs : List UInt8) : Array UInt8 :=
  let a := if a.size < p + bs.length then a ++ Array.replicate (p + bs.length - a.size) 0 else a
  (bs.zipIdx).foldl (fun a (b, i) => a.setIfInBounds (p + i) b) a

def wordOfBytes (bs : List UInt8) : Word :=
  BitVec.ofNat 256 (bs.foldl (fun acc b => 256 * acc + b.toNat) 0)

def bytesOfWord (w : Word) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat (w.toNat >>> (8 * (31 - i)))

def bool (b : Bool) : Word := if b then 1 else 0

/-- An instruction that reads no memory and ends nothing. -/
def pureOp : Op → List Word → Option Word
  | .add, [a, b] => some (a + b)
  | .sub, [a, b] => some (a - b)
  | .mul, [a, b] => some (a * b)
  | .div, [a, b] => some (if b = 0 then 0 else a / b)
  | .mod, [a, b] => some (if b = 0 then 0 else a % b)
  | .addmod, [a, b, n] => some (if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat + b.toNat) % n.toNat))
  | .mulmod, [a, b, n] => some (if n = 0 then 0 else BitVec.ofNat 256 (a.toNat * b.toNat % n.toNat))
  | .lt, [a, b] => some (bool (a < b))
  | .gt, [a, b] => some (bool (b < a))
  | .slt, [a, b] => some (bool (a.slt b))
  | .sgt, [a, b] => some (bool (b.slt a))
  | .eq, [a, b] => some (bool (a = b))
  | .iszero, [a] => some (bool (a = 0))
  | .and, [a, b] => some (a &&& b)
  | .or, [a, b] => some (a ||| b)
  | .xor, [a, b] => some (a ^^^ b)
  | .not, [a] => some (~~~ a)
  | .shl, [s, a] => some (a <<< s.toNat)
  | .shr, [s, a] => some (a >>> s.toNat)
  | _, _ => none

/-- What is run where: the call's data and value, the contract, and the code at each address. -/
structure Env where
  calldata : Array UInt8
  callvalue : Word
  self : Contract
  world : Word → Option Contract
  context : Option Context := none

def Env.gas (env : Env) : Word := (env.context.map Context.gas).getD 0

def tooFar (p n : Word) : Bool := maxMemory < p.toNat + n.toNat

/-- The machine after a call of another contract: what it returned, and as much of it as was
asked for in the memory. -/
def called (m : Machine) (outAt outSize : Word) (out : Array UInt8) : Machine :=
  { m with memory := writeBytes m.memory outAt.toNat (out.toList.take outSize.toNat), returndata := out }

def finish (env : Env) (m : Machine) (out : Array UInt8) : Halt :=
  match env.context with
  | none => .returned out
  | some _ => .committed out m.journal

def staticResult (env : Env) (m : Machine) (target inAt inSize outAt outSize : Word)
    (ok : Bool) (out : Array UInt8) : Machine :=
  let next := called m outAt outSize out
  match env.context with
  | none => next
  | some _ =>
    let req := Request.mk target 0 (readBytes m.memory inAt.toNat inSize.toNat).toArray
    { next with journal := .invoke true req ⟨ok, out⟩ :: m.journal }

def logTopics : Op → Option Nat
  | .log0 => some 0
  | .log1 => some 1
  | .log2 => some 2
  | .log3 => some 3
  | .log4 => some 4
  | _ => none

/-- An unsupported call has no simulated result, so it cannot pass as a regular revert. -/
def contextual (ctx : Context) (m : Machine) : Op → List Word → Except Halt (List Word × Machine)
  | .caller, [] => .ok ([ctx.sender], m)
  | .address, [] => .ok ([ctx.account], m)
  | .chainid, [] => .ok ([ctx.chainId], m)
  | .timestamp, [] => .ok ([ctx.time], m)
  | .extcodesize, [a] => do
    let some n := ctx.codeSize a | throw .bad
    return ([n], m)
  | .sload, [k] => do
    let some v := load ctx.storage k m.journal | throw .bad
    return ([v], { m with journal := .read k v :: m.journal })
  | .sstore, [k, v] => .ok ([], { m with journal := .store k v :: m.journal })
  | .call, [_, target, value, p, n, dest, size] => do
    if tooFar p n || tooFar dest size then throw (.reverted #[])
    let req := Request.mk target value (readBytes m.memory p.toNat n.toNat).toArray
    let some reply := ctx.invoke m.journal req | throw .bad
    let next := called m dest size reply.data
    return ([bool reply.success], { next with journal := .invoke false req reply :: m.journal })
  | op, p :: n :: topics =>
    if logTopics op != some topics.length then .error .bad
    else if tooFar p n then .error (.reverted #[])
    else
      let event := Effect.emit topics (readBytes m.memory p.toNat n.toNat).toArray
      .ok ([], { m with journal := event :: m.journal })
  | _, _ => .error .bad

/-- An instruction on the memory or the call's data. `none`: it is not one of these. -/
def memOp (env : Env) (m : Machine) : Op → List Word → Option (Except Halt (List Word × Machine))
  | .mload, [p] => some <|
    if tooFar p 32 then .error (.reverted #[])
    else .ok ([wordOfBytes (readBytes m.memory p.toNat 32)], m)
  | .mstore, [p, v] => some <|
    if tooFar p 32 then .error (.reverted #[])
    else .ok ([], { m with memory := writeBytes m.memory p.toNat (bytesOfWord v) })
  | .mstore8, [p, v] => some <|
    if tooFar p 1 then .error (.reverted #[])
    else .ok ([], { m with memory := writeBytes m.memory p.toNat [UInt8.ofNat v.toNat] })
  | .mcopy, [d, s, n] => some <|
    if tooFar d n || tooFar s n then .error (.reverted #[])
    else .ok ([], { m with memory := writeBytes m.memory d.toNat (readBytes m.memory s.toNat n.toNat) })
  | .keccak256, [p, n] => some <|
    if tooFar p n then .error (.reverted #[])
    else .ok ([wordOfBytes (keccak256 (readBytes m.memory p.toNat n.toNat))], m)
  | .calldataload, [i] => some (.ok ([wordOfBytes (readBytes env.calldata i.toNat 32)], m))
  | .calldatasize, [] => some (.ok ([BitVec.ofNat 256 env.calldata.size], m))
  | .calldatacopy, [d, s, n] => some <|
    if tooFar d n then .error (.reverted #[])
    else .ok ([], { m with memory := writeBytes m.memory d.toNat (readBytes env.calldata s.toNat n.toNat) })
  | .returndatasize, [] => some (.ok ([BitVec.ofNat 256 m.returndata.size], m))
  | .returndatacopy, [d, s, n] => some <|
    if tooFar d n || m.returndata.size < s.toNat + n.toNat then .error (.reverted #[])
    else .ok ([], { m with memory := writeBytes m.memory d.toNat (readBytes m.returndata s.toNat n.toNat) })
  | .callvalue, [] => some (.ok ([env.callvalue], m))
  | .gas, [] => some (.ok ([env.gas], m))
  | .pop, [_] => some (.ok ([], m))
  | .ret, [p, n] => some <|
    if tooFar p n then .error (.reverted #[])
    else .error (finish env m (readBytes m.memory p.toNat n.toNat).toArray)
  | .revert, [p, n] => some <|
    if tooFar p n then .error (.reverted #[])
    else .error (.reverted (readBytes m.memory p.toNat n.toNat).toArray)
  | .staticcall, _ => none
  | op, args => env.context.map fun ctx => contextual ctx m op args

def setVars (vars : Array Word) : List Nat → List Word → Option (Array Word)
  | [], [] => some vars
  | x :: xs, v :: vs => setVars (vars.setIfInBounds x v) xs vs
  | _, _ => none

mutual

/-- An expression's values (none, one, or a function's several), from the last argument to the
first. -/
def eval : Nat → Env → Expr → Array Word → Machine → Except Halt (List Word × Machine)
  | 0, _, _, _, _ => .error .fuel
  | _ + 1, _, .lit n, _, m => .ok ([BitVec.ofNat 256 n], m)
  | _ + 1, _, .var x, vars, m => .ok ([vars.getD x 0], m)
  | _ + 1, env, .imm k, _, m => .ok ([env.self.imm k], m)
  | fuel + 1, env, .op o args, vars, m => do
    let (vs, m) ← evalArgs fuel env args vars m
    match pureOp o vs with
    | some v => .ok ([v], m)
    | none =>
      match memOp env m o vs with
      | some r => r
      | none =>
        match o, vs with
        | .staticcall, [_, address, inAt, inSize, outAt, outSize] =>
          if tooFar inAt inSize || tooFar outAt outSize then .error (.reverted #[]) else
          -- (an address with no code: the call succeeds and returns nothing)
          match env.world address with
          | none => .ok ([1], staticResult env m address inAt inSize outAt outSize true #[])
          | some callee =>
            match run fuel env.world callee (readBytes m.memory inAt.toNat inSize.toNat).toArray with
            | .returned out => .ok ([1], staticResult env m address inAt inSize outAt outSize true out)
            | .reverted out => .ok ([0], staticResult env m address inAt inSize outAt outSize false out)
            | .committed .. => .error .bad
            | h => .error h
        | _, _ => .error .bad
  | fuel + 1, env, .call f args, vars, m => do
    let (vs, m) ← evalArgs fuel env args vars m
    match env.self.funs f with
    | none => .error .bad
    | some g => call fuel env g vs m

/-- A function on its arguments: its values. -/
def call : Nat → Env → Fun → List Word → Machine → Except Halt (List Word × Machine)
  | 0, _, _, _, _ => .error .fuel
  | fuel + 1, env, g, vs, m =>
    if vs.length ≠ g.params then .error .bad else do
    let (_, locals, m) ← execs fuel env g.body (vs ++ List.replicate (g.vars - g.params) 0).toArray m
    .ok (g.rets.map fun x => locals.getD x 0, m)

/-- Arguments, the last evaluated first; each gives one value. -/
def evalArgs : Nat → Env → List Expr → Array Word → Machine → Except Halt (List Word × Machine)
  | 0, _, _, _, _ => .error .fuel
  | _ + 1, _, [], _, m => .ok ([], m)
  | fuel + 1, env, e :: es, vars, m => do
    let (vs, m) ← evalArgs fuel env es vars m
    match ← eval fuel env e vars m with
    | ([v], m) => .ok (v :: vs, m)
    | _ => .error .bad

def exec : Nat → Env → Stmt → Array Word → Machine → Except Halt (Flow × Array Word × Machine)
  | 0, _, _, _, _ => .error .fuel
  | fuel + 1, env, .set xs e, vars, m => do
    let (vs, m) ← eval fuel env e vars m
    match setVars vars xs vs with
    | some vars => .ok (.next, vars, m)
    | none => .error .bad
  | fuel + 1, env, .expr e, vars, m => do
    let (_, m) ← eval fuel env e vars m
    .ok (.next, vars, m)
  | fuel + 1, env, .ite c yes no, vars, m => do
    match ← eval fuel env c vars m with
    | ([v], m) => if v = 0 then execs fuel env no vars m else execs fuel env yes vars m
    | _ => .error .bad
  | fuel + 1, env, .loop c post body, vars, m => turns fuel env c post body vars m
  | _ + 1, _, .brk, vars, m => .ok (.brk, vars, m)
  | _ + 1, _, .cont, vars, m => .ok (.cont, vars, m)
  | _ + 1, _, .leave, vars, m => .ok (.leave, vars, m)

/-- Statements, until one does not go on to the next. -/
def execs : Nat → Env → List Stmt → Array Word → Machine → Except Halt (Flow × Array Word × Machine)
  | 0, _, _, _, _ => .error .fuel
  | _ + 1, _, [], vars, m => .ok (.next, vars, m)
  | fuel + 1, env, s :: ss, vars, m => do
    match ← exec fuel env s vars m with
    | (.next, vars, m) => execs fuel env ss vars m
    | r => .ok r

/-- A loop's turns. -/
def turns : Nat → Env → Expr → List Stmt → List Stmt → Array Word → Machine →
    Except Halt (Flow × Array Word × Machine)
  | 0, _, _, _, _, _, _ => .error .fuel
  | fuel + 1, env, c, post, body, vars, m => do
    match ← eval fuel env c vars m with
    | ([v], m) =>
      if v = 0 then .ok (.next, vars, m) else
      match ← execs fuel env body vars m with
      | (.brk, vars, m) => .ok (.next, vars, m)
      | (.leave, vars, m) => .ok (.leave, vars, m)
      | (_, vars, m) =>
        match ← execs fuel env post vars m with
        | (.next, vars, m) => turns fuel env c post body vars m
        | _ => .error .bad
    | _ => .error .bad

/-- A call of a contract: how it ends. Code that runs to its end returns nothing. -/
def run : Nat → (Word → Option Contract) → Contract → Array UInt8 → Halt
  | 0, _, _, _ => .fuel
  | fuel + 1, world, c, data =>
    match execs fuel { calldata := data, callvalue := 0, self := c, world := world } c.main
      (Array.replicate c.vars 0) { memory := #[], returndata := #[] } with
    | .ok _ => .returned #[]
    | .error h => h

end

/-- Only a successful top-level return exports writes, logs and calls. -/
def runTransaction (fuel : Nat) (world : Word → Option Contract) (c : Contract)
    (data : Array UInt8) (value : Word) (ctx : Context) : Halt :=
  let env := Env.mk data value c world (some ctx)
  match execs fuel env c.main (Array.replicate c.vars 0) { memory := #[], returndata := #[] } with
  | .ok (_, _, m) => .committed #[] m.journal
  | .error h => h

end ZkLeanVM.Evm
