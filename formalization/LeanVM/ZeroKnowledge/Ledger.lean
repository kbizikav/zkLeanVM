module

public import LeanVM.ZeroKnowledge.Piop
public import LeanVM.ZeroKnowledge.Replay
public import LeanVM.Fs.CodeZk

@[expose] public section

/-!
# Replay the existing masked execution verifier on independent public coins

`zkArgumentP` is the verifier tree used by the soundness proof. Feed it the
field messages in order, expanding sumcheck constants from public data. A
sample consumes an independent rate block here, without hashing the transcript.
-/

namespace LeanVM.ZeroKnowledge.Piop

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs

structure Instance where
  bytecode : List F
  publicInput : Vec 8 F
  logMemory : ℕ
  heights : Vec tables.length ℕ

def Instance.withHeights (p : Instance) := List.zip tables (List.ofFn p.heights)
def Instance.logBytecode (p : Instance) := Nat.log2 p.bytecode.length - 4
def Instance.shape (p : Instance) := Piop.shape p.logMemory p.logBytecode p.withHeights
def Instance.padCells (p : Instance) := zkPadCells p.logMemory p.logBytecode p.withHeights

structure Layer (n : ℕ) where
  alpha : EF
  eps : EF
  point : Vec n EF
  beta : EF

/-- Remaining public challenges, apart from the line challenges in the tape. -/
structure Draws (s : Shape) where
  gamma : EF
  beta : Vec 4 EF
  top : Vec 5 EF
  layer : ∀ i : Fin s.layers, Layer (5 + i.val)
  alpha : EF
  eps : EF
  point : Vec s.height EF
  memory : Vec 3 EF
  eta : EF

variable {s : Shape}

/-- The prover and the ledger use the same public sumcheck multipliers. -/
def withDraws (d : Draws s) (v : Input s) : Input s :=
  { v with air := { v.air with eps := d.eps }
           layer := fun i => ({ (v.layer i).1 with eps := (d.layer i).eps }, (v.layer i).2) }

inductive Event
  | send (xs : List EF)
  | sample (block : List F)

/-- The unused coordinates of a partial rate block are discarded by `sampleEFsP`. -/
def draw (xs : List EF) : List Event :=
  (chunks8 (xs.flatMap EF.toList)).map fun chunk => .sample (pad8 chunk)

def line {n d : ℕ} (t : EF) (m : Line.Coins n d EF) : List Event :=
  [.send (List.ofFn m.2)] ++ draw [t] ++ [.send (List.ofFn m.1)]

def batch {n d : ℕ} (eps : EF) (xs : Vec n EF) (m : Batch.View n d) : List Event :=
  let rs := (Batch.replay m.2 (Batch.rounds m.1 xs)).1
  draw [eps] ++ [.send [m.2]] ++ rs.flatMap fun r => .send r.1 :: draw [r.2]

def events (d : Draws s) (t : Challenges s) (pre : View s) : List Event :=
  let (first, layers, values, air, columns) := pre
  let gkr := (List.finRange s.layers).flatMap fun i =>
    let l := d.layer i
    draw [l.alpha] ++ batch l.eps l.point (layers i).1 ++
      line (t i.succ.castSucc) (layers i).2 ++ draw [l.beta]
  line (t 0) first ++ draw (List.ofFn d.top) ++ gkr ++
    (List.ofFn values).map (fun x => .send [x]) ++ draw [d.alpha] ++ batch d.eps d.point air ++
    line (t (Fin.last _)) columns ++ draw (List.ofFn d.memory) ++ draw [d.eta]

/-- Reject missing, extra, out-of-order and wrong-width messages. Commitment and
opening operations belong to WHIR, outside the argument tree. -/
def run {α : Type} : VP α → List Event → Option α
  | .ret x, [] => some x
  | .absorb _ k, es => run k es
  | .sample k, .sample block :: es =>
    if block.length = rate then run (k block) es else none
  | .read n k, .send xs :: es =>
    let data := xs.flatMap EF.toList
    if data.length = n then run (k data) es else none
  | _, _ => none

def ledger (p : Instance) (n : ℕ) (d : Draws s) (t : Challenges s) (pre : View s) :
    Option (List (Statement Affine) × List EF × EF) :=
  let argument := zkArgumentP (List.ofFn p.publicInput) d.gamma (List.ofFn d.beta)
    p.logMemory p.bytecode p.withHeights p.shape.height n
  (run (argument.run {}) (events d t pre)).map Prod.fst

end LeanVM.ZeroKnowledge.Piop
