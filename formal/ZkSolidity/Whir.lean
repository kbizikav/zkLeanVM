module

public import ZkSolidity.Schedule
public import ZkSolidity.BaseEq
public import ZkSolidity.Weights
public import ZkSolidity.ThreeBatches

@[expose] public section

/-!
# The three-commitment opening

The fixed-size arrays use the order execution, fixed programs, inverse helpers.
A call to the rounds contract has no access to the statement groups. It returns
the contribution of its own constraints, leaving the first batch to the caller.
-/

namespace ZkSolidity.Whir

open ZkStatement ZkStatement.Verifier Transcript

structure Three (α : Type) where
  execution : α
  fixed : α
  helpers : α

def Three.list {α : Type} (t : Three α) : List α := [t.execution, t.fixed, t.helpers]

abbrev Roots := Three (List F)
abbrev Groups := Three (List SparseStatement)

def validInitial (n : Nat) (group : List SparseStatement) : Bool :=
  !group.isEmpty && group.all fun s =>
    s.totalNumVariables == n && s.point.length ≤ n && !s.values.isEmpty &&
    n - s.point.length < 256 && s.values.all fun v => v.1 < 2 ^ (n - s.point.length)

def values (group : List SparseStatement) : List EF :=
  group.flatMap fun s => s.values.map (·.2)

def weights (point : List EF) (group : List SparseStatement) : List EF :=
  group.flatMap fun s =>
    let suffix := point.drop (point.length - s.point.length)
    let common := if s.isNext then nextMle s.point suffix else eqPoly s.point suffix
    s.values.map fun v => eqAtIndex point v.1 (s.totalNumVariables - s.point.length) * common

def mix (x a b c : EF) : EF := (x * x) * c + (a + x * b)

/-- The six off-diagonal entries are transmitted consecutively in row order. -/
def claims (groups : Groups) (gamma lambda : EF) (cross : List EF) : List EF :=
  let diagonal := fun group => Polynomial.horner (values group) gamma
  [mix lambda (diagonal groups.execution) (cross.getD 0 0) (cross.getD 1 0),
   mix lambda (cross.getD 2 0) (diagonal groups.fixed) (cross.getD 3 0),
   mix lambda (cross.getD 4 0) (cross.getD 5 0) (diagonal groups.helpers)]

structure Initial where
  gamma : EF
  lambda : EF
  theta : EF
  ood : List SparseStatement
  target : EF

def openThree (hash : Hash) (params : Round) (roots : Roots) (lambda : EF)
    (point : List EF) (rows : List Nat) : Action (List EF) := do
  let (execution, fixed, helpers) ← Merkle.openThreeBatches hash roots.execution roots.fixed
    roots.helpers params.height rows params.fold point
  pure ((List.range rows.length).map fun i =>
    mix lambda (execution.getD i 0) (fixed.getD i 0) (helpers.getD i 0))

def openOne (hash : Hash) (params : Round) (root : List F) (point : List EF)
    (rows : List Nat) : Action (List EF) :=
  Merkle.openBatch hash root params.height rows false params.fold point

def basePoint (params : Round) (i : Nat) : EF := EF.ofBase (params.generator.pow i)

def queries (params : Round) (rows : List Nat) (folds : List EF) : List SparseStatement :=
  List.zipWith (fun i value =>
    { totalNumVariables := params.variables,
      point := expandFromUnivariate (basePoint params i) params.variables,
      values := [(0, value)] }) rows folds

structure Constraints where
  gamma : EF
  ood : List SparseStatement
  params : Round
  rows : List Nat
  folds : List EF

def Constraints.statements (c : Constraints) : List SparseStatement :=
  c.ood ++ queries c.params c.rows c.folds

def Constraints.combine (c : Constraints) (target : EF) : EF :=
  let answers := List.zipWith (fun _ y => y) c.rows c.folds
  c.gamma * Polynomial.horner (values c.ood ++ answers) c.gamma + target

def Constraints.contribution (c : Constraints) (point : List EF) (cache : List BaseEq.Block) : EF :=
  let forms := BaseEq.skip cache point (point.length - c.params.variables)
  let base := List.zipWith (fun i _ => BaseEq.evaluate forms (basePoint c.params i)) c.rows c.folds
  c.gamma * Polynomial.horner (weights point c.ood ++ base) c.gamma

structure Progress where
  constraints : List Constraints
  last : List EF
  target : EF
  point : List EF
  root : List F

def cached (cfg : Abi.Schedule) (i : Nat) (point : List EF) (cache : List BaseEq.Block) :
    List Constraints → EF
  | [] => 0
  | c :: rest =>
    let n := cfg.factorAt i
    c.contribution point cache + cached cfg (i+1) (point.drop n) (BaseEq.skip cache point n) rest

/-- Each term uses the suffix starting just after its own folding. -/
def continuation (cfg : Abi.Schedule) (i : Nat) (point : List EF) (rows : List Constraints) : EF :=
  let suffix := point.drop (cfg.factorAt i)
  cached cfg (i+1) suffix (BaseEq.prepare suffix) rows

structure Reduced where
  point : List EF
  target : EF
  continuationWeights : EF
  finalValue : EF

def initialWeights (initial : Initial) (groups : Groups) (point : List EF) : EF :=
  let combined := groups.list.map (Weight.groupWeightShared point initial.gamma)
  Polynomial.accumulate (weights point initial.ood ++ combined) initial.theta

-- BEGIN solc (tools/gen_solidity.py)
def beginThree (hash : Hash) (cfg : Abi.Schedule) (work : Nat) (groups : Groups) :
    Action Initial := do
  expect (cfg.openingsCodec == 1 && cfg.rounds.length != 0 && cfg.commitmentOod != 0)
  expect (groups.list.all (validInitial cfg.variables))
  duplex
  let gamma ← sample hash
  let cross ← readExtension 6
  grinding hash work
  duplex
  let lambda ← sample hash
  duplex
  let points ← sampleMany hash cfg.commitmentOod
  let answers ← readExtension cfg.commitmentOod
  let ood := WhirCommitment.oodsConstraints ⟨cfg.variables, [], points, answers⟩
  duplex
  let theta ← sample hash
  let target := Polynomial.accumulate (answers ++ claims groups gamma lambda cross) theta
  pure { gamma, lambda, theta, ood, target }

def parse (hash : Hash) (params : Round) : Action WhirCommitment := do
  let root ← readDigest
  let points ← sampleMany hash params.ood
  let answers ← readExtension params.ood
  pure ⟨params.variables, root, points, answers⟩

def indices (hash : Hash) (params : Round) : Action (List Nat) := do
  grinding hash params.queryPow
  (List.range params.queries).mapM fun _ => sampleBits hash params.height

def advance (hash : Hash) (cfg : Abi.Schedule) (roots : Roots) (lambda : EF)
    (s : Progress) (i : Nat) : Action Progress := do
  let params := (cfg.rounds.getD i cfg.finalRound).params
  let next ← parse hash params
  expect (params.fold == s.last.length)
  let rows ← indices hash params
  let folds ← if i = 0 then openThree hash params roots lambda s.last rows
    else openOne hash params s.root s.last rows
  duplex
  let gamma ← sample hash
  let c : Constraints := ⟨gamma, next.oodsConstraints, params, rows, folds⟩
  let (point, target) ← Polynomial.sumcheck hash (c.combine s.target)
    cfg.nextFold 2 params.foldingPow
  pure ⟨s.constraints ++ [c], point, target, s.point ++ point, next.root⟩

def reduce (hash : Hash) (cfg : Abi.Schedule) (s : Progress) : Action Reduced := do
  let params := cfg.finalRound.params
  let coefficients ← readExtension (2 ^ cfg.finalRounds)
  expect (params.fold == s.last.length)
  let rows ← indices hash params
  let folds ← openOne hash params s.root s.last rows
  expect ((List.zip rows folds).all fun (i, value) =>
    Polynomial.horner coefficients (basePoint params i) == value)
  let (last, target) ← Polynomial.sumcheck hash s.target cfg.finalRounds 2 0
  let point := s.point ++ last
  expect (point.length == cfg.variables)
  expect (coefficients.length == 2 ^ last.length)
  pure { point, target,
         continuationWeights := continuation cfg 0 point s.constraints,
         finalValue := Polynomial.coefficients coefficients last.reverse }

def threeCommitmentRounds (hash : Hash) (cfg : Abi.Schedule) (roots : Roots)
    (target lambda : EF) : Action Reduced := do
  let (first, claim) ← Polynomial.sumcheck hash target cfg.firstFold 2
    cfg.firstPow
  let s ← (List.range cfg.rounds.length).foldlM (advance hash cfg roots lambda)
    ⟨[], first, claim, first, []⟩
  reduce hash cfg s

def finishThree (initial : Initial) (groups : Groups) (r : Reduced) : Action Unit :=
  let evaluated := r.continuationWeights + initialWeights initial groups r.point
  expect (r.target == evaluated * r.finalValue)
-- END solc

def verify (hash : Hash) (cfg : Abi.Schedule) (work : Nat) (roots : Roots) (groups : Groups) :
    Action Unit := do
  let initial ← beginThree hash cfg work groups
  let reduced ← threeCommitmentRounds hash cfg roots initial.target initial.lambda
  finishThree initial groups reduced

end ZkSolidity.Whir
