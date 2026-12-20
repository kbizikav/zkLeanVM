"""Extract the Fiat-Shamir schedule from the three-commitment Solidity path."""

from __future__ import annotations

from solidity_air import Arithmetic
from solidity_ast import Deployment, Function, Node, args, check, loop, matches, nodes

POLY = "LeanVmPolynomial."
WHIR = "LeanVmWhir."
TR = "LeanVmTranscript."


def check_cache(d: Deployment) -> None:
    f = d.functions[WHIR + "sumContinuationWeights"]
    start, _, _, rounds = f.body
    matches(f, start, "uint256skipped=folding[0].length")
    cut, rebuild, term, step = loop(f, rounds, "constraints.length")
    matches(f, cut, "uint256[]memoryroundPoint=Poly.slice(point,skipped,point.length-skipped)")
    matches(f, rebuild, "if(constraints[i].basePoints.length!=0&&"
            "(eqCache.length==0||(skipped-cacheSkipped)&1!=0)){"
            "eqCache=Arithmetic.prepareBaseEq(roundPoint,0,roundPoint.length);cacheSkipped=skipped;}")
    matches(f, term, "sum=EF.add(sum,continuationWeightsFrom(constraints[i],roundPoint,"
            "eqCache,(skipped-cacheSkipped)>>1))")
    matches(f, step, "skipped+=folding[i+1].length")
    f = d.functions[WHIR + "continuationWeightsFrom"]
    points, bases, statements, scale = f.body
    matches(f, points, "uint256[]memorybasePoints=constraints.basePoints")
    matches(f, bases, "for(uint256j=basePoints.length;j!=0;){unchecked{--j;}"
            "uint256w=Arithmetic.evaluateBaseEqFrom(cache,pairs,point.length,U.get(basePoints,j));"
            "contribution=EF.mulAdd(contribution,constraints.gamma,w);}")
    matches(f, statements, "for(uint256j=constraints.statements.length;j!=0;--j){"
            'require(constraints.statements[j-1].variables==point.length,"WEIGHT_DIM");'
            "uint256w=statementCommon(constraints.statements[j-1],point);"
            "contribution=EF.mulAdd(contribution,constraints.gamma,w);}")
    matches(f, scale, "contribution=Packed.mul(constraints.gamma,contribution)")
    f = d.functions["LeanVmWhirArithmetic.evaluateBaseEqFrom"]
    _, _, _, addr, _, asm, odd = f.body
    matches(f, addr, 'assembly("memory-safe"){start:=add(add(cache,32),mul(pairs,160))}')
    helper, _, _, _, _, cond, _, _ = asm["AST"]["statements"]
    first, rest = cond["body"]["statements"]
    check(f.compact(rest["post"]) == "{ptr:=add(ptr,160)}", "paired cache stride")
    for body, x, y in ((first, "current", "current"), (helper["body"], "cur", "next")):
        arithmetic = [f.compact(s) for s in body["statements"][:6]]
        check(arithmetic == [
            "letM:=0x7f000001", f"letx2:=mulmod({x},{x},M)", f"letx3:=mulmod(x2,{x},M)",
            f"letpairLow:=add(add(mload(ptr),mul(mload(add(ptr,32)),{x})),"
            "add(mul(mload(add(ptr,64)),x2),mul(mload(add(ptr,96)),x3)))",
            f"letlast:=shr(192,mul(mload(add(ptr,128)),or(or(x3,shl(64,x2)),or(shl(128,{x}),shl(192,1)))))",
            f"{y}:=mulmod(x2,x2,M)"], "unexpected paired cubic evaluation")
    matches(f, odd, "if(variables&1!=0){uint256term=EF.add(EF.sub(ONE,r),"
            "EF.mulBase(EF.sub(EF.add(r,r),ONE),current));out=variables==1?term:Packed.mul(out,term);}")


def base_eq(d: Deployment) -> str:
    check_cache(d)
    f = d.functions["LeanVmWhirArithmetic.prepareBaseEq"]
    _, pairs, length, step, odd = f.body
    matches(f, pairs, "uint256pairs=variables/2")
    matches(f, length, "cache=newuint256[](5*pairs+1)")
    matches(f, odd, "if(variables&1!=0)cache[5*pairs]=point[offset+variables-1]")
    r, s, load, *body = loop(f, step, "pairs")
    matches(f, r, "uint256r")
    matches(f, s, "uint256s")
    matches(f, load, "unchecked{r=U.get(point,offset+2*i);s=U.get(point,offset+2*i+1);}")
    calc = Arithmetic(f)
    calc.locals.update(r="r", s="s")
    for init in body[:-7]:
        calc.statement(init)
    ptr, addr, *stores, last = body[-7:]
    matches(f, ptr, "uint256ptr")
    matches(f, addr, 'assembly("memory-safe"){ptr:=add(add(cache,32),mul(i,160))}')
    fields = []
    for i, store in enumerate(stores):
        pos, value = args(f, store, "LeanVmWhirArithmetic.storeForm")
        check(pos == ("ptr" if i == 0 else f"ptr+{32*i}"), "unexpected equality cache slot")
        fields.append(calc.locals[value])
    matches(f, last, 'assembly("memory-safe"){mstore(add(ptr,128),or('
            'or(and(shr(96,a),0xffffffff),shl(64,and(shr(96,b),0xffffffff))),'
            'or(shl(128,and(shr(96,c),0xffffffff)),shl(192,and(shr(96,d),0xffffffff)))))}')
    check(fields == ["a", "b", "c", "d"], "inconsistent high and low cache order")
    steps = "\n  ".join(calc.lets)
    return f"""def coefficients (r s : EF) : Block :=
  {steps}
  .pair {" ".join(fields)}"""


def effects(f: Function, statements: list[Node], rules: dict[str, str]) -> str:
    """Read stateful operations in statement order. An unmatched effect is an error."""
    lines = []
    seen: set[str] = set()
    for s in statements:
        if not any(n["nodeType"] == "FunctionCall" and f.target(n).startswith(TR)
                   for n in nodes(s)):
            continue
        key = f.compact(s)
        if key not in rules:
            raise f.error(s, "unexpected transcript operation " + key)
        seen.add(key)
        lines.append(rules[key])
    check(seen == rules.keys(), f"{f.name}: missing transcript operation")
    return "\n  ".join(lines)


def sumcheck(d: Deployment) -> str:
    f = d.functions[POLY + "sumcheck"]
    init, empty, rounds, end = f.body
    matches(f, init, "point=newuint256[](rounds)")
    matches(f, empty, "if(rounds==0)return(point,target)")
    matches(f, end, "finalValue=target")
    decl, read, start, total, verify, pow_call, sample, write, target = loop(f, rounds, "rounds")
    matches(f, decl, "uint256[]memorycoefficients")
    matches(f, read, "unchecked{coefficients=state.readExtension(transcript,degree+1);}")
    matches(f, start, "uint256sum=U.get(coefficients,0)")
    add, = loop(f, total["statements"][0], "coefficients.length", "j")
    matches(f, add, "sum=EF.add(sum,U.get(coefficients,j))")
    matches(f, verify, 'require(sum==target,"SUMCHECK_IDENTITY")')
    matches(f, pow_call, "state.checkPow(transcript,powBits)")
    matches(f, sample, "uint256challenge=state.sample()")
    matches(f, write, "U.put(point,i,challenge)")
    matches(f, target, "target=horner(coefficients,challenge)")
    n = f.arg(read, TR + "readExtension", 1).replace("+", " + ")
    work = f.arg(pow_call, TR + "checkPow", 1)
    challenge = f.call(sample, TR + "sample")["expression"]["memberName"]
    return f"""def sumcheck (hash : Hash) (initial : EF) (rounds degree powBits : Nat) :
    Action (List EF × EF) := do
  let mut target := initial
  let mut point := []
  for _ in [0:rounds] do
    let cs ← readExtension ({n})
    expect (cs.foldl (· + ·) (cs.headD 0) == target)
    grinding hash {work}
    let challenge ← {challenge} hash
    point := point ++ [challenge]
    target := horner cs challenge
  pure (point, target)"""


def begin(d: Deployment) -> str:
    f = d.functions[WHIR + "beginThreeCommitments"]
    codec, shape, validate, call = f.body
    check(f.arg(codec, "require", 0) == "config.openingsCodec==1" and
          f.arg(shape, "require", 0) == "config.rounds.length!=0&&config.commitmentOod!=0" and
          args(f, call, WHIR + "initializeThreeCommitments") == [
              "state", "transcript", "config.variables", "config.commitmentOod", "batchingPowBits",
              "groups"], "unexpected three-commitment call")
    require, = loop(f, validate, "3")
    matches(f, require, 'require(validInitialStatements(groups[i],config.variables),"INITIAL_STATEMENT")')
    f = d.functions[WHIR + "initializeThreeCommitments"]
    read = f.call(f.ast, TR + "checkPow")
    check(f.compact(read) == "state.checkPow(transcript,batchingPowBits)", "batching PoW")
    diag, = loop(f, f.body[3], "3")
    matches(f, diag, "diagonal[i]=statementValuesGammaSum(groups[i],initial.gamma)")
    build, write = loop(f, f.body[14], "oodCount")
    check(args(f, build, WHIR + "dense") ==
          ["variables", "Poly.expand(U.get(oodPoints,i),variables)", "U.get(oodAnswers,i)"],
          "initial OOD statements")
    matches(f, write, 'assembly("memory-safe"){mstore(add(add(oodStatements,32),shl(5,i)),statement)}')
    update, advance = loop(f, f.body[18], "oodCount")
    matches(f, update, "initial.target=EF.mulAdd(thetaPower,U.get(oodAnswers,i),initial.target)")
    matches(f, advance, "thetaPower=Packed.mul(thetaPower,initial.theta)")
    _, inner, add, power = loop(f, f.body[20], "3")
    val, mix = loop(f, inner, "3", "j")
    matches(f, val, "uint256value=i==j?diagonal[i]:crossValues[pos++]")
    matches(f, mix, "combined=EF.mulAdd(scalars[j],value,combined)")
    matches(f, add, "initial.target=EF.mulAdd(thetaPower,combined,initial.target)")
    matches(f, power, f.compact(advance))
    draws = effects(f, f.body, {
        "state.duplex()": "duplex",
        "initial.gamma=state.sample()": "let gamma ← sample hash",
        "uint256[]memorycrossValues=state.readExtension(transcript,6)": "let cross ← readExtension 6",
        "state.checkPow(transcript,batchingPowBits)": "grinding hash work",
        "initial.polynomialRandomness=state.sample()": "let lambda ← sample hash",
        "uint256[]memoryoodPoints=state.sampleMany(oodCount)":
            "let points ← sampleMany hash cfg.commitmentOod",
        "uint256[]memoryoodAnswers=state.readExtension(transcript,oodCount)":
            "let answers ← readExtension cfg.commitmentOod\n"
            "  let ood := WhirCommitment.oodsConstraints ⟨cfg.variables, [], points, answers⟩",
        "initial.theta=state.sample()": "let theta ← sample hash",
    })
    return f"""def beginThree (hash : Hash) (cfg : Abi.Schedule) (work : Nat) (groups : Groups) :
    Action Initial := do
  expect (cfg.openingsCodec == 1 && cfg.rounds.length != 0 && cfg.commitmentOod != 0)
  expect (groups.list.all (validInitial cfg.variables))
  {draws}
  let target := Polynomial.accumulate (answers ++ claims groups gamma lambda cross) theta
  pure {{ gamma, lambda, theta, ood, target }}"""


def queries(d: Deployment) -> str:
    f = d.functions[WHIR + "parse"]
    check(args(f, f.body[5], WHIR + "dense") ==
          ["variables", "Poly.expand(points[i],variables)", "answers[i]"], "round OOD statements")
    parse = effects(f, f.body, {
        "commitment.root=Transcript.digest(state.readBase(transcript,8))": "let root ← readDigest",
        "uint256[]memorypoints=state.sampleMany(oodCount)": "let points ← sampleMany hash params.ood",
        "uint256[]memoryanswers=state.readExtension(transcript,oodCount)": "let answers ← readExtension params.ood",
    })
    plans = []
    for op in ("stirThreeCommitments", "stirWithCodec"):
        f = d.functions[WHIR + op]
        plans.append(effects(f, f.body, {
            "state.checkPow(transcript,params.queryPow)": "grinding hash params.queryPow",
            "for(uint256i;i<indices.length;++i){U.put(indices,i,state.sampleIndex(height));}":
                "(List.range params.queries).mapM fun _ => sampleBits hash params.height",
        }))
        check(args(f, f.ast, WHIR + "powBaseMany") == ["params.generator", "height", "indices"],
              "unexpected domain point")
        width = f.arg(f.ast, POLY + "log2", 0)
        check(width in {"params.domainSize/width", "params.domainSize>>params.fold"}, "query height")
        if op == "stirThreeCommitments":
            check(args(f, f.ast, "LeanVmMerkle.openThreeBatches") ==
                  ["openings", "cursor.offset", "width", "height", "indices", "roots"],
                  "three-tree inputs")
            check(args(f, f.body[-1], "KoalaBearExt5.mulAdd") ==
                  ["lambdaSquared", "helper", "EF.add(primary,Packed.mul(polynomialRandomness,secondary))"],
                  "unexpected polynomial mix")
        else:
            check(args(f, f.ast, "LeanVmMerkle.openBatch") == [
                "openings", "cursor.offset", "width*(baseLeaf?1:5)", "height", "indices",
                "commitment.root"], "single-tree inputs")
    check(plans[0] == plans[1], "tree modes sample different queries")
    return f"""def parse (hash : Hash) (params : Round) : Action WhirCommitment := do
  {parse}
  pure ⟨params.variables, root, points, answers⟩

def indices (hash : Hash) (params : Round) : Action (List Nat) := do
  {plans[0]}"""


def folding(f: Function, s: Node, target: str) -> str:
    state, tr, claim, count, degree, work = args(f, s, POLY + "sumcheck")
    check((state, tr, claim) == ("state", "transcript", "target"), "unexpected folding claim")
    rounds = {"config.firstFold": "cfg.firstFold", "config.nextFold": "cfg.nextFold",
              "config.finalRounds": "cfg.finalRounds"}[count]
    bits = {"config.firstPow": "\n    cfg.firstPow",
            "params.foldingPow": " params.foldingPow", "0": " 0"}[work]
    check(degree.isdigit(), "expected numeric sumcheck degree")
    sep = "\n    " if len(target) > 10 else " "
    return f"Polynomial.sumcheck hash {target}{sep}{rounds} {degree}{bits}"


def advance(d: Deployment, f: Function, step: Node) -> str:
    params, parse, _, dispatch, combine, save, sc, commit = loop(f, step, "config.rounds.length")
    matches(f, params, "Roundmemoryparams=config.rounds[i]")
    check(args(f, parse, WHIR + "parse") == ["state", "transcript", "params.variables", "params.ood"],
          "next commitment arguments")
    matches(f, dispatch["condition"], "i==0")
    prefix = ["state", "transcript", "openings", "cursor", "params"]
    check(args(f, dispatch["trueBody"], WHIR + "stirThreeCommitments") ==
          prefix + ["commitments", "folding[0]", "polynomialRandomness"], "initial STIR inputs")
    check(args(f, dispatch["falseBody"], WHIR + "stirWithCodec") ==
          prefix + ["commitment", "folding[i]", "false", "true"], "continuation STIR inputs")
    check(args(f, combine, WHIR + "combineContinuation") ==
          ["state", "nextCommitment.ood", "target", "queried.values"], "continuation arguments")
    matches(f, save, "constraints[i].basePoints=queried.points")
    matches(f, commit, "commitment=nextCommitment")
    continuation = d.functions[WHIR + "combineContinuation"]
    matches(continuation, continuation.body[0], "(constraints,out)=combine(state,statements,0,queryValues)")
    matches(continuation, continuation.body[1], "out=EF.mulAdd(constraints.gamma,out,target)")
    batched = d.functions[WHIR + "combine"]
    draws = effects(batched, batched.body, {
        "state.duplex()": "duplex",
        "uint256gamma=state.sample()": "let gamma ← sample hash",
    })
    return f"""def advance (hash : Hash) (cfg : Abi.Schedule) (roots : Roots) (lambda : EF)
    (s : Progress) (i : Nat) : Action Progress := do
  let params := (cfg.rounds.getD i cfg.finalRound).params
  let next ← parse hash params
  expect (params.fold == s.last.length)
  let rows ← indices hash params
  let folds ← if i = 0 then openThree hash params roots lambda s.last rows
    else openOne hash params s.root s.last rows
  {draws}
  let c : Constraints := ⟨gamma, next.oodsConstraints, params, rows, folds⟩
  let (point, target) ← {folding(f, sc, "(c.combine s.target)")}
  pure ⟨s.constraints ++ [c], point, target, s.point ++ point, next.root⟩"""


def reduce(f: Function, tail: list[Node]) -> str:
    coeff, stir, check_values, sc, finish, end, _, concat, dim, weights, result = tail
    matches(f, coeff, "uint256[]memorycoefficients=state.readExtension(transcript,uint256(1)<<config.finalRounds)")
    check(args(f, stir, WHIR + "stirWithCodec") == [
        "state", "transcript", "openings", "cursor", "config.finalRound", "commitment",
        "folding[config.rounds.length]", "false", "true"], "final STIR inputs")
    check(f.arg(check_values, "require", 0) ==
          "Poly.hornerBaseAllEqual(coefficients,finalQueries.points,finalQueries.values)",
          "unexpected final polynomial test")
    matches(f, finish, "state.finish(transcript)")
    check(f.arg(end, "require", 0) == "cursor.offset==openings.length", "opening cursor")
    matches(f, concat, "(reduced.point,written)=concatenate(folding,config.variables)")
    check(f.arg(dim, "require", 0) == "written==config.variables", "folding dimension")
    matches(f, weights, "reduced.continuationWeights=sumContinuationWeights(constraints,folding,reduced.point)")
    matches(f, result, "reduced.finalValue=Poly.evaluateCoefficients(coefficients,Poly.reverse(folding[folding.length-1]))")
    # The two cursor checks commute with the subsequent pure computations
    # and are emitted at 'finished', the observer at the outer entry point.
    return f"""def reduce (hash : Hash) (cfg : Abi.Schedule) (s : Progress) : Action Reduced := do
  let params := cfg.finalRound.params
  let coefficients ← readExtension (2 ^ cfg.finalRounds)
  expect (params.fold == s.last.length)
  let rows ← indices hash params
  let folds ← openOne hash params s.root s.last rows
  expect ((List.zip rows folds).all fun (i, value) =>
    Polynomial.horner coefficients (basePoint params i) == value)
  let (last, target) ← {folding(f, sc, "s.target")}
  let point := s.point ++ last
  expect (point.length == cfg.variables)
  expect (coefficients.length == 2 ^ last.length)
  pure {{ point, target,
         continuationWeights := continuation cfg 0 point s.constraints,
         finalValue := Polynomial.coefficients coefficients last.reverse }}"""


def finish(d: Deployment) -> str:
    coeff = d.functions[POLY + "evaluateCoefficients"]
    check(coeff.arg(coeff.body[0], "require", 0) == "values.length==(uint256(1)<<point.length)",
          "coefficient dimension")
    steps = loop(coeff, coeff.body[3], "point.length")
    matches(coeff, steps[0], "half>>=1")
    matches(coeff, steps[-1]["body"]["statements"][-2], "low=EF.mulAdd(high,x,low)")
    f = d.functions[WHIR + "finishThreeCommitments"]
    initial, power, ood, add, final = f.body
    matches(f, initial, "uint256evaluatedWeights=reduced.continuationWeights")
    matches(f, power, "uint256thetaPower=ONE")
    term, advance_power = loop(f, ood, "initial.oodStatements.length")
    matches(f, term, "evaluatedWeights=EF.mulAdd(thetaPower,statementCommon("
            "_statementAt(initial.oodStatements,i),reduced.point),evaluatedWeights)")
    matches(f, advance_power, "thetaPower=Packed.mul(thetaPower,initial.theta)")
    matches(f, add, "evaluatedWeights=EF.add(evaluatedWeights,evaluateThreeGroupWeights("
            "groups,initial.gamma,initial.theta,thetaPower,reduced.point))")
    check(f.arg(final, "require", 0) == "reduced.target==EF.mul(evaluatedWeights,reduced.finalValue)",
          "unexpected final acceptance condition")
    return """def finishThree (initial : Initial) (groups : Groups) (r : Reduced) : Action Unit :=
  let evaluated := r.continuationWeights + initialWeights initial groups r.point
  expect (r.target == evaluated * r.finalValue)"""


def whir(d: Deployment) -> str:
    f = d.functions[WHIR + "threeCommitmentRounds"]
    check(f.arg(f.body[0], "require", 0) == "config.openingsCodec==1&&config.rounds.length!=0",
          "unexpected opening profile")
    matches(f, f.body[2], "cursor.codec=1")
    step = advance(d, f, f.body[9])
    rounds = f"""def threeCommitmentRounds (hash : Hash) (cfg : Abi.Schedule) (roots : Roots)
    (target lambda : EF) : Action Reduced := do
  let (first, claim) ← {folding(f, f.body[7], "target")}
  let s ← (List.range cfg.rounds.length).foldlM (advance hash cfg roots lambda)
    ⟨[], first, claim, first, []⟩
  reduce hash cfg s"""
    return "\n\n".join([begin(d), queries(d), step, reduce(f, f.body[10:]), rounds, finish(d)])
