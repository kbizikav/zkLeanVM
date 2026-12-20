"""Extract the grouped Solidity control flow and ABI from solc build-info.

Run with python3 -IB tools/gen_solidity.py [--check]. The value operations
imported by Execution.lean are manual specifications. Do not refresh the source
pins without checking the corresponding specs, including the assembly helpers.
"""

from __future__ import annotations

import argparse
import difflib
import json
import re
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / 'tools'))
from solidity_air import arithmetic, constants
from solidity_wire import codecs
from solidity_merkle import stride
from solidity_whir import base_eq, sumcheck, whir
from solidity_ast import Deployment, Function, Node, args, check, literal, matches, nodes
from solidity_inputs import inputs
from solidity_layout import layout
from solidity_linear import mds, poseidon
from solidity_statements import statements
from solidity_program import abi_shapes

TARGET = BASE / "Solidity"
PINS = BASE / "tools" / "solidity-sources.json"
TRANSCRIPT = "LeanVmTranscript."
WHIR = "LeanVmWhir."
GROUPED = "LeanVmGroupedExecution."
TERMINAL = "LeanVmGroupedTerminalVerifier."
CLAIMS = "LeanVmExecutionClaims."


def assignment(f: Function, s: Node) -> str:
    if s["nodeType"] == "VariableDeclarationStatement":
        return ",".join(n["name"] for n in s["declarations"])
    e = s["expression"]
    return f.compact(e["leftHandSide"]) if e["nodeType"] == "Assignment" else ""


def require(f: Function, s: Node) -> str:
    call = f.call(s, "require")
    check(s["expression"] == call, f"{f.name}: require must be unconditional")
    return f.compact(call["arguments"][0])


def digest(d: Deployment) -> str:
    f = d.functions[TRANSCRIPT + "digest"]
    width, packed, body, result = f.body
    matches(f, width, 'require(limbs.length==8,"DIGEST_LENGTH")')
    matches(f, packed, "uint256packed")
    matches(f, body, "unchecked{for(uint256i;i<8;++i){uint256limb=U.get(limbs,i);"
                     'require(limb<1<<30,"DIGEST_LIMB");packed=(packed<<30)|limb;}}')
    matches(f, result, "result=bytes32(packed<<16)")
    return """def valid (xs : List F) : Bool :=
  xs.length == 8 && xs.all (·.val < 2^30)

def word (xs : List F) : BitVec 256 :=
  xs.foldl (fun (w : BitVec 256) x => w <<< 30 ||| BitVec.ofNat 256 x.val) (0 : BitVec 256) <<< 16"""


def draw(f: Function, s: Node) -> str | None:
    names = {"l.maximum": "d.maximum", "regionLog": "(Nat.log2 (publicNodeInfo p b).length)",
             "oodCount": "cfg.commitmentOodSamples"}
    for op in ("sample", "sampleMany", "duplex", "checkPow"):
        calls = f.calls(s, TRANSCRIPT + op)
        if not calls:
            continue
        call, = calls
        check(f.compact(call["expression"]) == "state." + op, "unexpected transcript receiver")
        if op == "duplex":
            return "duplex"
        if op == "checkPow":
            check(args(f, s, TRANSCRIPT + op) == ["transcript", "batchingPowBits"],
                  "unexpected batching work")
            return "grinding hash work"
        name = assignment(f, s).split(".")[-1]
        amount = ""
        if op == "sampleMany":
            arg, = call["arguments"]
            count = literal(arg) if arg["nodeType"] == "Literal" else names[f.compact(arg)]
            amount = " " + count
        return f"let {name} ← {op} hash{amount}"
    return None


def sampler(d: Deployment) -> str:
    f = d.functions[TRANSCRIPT + "sample"]
    matches(f, f.body[0], "returnstate.challenger.sampleExt5Packed()")
    f = d.functions[TRANSCRIPT + "sampleMany"]
    matches(f, f.body[1], "for(uint256i;i<count;++i){U.put(values,i,sample(state));}")
    f = d.functions["KeccakChallenger.sampleExt5Packed"]
    step = f.body[0]["AST"]["statements"][4]
    matches(f, step["pre"], "{letpending:=5letrejected:=0}")
    matches(f, step["condition"], "pending")
    flush, _, batch, slow = step["body"]["statements"]
    matches(f, flush, "ifiszero(index){digest:=flush(self)index:=32}")
    _, _, pending = batch["body"]["statements"]
    _, success = pending["body"]["statements"]
    _, consumed, _, taken, restart = success["body"]["statements"]
    matches(f, consumed, "pending:=sub(pending,t)")
    matches(f, taken, "taken:=1")
    matches(f, restart, "rejected:=0")
    matches(f, slow["condition"], "iszero(taken)")
    candidate, advance, reject, reset, _, accepted = slow["body"]["statements"]
    matches(f, candidate, "letcandidate:=and(shr(shl(3,and(sub(32,index),0xff)),digest),0x7fffffff)")
    matches(f, advance, "index:=sub(index,4)")
    matches(f, reject["condition"], "iszero(lt(candidate,0x7f000001))")
    increment, stop, retry = reject["body"]["statements"]
    matches(f, increment, "rejected:=add(rejected,1)")
    cond = stop["condition"]
    check(cond["functionName"]["name"] == "eq", "unexpected rejection limit test")
    count, limit = cond["arguments"]
    matches(f, count, "rejected")
    matches(f, stop["body"], "{revert(0,0)}")
    matches(f, retry, "continue")
    matches(f, reset, "rejected:=0")
    matches(f, accepted, "pending:=sub(pending,1)")
    return f"def drawLimit : Nat := {literal(limit)}"


def claim_step(f: Function, s: Node, offset: int) -> str:
    if (line := draw(f, s)) is not None:
        return line
    if f.calls(s, TRANSCRIPT + "digest") and f.calls(s, TRANSCRIPT + "readBase"):
        check(args(f, s, TRANSCRIPT + "readBase") == ["transcript", "8"], "digest width")
        root = {"claimed.roots[0]": "primary", "claimed.roots[1]": "secondary",
                "claimed.roots[2]": "helper"}[assignment(f, s)]
        return f"let {root} ← readDigest"
    if f.calls(s, TRANSCRIPT + "readBase"):
        n = literal(f.call(s, TRANSCRIPT + "readBase")["arguments"][1])
        return f"let dims ← read {n}\n  let d := Dimensions.read p.root.bytecodeLog dims"
    if f.calls(s, "require"):
        return {
            "dimensions[0]==config.rate": "expect (d.rate == p.root.rate)",
            "publicMemoryOffset<=memorySize&&publicMemory.length<=memorySize-publicMemoryOffset":
                f"expect ({offset} ≤ memorySize && (publicNodeInfo p b).length ≤ memorySize - {offset})",
            "claimed.roots[1]==Transcript.digest(root)": "expect (Digest.same secondary p.fixedPrograms.expectedSecondaryRoot)",
            "evaluate(constraints,l,claims,challenges,point)==value":
                "let challenges : Grouped.Challenges := ⟨gamma, betaEq, equality, alpha, balance⟩\n"
                "  expect (Grouped.evaluate d rows challenges point == some value)",
            "fixedBytecodeValue==claims.values[1][0]": "expect ((slots[1]?.bind List.head?) == some b.rootValue)",
        }[require(f, s)]
    if f.calls(s, "LeanVmPolynomial.sumcheck"):
        values = args(f, s, "LeanVmPolynomial.sumcheck")
        check(values[:2] == ["state", "transcript"] and values[3] == "l.maximum", "sumcheck input")
        return f"let (point, value) ← Polynomial.sumcheck hash {values[2]} d.maximum {values[4]} {values[5]}"
    if f.calls(s, TRANSCRIPT + "readExtension"):
        check(s["nodeType"] == "ForStatement" and f.compact(s) ==
              "for(uint256i;i<5;++i){uint256kind=l.order[i];uint256h=l.heights[kind];"
              "claims.values[kind]=state.readExtension(transcript,Grouped.claimCount(kind));"
              "claims.points[kind]=Poly.reverse(Poly.slice(point,point.length-h,h));}",
              "expected both arrays indexed by kind")
        return ("let values ← readClaims d\n  let slots := storeClaims d values\n"
                "  let rows := orderedClaims d slots")
    if f.calls(s, "LeanVmGroupedLogUp.layoutOf"):
        return "expect (d.valid p.root.whir.variables)"
    if f.calls(s, "LeanVmGroupedLogUp.eqValues"):
        return "let betaEq := evalEq beta"
    if f.compact(s) == "uint256memorySize=uint256(1)<<l.memoryLog":
        return "let memorySize := 1 <<< d.memoryLog"
    # Local arrays, copies and assignments merged into the value constructors.
    if f.compact(s) in {
        "uint256[]memoryroot=newuint256[](8)",
        "for(uint256i;i<8;++i){root[i]=fixedConfig.expectedSecondaryRoot[i];}",
        "Grouped.Challengesmemorychallenges", "Grouped.Claimsmemoryclaims",
        "uint256[]memorypublicValues=newuint256[](8)",
        "for(uint256i;i<8;++i){publicValues[i]=publicInput[i];}",
        "claimed.state=state", "claimed.tables=l", "claimed.claims=claims", "claimed.beta=beta",
    }:
        return ""
    if f.calls(s, "LeanVmPackedPolynomial.evaluateBaseHypercube"):
        check(f.compact(s) in {
            "claimed.publicStatement=Whir.dense(l.variables,publicPoint,"
            "PackedPoly.evaluateBaseHypercube(publicValues,publicPoint))",
            "claimed.regionStatement=Whir.Statement(l.variables,regionPoint,"
            "single(publicMemoryOffset>>regionLog),single(PackedPoly.evaluateBaseHypercube("
            "publicMemory,regionPoint)),false)",
        }, "unexpected public statement")
        return ""
    raise f.error(s, "unhandled claim operation")


def observations(f: Function, offset: int) -> list[str]:
    lines = ["let info := publicNodeInfo p b"]
    for s in f.body:
        if f.calls(s, TRANSCRIPT + "readBase"):
            break
        if f.compact(s).startswith("header[0]="):
            tag = literal(s["expression"]["rightHandSide"])
        if f.calls(s, TRANSCRIPT + "observeDigest"):
            arg, = f.call(s, TRANSCRIPT + "observeDigest")["arguments"]
            if arg["nodeType"] == "TupleExpression":
                values = [literal(x) for x in arg["components"]]
                lines.append(f"observe ([{', '.join(values)}].map natToF)")
            elif f.compact(arg) == "header":
                lines.append(f"observe ([{tag}, {offset}, info.length, 0, 0, 0, 0, 0].map natToF)")
            else:
                check(f.compact(arg) == "publicInput", "unexpected observed root")
                lines.append("observe b.applicationRoot")
        if f.calls(s, TRANSCRIPT + "observe"):
            arg, = args(f, s, TRANSCRIPT + "observe")
            if arg == "publicMemory":
                lines.append("observe info")
            else:
                f.call(s, "LeanVmTwoCommitmentExecution.twoCommitmentStatementObservation")
                lines.append("observe (observeClaims p b)")
    return lines


def opening(d: Deployment) -> list[str]:
    build = d.functions[GROUPED + "buildStatements"]
    count = literal(build.body[1]["expression"]["rightHandSide"]["arguments"][0])
    rounds = d.functions["LeanVmWhirRounds.verify"]
    check(len(rounds.body) == 1 and args(rounds, rounds.body[0], WHIR + "threeCommitmentRounds")
          == ["state", "transcript", "openings", "config", "roots", "target", "polynomialRandomness"],
          "WHIR round forwarding")
    f = d.functions[GROUPED + "open"]
    lines = []
    for s in f.body:
        if f.calls(s, GROUPED + "buildStatements"):
            check(args(f, s, GROUPED + "buildStatements") == [
                "claimed.tables", "claimed.claims", "claimed.beta", "fixedClaims", "fixedConfig",
                "claimed.publicStatement", "claimed.regionStatement", "config.endingPc"],
                "unexpected group inputs")
            lines += ["let groups := Statements.build c.dims p.root.whir.variables p.root.endingPc",
                      "  c.rows c.point c.beta",
                      "  c.initial (fixedClaims p b)", f"expect (groups.execution.length == {count})"]
        elif f.calls(s, WHIR + "beginThreeCommitments"):
            work = literal(f.call(s, WHIR + "beginThreeCommitments")["arguments"][3])
            lines.append(f"let initial ← Whir.beginThree hash p.root.whir {work} groups")
        elif f.calls(s, "ILeanVmWhirRounds.verify"):
            check(args(f, s, "ILeanVmWhirRounds.verify") ==
                  ["transcript", "openings", "claimed.state", "config.whir", "claimed.roots",
                   "initial.target", "initial.polynomialRandomness"], "unexpected rounds arguments")
            lines.append("let reduced ← Whir.threeCommitmentRounds hash p.root.whir c.roots initial.target initial.lambda")
        elif f.calls(s, WHIR + "finishThreeCommitments"):
            check(args(f, s, WHIR + "finishThreeCommitments") ==
                  ["initial", "groups", "reduced"], "unexpected final check")
            lines.append("Whir.finishThree initial groups reduced")
        else:
            raise f.error(s, "unhandled open operation")
    return lines


# verify bounds the four offsets in the head of the proof, words 0, 1, 10 and 12, which solc
# reads as signed. Calldata.offset has the same bound on every offset it reads.
PROOF_OFFSETS = (
    "uint256offsets",
    'assembly("memory-safe"){offsets:=or(or(calldataload(proof),calldataload(add(proof,0x20))),'
    "or(calldataload(add(proof,0x140)),calldataload(add(proof,0x180))))}",
    'require(offsets<1<<64,"PROOF_OFFSET")',
)


def verify(d: Deployment) -> list[str]:
    f = d.functions[TERMINAL + "verify"]
    lines = []
    for s in f.body:
        if f.calls(s, TERMINAL + "claimProof"):
            check(args(f, s, TERMINAL + "claimProof") == ["pinned", "proof"], "claim arguments")
            lines.append("let claimed ← claimProof hash delegated b")
        elif f.calls(s, GROUPED + "open"):
            check(args(f, s, GROUPED + "open") == [
                "proof.transcript", "proof.openings", "program.root", "program.fixedPrograms",
                "claims", "claimed", "WHIR_ROUNDS"], "open arguments")
            lines.append("openClaim hash p b claimed")
        elif f.calls(s, "LeanVmTwoCommitmentExecution.FixedProgramClaims"):
            call = f.call(s, "LeanVmTwoCommitmentExecution.FixedProgramClaims")
            check([f.compact(a) for a in call["arguments"]] == ["proof." + n for n in call["names"]],
                  "fixed claims must be those of the proof")
        elif f.compact(s) not in {"Programmemoryprogram=pinned", "returnkeccak256(abi.encode(program))",
                                  *PROOF_OFFSETS}:
            raise f.error(s, "unhandled verify operation")
    return lines


def block(lines: list[str]) -> str:
    return "\n  ".join(line for line in lines if line)


def execution(d: Deployment) -> str:
    init = d.functions[TRANSCRIPT + "initialize"]
    domain, = [x["value"] for x in nodes(init.body[0]) if x.get("kind") == "string"]
    matches(init, init.body[1], "state.challenger.observeBases8(capacity)")
    dense = d.functions[WHIR + "dense"]
    check([dense.compact(s) for s in dense.body] == [
        "statement.variables=variables", "statement.point=point",
        "statement.selectors=newuint256[](1)", "statement.values=newuint256[](1)",
        "statement.values[0]=value"], "dense statement must use selector zero")
    outer = d.functions[CLAIMS + "claimProof"]
    offset = d.constants[CLAIMS + "PUBLIC_MEMORY_OFFSET"]
    size = d.constants[CLAIMS + "PUBLIC_MEMORY_LENGTH"]
    check(require(outer, outer.body[0]) ==
          "proof.sparkPoint.length==program.fixedPrograms.programDimensions[0]&&"
          "proof.liftPoint.length==program.fixedPrograms.programDimensions[1]" and
          require(outer, outer.body[2]) == "info.length==PUBLIC_MEMORY_LENGTH",
          "unexpected statement dimension check")
    matches(outer, outer.body[1], "uint256[]memoryinfo=publicNodeInfo(proof,program.liftedCapacity)")
    check(args(outer, outer.body[3], GROUPED + "claim") ==
          ["proof.transcript", "proof.applicationRoot", "program.root", "proof.rootValue",
           "info", "PUBLIC_MEMORY_OFFSET", "program.fixedPrograms",
           "Core.FixedProgramClaims({sparkPoint:proof.sparkPoint,sparkValue:proof.sparkValue,"
           "liftPoint:proof.liftPoint,liftValue:proof.liftValue})", "CONSTRAINTS"], "claim arguments")
    matches(outer, outer.body[-1], "returnClaimed(claimed)")
    claim = d.functions[GROUPED + "claim"]
    claim.call(claim.body[1], "LeanVmTwoCommitmentExecution.validateTwoCommitmentConfig")
    # Not in the model, which accepts more: this call only rejects. It refuses a generator
    # that is no field element (as Codec.field does on decoding), the low bits of a domain
    # size (Abi.Round.params drops them) and the two fields of the final round that
    # Abi.Program.normalized clears.
    matches(claim, claim.body[2], "Whir.validateConfig(config.whir)")
    claim.call(claim.body[3], "LeanVmTwoCommitmentExecution.validateFixedProgramPublicMemory")
    claim.call(claim.body[4], "KoalaBearExt5.validatePacked")
    matches(claim, claim.body[5], "Transcript.Statememorystate=Transcript.initialize(config.capacity)")
    matches(claim, claim.body[8], "uint256regionLog=Poly.log2(publicMemory.length)")
    matches(claim, claim.body[12], "header[1]=publicMemoryOffset")
    matches(claim, claim.body[13], "header[2]=publicMemory.length")
    matches(claim, claim.body[19], "Grouped.Layoutmemoryl=Grouped.layoutOf(dimensions,"
                                  "config.bytecodeLog,config.whir.variables)")
    first = next(i for i, s in enumerate(claim.body) if claim.calls(s, TRANSCRIPT + "readBase"))
    steps = [claim_step(claim, s, offset) for s in claim.body[first:]]
    rounds = d.functions[WHIR + "threeCommitmentRounds"]
    rounds.call(rounds.ast, TRANSCRIPT + "finish")
    end = d.functions[TRANSCRIPT + "finish"]
    check(require(end, end.body[0]) == "state.offset==transcript.length" and
          any(require(rounds, s) == "cursor.offset==openings.length" for s in rounds.body
              if s["nodeType"] == "ExpressionStatement" and rounds.calls(s, "require")),
          "missing transcript or openings exhaustion")
    return f"""def publicStatements (p : Abi.Program) (b : Submission) (publicPoint regionPoint : List EF) :
    List SparseStatement :=
  let info := publicNodeInfo p b
  [{{ totalNumVariables := p.root.whir.variables, point := publicPoint,
     values := [(0, dotProduct (evalEq publicPoint) (b.applicationRoot.map EF.ofBase))] }},
   {{ totalNumVariables := p.root.whir.variables, point := regionPoint,
     values := [({offset} >>> Nat.log2 info.length,
       dotProduct (evalEq regionPoint) (info.map EF.ofBase))] }}]

def start (p : Abi.Program) (b : Submission) : State where
  tr := {{
    input := {json.dumps(domain)}.toUTF8.toList ++ p.root.capacity.flatMap leBytes
    output := []
    remaining := 0
    transcript := b.transcript
    offset := 0
    openings := [] }}
  bytes := b.openings

def observeInput (p : Abi.Program) (b : Submission) : Action Unit := do
  {block(observations(claim, offset))}

def claim (hash : Hash) (p : Abi.Program) (b : Submission) : Action Claimed := do
  {block(steps)}
  pure ⟨⟨primary, secondary, helper⟩, d, slots, point, beta,
    publicStatements p b publicPoint regionPoint⟩

def claimProof (hash : Hash) (p : Abi.Program) (b : Submission) : Action Claimed := do
  let dimensions := p.fixedPrograms.programDimensions
  expect (b.spark.1.length == dimensions.getD 0 0 && b.lift.1.length == dimensions.getD 1 0)
  expect (b.applicationRoot.length == 8)
  expect ((publicNodeInfo p b).length == {size})
  expect (p.fixedPrograms.valid p.root.whir.variables)
  expect (checkMemory p b)
  expect (p.root.bytecodeLog + 6 ≤ p.root.whir.variables)
  observeInput p b
  claim hash p b

def openClaim (hash : Hash) (p : Abi.Program) (b : Submission) (c : Claimed) : Action Unit := do
  {block(opening(d))}

def run (hash : Hash) (p delegated : Abi.Program) (b : Submission) : Action Unit := do
  {block(verify(d))}

def finished (s : State) : Bool :=
  s.tr.offset == s.tr.transcript.size && s.bytes.isEmpty"""


def forwarding(d: Deployment) -> str:
    f = d.functions[TERMINAL + "claimProof"]
    target, selector, assembly = f.body
    check(f.compact(target) == "addresstarget=address(EXECUTION_CLAIMS)" and
          f.compact(selector) == "bytes4selector=ILeanVmExecutionClaims.claimProof.selector",
          "unexpected claims callee")
    start, tag, left, right, copy, call = assembly["AST"]["statements"][:6]
    check(f.compact(start) == "letraw:=mload(0x40)" and f.compact(tag) == "mstore(raw,selector)",
          "unexpected claims selector store")
    words = []
    for slot, s in enumerate((left, right)):
        match = re.fullmatch(r"mstore\(add\(raw,(\d+)\),add\((\d+),(\w+)\)\)", f.compact(s))
        if not match or int(match[1]) != 4 + 32 * slot:
            raise f.error(s, "unexpected forward pointer store")
        param = {"pinned": "program", "proof": "proofPtr"}[match[3]]
        words.append(f"beOfNat 32 ({match[2]} + {param})")
    check(f.compact(copy) == "calldatacopy(add(raw,68),0,calldatasize())" and
          f.compact(call["condition"]) ==
          "iszero(staticcall(gas(),target,raw,add(68,calldatasize()),0,0))" and
          call["body"]["statements"][-1]["expression"]["functionName"]["name"] == "revert",
          "unexpected claimProof calldata or error forwarding")
    return f"""/-- The private helper copies the entire call after the new 68-byte head. -/
def claimHead (program proofPtr : Nat) : ByteArray :=
  ⟨(claimSelector ++ {' ++ '.join(words)}).toArray⟩

def forward (data : ByteArray) : Option ByteArray := do
  guard ((← bytes data 0 4) == selector)
  let p ← offset data 4 0
  let q ← offset data 4 1
  pure (claimHead p q ++ data)

def claimProof (message : ByteArray) : Option RawProof := do
  guard ((← bytes message 0 4) == claimSelector)
  let _ ← offset message 4 0
  proofAt message (← offset message 4 1)"""


def abi(d: Deployment) -> str:
    selector = bytes.fromhex(d.selectors[TERMINAL + "verify"])
    claims = bytes.fromhex(d.selectors[CLAIMS + "claimProof"])
    _, readers = abi_shapes(d)
    args = d.functions[TERMINAL + "verify"].ast["parameters"]["parameters"]
    params = [p["name"] for p in args]
    check(params == ["pinned", "proof"], "unexpected verify signature")
    return f"""def selector : List UInt8 := [{', '.join(f'0x{b:02x}' for b in selector)}]

def claimSelector : List UInt8 := [{', '.join(f'0x{b:02x}' for b in claims)}]

{readers}

def proof (data : ByteArray) : Option RawProof := do
  guard ((← bytes data 0 4) == selector)
  proofAt data (← offset data 4 {params.index('proof')})

{forwarding(d)}"""


def update(module: str, code: str, compare: bool) -> bool:
    path = TARGET / (module + ".lean")
    old = path.read_text()
    head, body = old.split("-- BEGIN solc (tools/gen_solidity.py)\n")
    _, tail = body.split("\n-- END solc")
    new = f"{head}-- BEGIN solc (tools/gen_solidity.py)\n{code}\n-- END solc{tail}"
    if old == new:
        return True
    if compare:
        print("".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True),
                                         str(path), "solc " + module)), file=sys.stderr)
        return False
    path.write_text(new)
    return True


def sources(d: Deployment) -> dict[str, str]:
    paths = {f.path for f in d.functions.values()}
    paths.update(("src/field/KoalaBear.sol", "src/leanvm/ILeanVmCallees.sol"))
    return {path: d.sources[path] for path in sorted(paths)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    d = Deployment.load(BASE.parent / "verifier")
    expected = json.loads(PINS.read_text())
    actual = sources(d)
    changed = [k for k in sorted(expected.keys() | actual.keys()) if expected.get(k) != actual.get(k)]
    check(not changed, "review the Lean models before updating source pins: " + ", ".join(changed))
    ok = update("Program", abi_shapes(d)[0], args.check)
    ok &= update("Input", inputs(d), args.check)
    ok &= update("Transcript", sampler(d), args.check)
    ok &= update("Layout", layout(d), args.check)
    ok &= update("Statements", statements(d), args.check)
    ok &= update("Mds", mds(d), args.check)
    ok &= update("Air", arithmetic(d) + "\n\n" + poseidon(d), args.check)
    ok &= update("Constants", constants(d), args.check)
    ok &= update("Interchange", codecs(d), args.check)
    ok &= update("BaseEq", base_eq(d), args.check)
    ok &= update("Whir", whir(d), args.check)
    ok &= update("Sumcheck", sumcheck(d), args.check)
    ok &= update("ThreeBatches", stride(d), args.check)
    ok &= update("Digest", digest(d), args.check)
    ok &= update("Execution", execution(d), args.check)
    ok &= update("Calldata", abi(d), args.check)
    print(f"solc 0.8.39: {len(d.selectors)} entry points, {len(d.functions)} reachable functions, "
          f"{len(actual)} pinned sources")
    return 0 if ok else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, IndexError, OSError) as err:
        sys.exit(f"solidity extraction failed: {err}")
