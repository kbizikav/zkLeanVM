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
from solidity_whir import sumcheck, whir
from solidity_ast import Deployment, Function, Node, check, nodes

TARGET = BASE / "ZkSolidity"
PINS = BASE / "tools" / "solidity-sources.json"
TRANSCRIPT = "LeanVmTranscript."
WHIR = "LeanVmWhir."
GROUPED = "LeanVmGroupedExecution."
TERMINAL = "LeanVmGroupedTerminalVerifier."
CLAIMS = "LeanVmExecutionClaims."


def literal(n: Node) -> str:
    if n.get("kind") == "typeConversion" and n["typeDescriptions"]["typeString"] == "uint256":
        n, = n["arguments"]
    check(n.get("kind") == "number", "expected a numeric literal")
    value = n["value"].replace("_", "")
    check(re.fullmatch(r"0x[a-fA-F0-9]+|[0-9]+", value) is not None, f"bad number {value}")
    return value


def assignment(f: Function, s: Node) -> str:
    if s["nodeType"] == "VariableDeclarationStatement":
        return ",".join(n["name"] for n in s["declarations"])
    e = s["expression"]
    return f.compact(e["leftHandSide"]) if e["nodeType"] == "Assignment" else ""


def arguments(f: Function, s: Node, name: str) -> list[str]:
    return [f.compact(a) for a in f.call(s, name)["arguments"]]


def require(f: Function, s: Node) -> str:
    call = f.call(s, "require")
    check(s["expression"] == call, f"{f.name}: require must be unconditional")
    return f.compact(call["arguments"][0])


def draw(f: Function, s: Node) -> str | None:
    names = {"l.maximum": "d.maximum", "regionLog": "(Nat.log2 (publicNodeInfo k b).length)",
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
            check(arguments(f, s, TRANSCRIPT + op) == ["transcript", "batchingPowBits"],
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


def claim_step(f: Function, s: Node, offset: int) -> str:
    if (line := draw(f, s)) is not None:
        return line
    if f.calls(s, TRANSCRIPT + "digest") and f.calls(s, TRANSCRIPT + "readBase"):
        check(arguments(f, s, TRANSCRIPT + "readBase") == ["transcript", "8"], "digest width")
        root = {"claimed.roots[0]": "primary", "claimed.roots[1]": "secondary",
                "claimed.roots[2]": "helper"}[assignment(f, s)]
        return f"let {root} ← readDigest"
    if f.calls(s, TRANSCRIPT + "readBase"):
        n = literal(f.call(s, TRANSCRIPT + "readBase")["arguments"][1])
        return f"let dims ← read {n}\n  let d := Dimensions.read k.bytecodeLog dims"
    if f.calls(s, "require"):
        return {
            "dimensions[0]==config.rate": "expect (d.rate == k.cfg.logInvRate)",
            "publicMemoryOffset<=memorySize&&publicMemory.length<=memorySize-publicMemoryOffset":
                f"expect ({offset} ≤ memorySize && (publicNodeInfo k b).length ≤ memorySize - {offset})",
            "claimed.roots[1]==Transcript.digest(root)": "expect (secondary == k.fixedRoot)",
            "evaluate(constraints,l,claims,challenges,point)==value":
                "let challenges : Grouped.Challenges := ⟨gamma, betaEq, equality, alpha, balance⟩\n"
                "  expect (Grouped.evaluate d rows challenges point == some value)",
            "fixedBytecodeValue==claims.values[1][0]": "expect ((slots[1]?.bind List.head?) == some b.rootValue)",
        }[require(f, s)]
    if f.calls(s, "LeanVmPolynomial.sumcheck"):
        args = arguments(f, s, "LeanVmPolynomial.sumcheck")
        check(args[:2] == ["state", "transcript"] and args[3] == "l.maximum", "sumcheck input")
        return f"let (point, value) ← Polynomial.sumcheck hash {args[2]} d.maximum {args[4]} {args[5]}"
    if f.calls(s, TRANSCRIPT + "readExtension"):
        check(s["nodeType"] == "ForStatement" and f.compact(s) ==
              "for(uint256i;i<5;++i){uint256kind=l.order[i];uint256h=l.heights[kind];"
              "claims.values[kind]=state.readExtension(transcript,Grouped.claimCount(kind));"
              "claims.points[kind]=Poly.reverse(Poly.slice(point,point.length-h,h));}",
              "expected both arrays indexed by kind")
        return ("let values ← readClaims d\n  let slots := storeClaims d values\n"
                "  let rows := orderedClaims d slots")
    if f.calls(s, "LeanVmGroupedLogUp.layout"):
        return "expect (d.valid k.cfg.numVariables)"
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
        "claimed.state=state", "claimed.layout=l", "claimed.claims=claims", "claimed.beta=beta",
    } or f.calls(s, "LeanVmPackedPolynomial.evaluateBaseHypercube"):
        return ""
    raise f.error(s, "unhandled claim operation")


def observations(f: Function, offset: int) -> list[str]:
    lines = ["let info := publicNodeInfo k b"]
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
            arg, = arguments(f, s, TRANSCRIPT + "observe")
            if arg == "publicMemory":
                lines.append("observe info")
            else:
                f.call(s, "LeanVmTwoCommitmentExecution.twoCommitmentStatementObservation")
                lines.append("observe (observeClaims k b)")
    return lines


def opening(d: Deployment) -> list[str]:
    build = d.functions[GROUPED + "buildStatements"]
    count = literal(build.body[1]["expression"]["rightHandSide"]["arguments"][0])
    rounds = d.functions["LeanVmWhirRounds.verify"]
    check(len(rounds.body) == 1 and arguments(rounds, rounds.body[0], WHIR + "threeCommitmentRounds")
          == ["state", "transcript", "openings", "config", "roots", "target", "polynomialRandomness"],
          "WHIR round forwarding")
    f = d.functions[GROUPED + "open"]
    lines = []
    for s in f.body:
        if f.calls(s, GROUPED + "buildStatements"):
            lines += ["let groups := Statements.build c.dims k.cfg.numVariables c.rows c.point c.beta",
                      "  c.initial (fixedClaims k b)", f"expect (groups.execution.length == {count})"]
        elif f.calls(s, WHIR + "beginThreeCommitments"):
            work = literal(f.call(s, WHIR + "beginThreeCommitments")["arguments"][3])
            lines.append(f"let initial ← Whir.beginThree hash k.cfg {work} groups")
        elif f.calls(s, "ILeanVmWhirRounds.verify"):
            check(arguments(f, s, "ILeanVmWhirRounds.verify") ==
                  ["transcript", "openings", "claimed.state", "config.whir", "claimed.roots",
                   "initial.target", "initial.polynomialRandomness"], "unexpected rounds arguments")
            lines.append("let reduced ← Whir.threeCommitmentRounds hash k.cfg c.roots initial.target initial.lambda")
        elif f.calls(s, WHIR + "finishThreeCommitments"):
            check(arguments(f, s, WHIR + "finishThreeCommitments") ==
                  ["initial", "groups", "reduced"], "unexpected final check")
            lines.append("Whir.finishThree initial groups reduced")
        else:
            raise f.error(s, "unhandled open operation")
    return lines


def verify(d: Deployment) -> list[str]:
    f = d.functions[TERMINAL + "verify"]
    lines = []
    for s in f.body:
        if f.calls(s, TERMINAL + "claimProof"):
            check(arguments(f, s, TERMINAL + "claimProof") == ["pinned", "proof"], "claim arguments")
            lines.append("let claimed ← claimProof hash k b")
        elif f.calls(s, GROUPED + "open"):
            check(arguments(f, s, GROUPED + "open") == [
                "proof.transcript", "proof.openings", "program.root", "program.fixedPrograms",
                "claims", "claimed", "WHIR_ROUNDS"], "open arguments")
            lines.append("openClaim hash k b claimed")
        elif f.calls(s, "LeanVmTwoCommitmentExecution.FixedProgramClaims"):
            call = f.call(s, "LeanVmTwoCommitmentExecution.FixedProgramClaims")
            check([f.compact(a) for a in call["arguments"]] == ["proof." + n for n in call["names"]],
                  "fixed claims must be those of the proof")
        elif f.compact(s) not in {"Programmemoryprogram=pinned", "returnkeccak256(abi.encode(program))"}:
            raise f.error(s, "unhandled verify operation")
    return lines


def block(lines: list[str]) -> str:
    return "\n  ".join(line for line in lines if line)


def execution(d: Deployment) -> str:
    init = d.functions[TRANSCRIPT + "initialize"]
    domain, = [x["value"] for x in nodes(init.body[0]) if x.get("kind") == "string"]
    outer = d.functions[CLAIMS + "claimProof"]
    offset = d.constants[CLAIMS + "PUBLIC_MEMORY_OFFSET"]
    size = d.constants[CLAIMS + "PUBLIC_MEMORY_LENGTH"]
    check(require(outer, outer.body[0]) ==
          "proof.sparkPoint.length==program.fixedPrograms.programDimensions[0]&&"
          "proof.liftPoint.length==program.fixedPrograms.programDimensions[1]" and
          require(outer, outer.body[2]) == "info.length==PUBLIC_MEMORY_LENGTH",
          "unexpected statement dimension check")
    check(arguments(outer, outer.body[3], GROUPED + "claim")[:7] ==
          ["proof.transcript", "proof.applicationRoot", "program.root", "proof.rootValue",
           "info", "PUBLIC_MEMORY_OFFSET", "program.fixedPrograms"], "claim arguments")
    outer.call(outer.body[-1], CLAIMS + "returnClaimed")
    claim = d.functions[GROUPED + "claim"]
    claim.call(claim.body[1], "LeanVmTwoCommitmentExecution.validateTwoCommitmentConfig")
    claim.call(claim.body[2], "LeanVmTwoCommitmentExecution.validateFixedProgramPublicMemory")
    claim.call(claim.body[3], "KoalaBearExt5.validatePacked")
    claim.call(claim.body[4], TRANSCRIPT + "initialize")
    first = next(i for i, s in enumerate(claim.body) if claim.calls(s, TRANSCRIPT + "readBase"))
    steps = [claim_step(claim, s, offset) for s in claim.body[first:]]
    rounds = d.functions[WHIR + "threeCommitmentRounds"]
    rounds.call(rounds.ast, TRANSCRIPT + "finish")
    end = d.functions[TRANSCRIPT + "finish"]
    check(require(end, end.body[0]) == "state.offset==transcript.length" and
          any(require(rounds, s) == "cursor.offset==openings.length" for s in rounds.body
              if s["nodeType"] == "ExpressionStatement" and rounds.calls(s, "require")),
          "missing transcript or openings exhaustion")
    return f"""def start (k : Key) (b : Submission) : State where
  tr := {{
    input := {json.dumps(domain)}.toUTF8.toList ++ k.initialCapacity.flatMap leBytes
    output := []
    remaining := 0
    transcript := b.transcript
    offset := 0
    openings := [] }}
  bytes := b.openings

def observeInput (k : Key) (b : Submission) : Action Unit := do
  {block(observations(claim, offset))}

def claim (hash : Hash) (k : Key) (b : Submission) : Action Claimed := do
  {block(steps)}
  pure ⟨⟨primary, secondary, helper⟩, d, slots, point, beta,
    publicStatements k b publicPoint regionPoint⟩

def claimProof (hash : Hash) (k : Key) (b : Submission) : Action Claimed := do
  expect (b.spark.1.length == k.bytecodeLog + 5 && b.lift.1.length == k.bytecodeLog + 4)
  expect (b.applicationRoot.length == 8)
  expect ((publicNodeInfo k b).length == {size})
  expect (k.bytecodeLog + 6 ≤ k.cfg.numVariables)
  observeInput k b
  claim hash k b

def openClaim (hash : Hash) (k : Key) (b : Submission) (c : Claimed) : Action Unit := do
  {block(opening(d))}

def run (hash : Hash) (k : Key) (b : Submission) : Action Unit := do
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
    fields = []
    slot = 0
    for field in d.layouts[TERMINAL + "Proof"]:
        ty, name = field.split()
        width = 1
        if ty == "bytes":
            value = f"bytesAt data p {slot}"
        elif ty == "uint256[]":
            value = f"arrayAt data p {slot}"
        elif ty == "uint256":
            value = f"word data p {slot}"
        elif m := re.fullmatch(r"uint256\[(\d+)\]", ty):
            width = int(m[1])
            value = f"words data p {slot} {width}"
        else:
            raise ValueError(f"unsupported ABI field {field}")
        fields.append(f"  {name} := ← {value}")
        slot += width
    args = d.functions[TERMINAL + "verify"].ast["parameters"]["parameters"]
    params = [p["name"] for p in args]
    check(params == ["pinned", "proof"], "unexpected verify signature")
    return f"""def selector : List UInt8 := [{', '.join(f'0x{b:02x}' for b in selector)}]

def claimSelector : List UInt8 := [{', '.join(f'0x{b:02x}' for b in claims)}]

def proofAt (data : ByteArray) (p : Nat) : Option RawProof := do
  pure {{
  {block(fields)} }}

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
    ok = update("Air", arithmetic(d), args.check)
    ok &= update("Constants", constants(d), args.check)
    ok &= update("Interchange", codecs(d), args.check)
    ok &= update("Whir", whir(d), args.check)
    ok &= update("Sumcheck", sumcheck(d), args.check)
    ok &= update("ThreeBatches", stride(d), args.check)
    ok &= update("Execution", execution(d), args.check)
    ok &= update("Calldata", abi(d), args.check)
    print(f"solc 0.8.28: {len(d.selectors)} entry points, {len(d.functions)} reachable functions, "
          f"{len(actual)} pinned sources")
    return 0 if ok else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, IndexError, OSError) as err:
        sys.exit(f"solidity extraction failed: {err}")
