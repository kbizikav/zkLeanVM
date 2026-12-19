"""Read both public claim encodings, including the stores of the five limbs."""

from __future__ import annotations

from solidity_ast import Deployment, Function, Node, check, literal, matches

CLAIMS = "LeanVmExecutionClaims."
CORE = "LeanVmTwoCommitmentExecution."


def limbs(f: Function, asm: Node, base: str, value: str) -> None:
    init, *stores = asm["AST"]["statements"]
    matches(f, init, "letdestination:=" + base)
    check(len(stores) == 5, f"{f.name}: expected five limbs")
    for i, store in enumerate(stores):
        addr = f"add(destination,{32*i})" if i else "destination"
        part = f"shr({224-32*i},{value})"
        if i:
            part = f"and({part},0xffffffff)"
        matches(f, store, f"mstore({addr},{part})")


def header(f: Function, name: str, slots: list[Node]) -> str:
    words = []
    for i, slot in enumerate(slots):
        value = literal(slot["expression"]["rightHandSide"])
        matches(f, slot, f"{name}[{i}]=" + f.compact(slot["expression"]["rightHandSide"]))
        words.append(value)
    return ", ".join(words)


def public_memory(d: Deployment) -> str:
    f = d.functions[CLAIMS + "flattenClaim"]
    count, allocate, loop = f.body
    matches(f, count, "uint256count=(point.length+1)*5")
    matches(f, allocate, "fields=newuint256[]((count+7)&~uint256(7))")
    matches(f, loop["initializationExpression"], "uint256i")
    matches(f, loop["condition"], "i<=point.length")
    init, load, validate, asm, inc = loop["body"]["statements"]
    matches(f, init, "uint256element=value")
    matches(f, load, 'if(i!=point.length){assembly("memory-safe"){'
                     'element:=calldataload(add(point.offset,shl(5,i)))}}')
    matches(f, validate, "EF.validatePacked(element)")
    limbs(f, asm, "add(add(fields,32),mul(i,160))", "element")
    matches(f, inc, "unchecked{++i;}")
    f = d.functions[CLAIMS + "publicNodeInfo"]
    spark, lift, alloc, tag, n, start, copies, end = f.body
    matches(f, spark, "uint256[]memoryspark=flattenClaim(proof.sparkPoint,proof.sparkValue)")
    matches(f, lift, "uint256[]memorylift=flattenClaim(proof.liftPoint,proof.liftValue)")
    matches(f, alloc, "info=newuint256[](24+spark.length+lift.length)")
    matches(f, start, "uint256at=8")
    matches(f, end, 'require(at==info.length,"PUBLIC_MEMORY_LAYOUT")')
    parts = {
        "for(uint256i;i<8;++i){U.put(info,at++,capacity[i]);}": "k.liftedCapacity",
        'for(uint256i;i<8;++i){require(proof.applicationRoot[i]<MODULUS,"PUBLIC_INPUT_RANGE");'
        'U.put(info,at++,proof.applicationRoot[i]);}': "b.applicationRoot",
    }
    for name in ("spark", "lift"):
        parts[f"for(uint256i;i<{name}.length;++i){{U.put(info,at++,U.at({name},i));}}"] = (
            "flattenClaim b." + name)
    order = [parts[f.compact(s)] for s in copies["statements"]]
    check(d.constants[CLAIMS + "MODULUS"] == 2130706433, "unexpected public field")
    return f"""def flattenClaim (c : BClaim) : List F :=
  let xs := c.1.flatMap EF.toList ++ c.2.toList
  xs ++ List.replicate (((c.1.length + 1) * 5 + 7) / 8 * 8 - xs.length) 0

def publicNodeInfo (k : Key) (b : Submission) : List F :=
  [{header(f, "info", [tag, n])}, 0, 0, 0, 0, 0, 0].map natToF ++
    {" ++ ".join(order)}"""


def observation(d: Deployment) -> str:
    f = d.functions[CORE + "appendExtension"]
    validate, _, asm, advance = f.body
    matches(f, validate, "EF.validatePacked(value)")
    limbs(f, asm, "add(add(encoded,32),shl(5,at))", "value")
    matches(f, advance, "unchecked{returnat+5;}")
    f = d.functions[CORE + "twoCommitmentStatementObservation"]
    dims, padding, alloc, tag, count, length, start, *items, end = f.body
    matches(f, dims, 'require(claims.sparkPoint.length+1<=variables&&'
                     'claims.liftPoint.length+1==claims.sparkPoint.length,"FIXED_PROGRAM_CLAIM_DIM")')
    matches(f, padding, "uint256padding=variables-claims.sparkPoint.length-1")
    matches(f, alloc, "encoded=newuint256[](24+10*variables)")
    matches(f, length, "encoded[2]=encoded.length")
    matches(f, start, "uint256at=4")
    matches(f, end, 'require(at==encoded.length,"FIXED_PROGRAM_OBSERVATION")')
    pieces = {
        "encoded[at++]=variables": "[natToF n]",
        "encoded[at++]=1": "[1]",
        "encoded[at++]=0": "[0]",
        "at=appendExtension(encoded,at,ONE)": "(1 : EF).toList",
        "at=appendExtension(encoded,at,0)": "(0 : EF).toList",
    }
    for extra, size in (("", "padding"), ("+1", "(padding + 1)")):
        pieces["for(uint256i;i<padding" + extra + ";++i){at=appendExtension(encoded,at,0);}"] = (
            f"(List.replicate {size} (0 : EF)).flatMap EF.toList")
    for name in ("spark", "lift"):
        point = name + "Point"
        pieces[f"uint256[]memory{point}=claims.{point}"] = ""
        pieces[f"for(uint256i;i<{point}.length;++i){{at=appendExtension(encoded,at,U.at({point},i));}}"] = (
            f"b.{name}.1.flatMap EF.toList")
        pieces[f"at=appendExtension(encoded,at,claims.{name}Value)"] = f"b.{name}.2.toList"
    body = " ++\n    ".join(filter(None, (pieces[f.compact(s)] for s in items)))
    body = body.replace("] ++\n    [", ", ")
    return f"""def observeClaims (k : Key) (b : Submission) : List F :=
  let n := k.cfg.numVariables
  let padding := n - b.spark.1.length - 1
  [{header(f, "encoded", [tag, count])}, 24 + 10 * n, 0].map natToF ++
    {body}"""


def inputs(d: Deployment) -> str:
    return public_memory(d) + "\n\n" + observation(d)
