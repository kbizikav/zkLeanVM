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
    matches(f, start, "uint256pos=8")
    matches(f, end, 'require(pos==info.length,"PUBLIC_MEMORY_LAYOUT")')
    parts = {
        "for(uint256i;i<8;++i){U.put(info,pos++,capacity[i]);}": "p.liftedCapacity",
        'for(uint256i;i<8;++i){require(proof.applicationRoot[i]<MODULUS,"PUBLIC_INPUT_RANGE");'
        'U.put(info,pos++,proof.applicationRoot[i]);}': "b.applicationRoot",
    }
    for name in ("spark", "lift"):
        parts[f"for(uint256i;i<{name}.length;++i){{U.put(info,pos++,U.get({name},i));}}"] = (
            "flattenClaim b." + name)
    order = [parts[f.compact(s)] for s in copies["statements"]]
    check(d.constants[CLAIMS + "MODULUS"] == 2130706433, "unexpected public field")
    return f"""def flattenClaim (c : BClaim) : List F :=
  let xs := c.1.flatMap EF.toList ++ c.2.toList
  xs ++ List.replicate (((c.1.length + 1) * 5 + 7) / 8 * 8 - xs.length) 0

def publicNodeInfo (p : Abi.Program) (b : Submission) : List F :=
  [{header(f, "info", [tag, n])}, 0, 0, 0, 0, 0, 0].map natToF ++
    {" ++ ".join(order)}"""


def observation(d: Deployment) -> str:
    f = d.functions[CORE + "appendExtension"]
    validate, _, asm, advance = f.body
    matches(f, validate, "EF.validatePacked(value)")
    limbs(f, asm, "add(add(encoded,32),shl(5,pos))", "value")
    matches(f, advance, "unchecked{returnpos+5;}")
    f = d.functions[CORE + "twoCommitmentStatementObservation"]
    dims, padding, alloc, tag, count, length, start, *items, end = f.body
    matches(f, dims, 'require(claims.sparkPoint.length+1<=variables&&'
                     'claims.liftPoint.length+1==claims.sparkPoint.length,"FIXED_PROGRAM_CLAIM_DIM")')
    matches(f, padding, "uint256padding=variables-claims.sparkPoint.length-1")
    matches(f, alloc, "encoded=newuint256[](24+10*variables)")
    matches(f, length, "encoded[2]=encoded.length")
    matches(f, start, "uint256pos=4")
    matches(f, end, 'require(pos==encoded.length,"FIXED_PROGRAM_OBSERVATION")')
    pieces = {
        "encoded[pos++]=variables": "[natToF n]",
        "encoded[pos++]=1": "[1]",
        "encoded[pos++]=0": "[0]",
        "pos=appendExtension(encoded,pos,ONE)": "(1 : EF).toList",
        "pos=appendExtension(encoded,pos,0)": "(0 : EF).toList",
    }
    for extra, size in (("", "padding"), ("+1", "(padding + 1)")):
        pieces["for(uint256i;i<padding" + extra + ";++i){pos=appendExtension(encoded,pos,0);}"] = (
            f"(List.replicate {size} (0 : EF)).flatMap EF.toList")
    for name in ("spark", "lift"):
        point = name + "Point"
        pieces[f"uint256[]memory{point}=claims.{point}"] = ""
        pieces[f"for(uint256i;i<{point}.length;++i){{pos=appendExtension(encoded,pos,U.get({point},i));}}"] = (
            f"b.{name}.1.flatMap EF.toList")
        pieces[f"pos=appendExtension(encoded,pos,claims.{name}Value)"] = f"b.{name}.2.toList"
    body = " ++\n    ".join(filter(None, (pieces[f.compact(s)] for s in items)))
    body = body.replace("] ++\n    [", ", ")
    return f"""def observeClaims (p : Abi.Program) (b : Submission) : List F :=
  let n := p.root.whir.variables
  let padding := n - b.spark.1.length - 1
  [{header(f, "encoded", [tag, count])}, 24 + 10 * n, 0].map natToF ++
    {body}"""


def fixed(d: Deployment) -> str:
    f = d.functions[CORE + "prefixedPoint"]
    _, alloc, copies = f.body
    matches(f, alloc, "out=newuint256[](length+point.length)")
    matches(f, copies, "unchecked{for(uint256i;i<length;++i){U.put(out,i,U.get(prefix,start+i));}"
                       "for(uint256i;i<point.length;++i){U.put(out,length+i,U.get(point,i));}}")
    f = d.functions["LeanVmGroupedExecution.buildStatements"]
    length, spark, first, lift, second = f.body[10:]
    matches(f, length, "uint256sparkPrefixLength=fixedConfig.secondaryStatementPointPrefixLengths[0]")
    matches(f, spark, "uint256[]memoryspark=Core.prefixedPoint(fixedConfig.secondaryStatementPointPrefixes,"
                      "0,sparkPrefixLength,fixedClaims.sparkPoint)")
    matches(f, lift, "uint256[]memorylift=Core.prefixedPoint(fixedConfig.secondaryStatementPointPrefixes,"
                     "sparkPrefixLength,fixedConfig.secondaryStatementPointPrefixLengths[1],fixedClaims.liftPoint)")
    matches(f, first, "groups[1][0]=Whir.dense(n,spark,fixedClaims.sparkValue)")
    matches(f, second, "groups[1][1]=Whir.dense(n,lift,fixedClaims.liftValue)")
    return """def fixedClaims (p : Abi.Program) (b : Submission) : List SparseStatement :=
  let n := p.root.whir.variables
  let lengths := p.fixedPrograms.secondaryStatementPointPrefixLengths
  let bits := p.fixedPrograms.secondaryStatementPointPrefixes
  let spark := bits.take (lengths.getD 0 0) ++ b.spark.1
  let lift := (bits.drop (lengths.getD 0 0)).take (lengths.getD 1 0) ++ b.lift.1
  [{ totalNumVariables := n, point := spark, values := [(0, b.spark.2)] },
   { totalNumVariables := n, point := lift, values := [(0, b.lift.2)] }]"""


def validation(d: Deployment) -> str:
    f = d.functions[CORE + "validateTwoCommitmentConfig"]
    vals, dims, mode, layout, full, total, length, padding, a, b, count, padded, memory, point, code = f.body
    matches(f, vals, "uint256variables=config.whir.variables")
    matches(f, dims, "uint256[3]memorydimensions=twoCommitment.programDimensions")
    tests = [f.arg(s, "require", 0).replace("twoCommitment.", "") for s in (mode, layout, length, memory)]
    check(tests == [
        "modeTag==TWO_COMMITMENT_MODE_TAG&&batchingPowBits==TWO_COMMITMENT_BATCHING_POW_BITS",
        "variables!=0&&variables<256&&dimensions[0]+1<=variables&&"
        # The last term is not in the model, which accepts more. Key.program has it.
        "dimensions[1]+1==dimensions[0]&&dimensions[2]==dimensions[1]"
        "&&config.bytecodeLog+4==dimensions[2]",
        "secondaryActualDataLength==programLength&&programLength<=fullLength",
        "secondaryStatementPublicMemoryOffsets[0]==16+liftClaimPaddedLength&&"
        "secondaryStatementPublicMemoryOffsets[1]==8&&"
        "secondaryStatementPointPrefixLengths[0]==sparkPrefixLength&&"
        "secondaryStatementPointPrefixLengths[1]==liftPrefixLength&&"
        "secondaryStatementPointPrefixes.length==sparkPrefixLength+liftPrefixLength&&"
        "executionBytecodePointPrefix.length==liftPrefixLength"], "unexpected fixed program checks")
    matches(f, full, "uint256fullLength=uint256(1)<<variables")
    matches(f, total, "uint256programLength=(uint256(1)<<dimensions[0])+(uint256(1)<<dimensions[1])"
            "+(uint256(1)<<dimensions[2])")
    matches(f, padding, "uint256padding=variables-dimensions[0]-1")
    matches(f, a, "uint256sparkPrefixLength=padding+1")
    matches(f, b, "uint256liftPrefixLength=padding+2")
    matches(f, count, "uint256liftClaimLength=(dimensions[1]+1)*5")
    matches(f, padded, "uint256liftClaimPaddedLength=(liftClaimLength+7)&~uint256(7)")
    matches(f, point, "for(uint256i;i<twoCommitment.secondaryStatementPointPrefixes.length;++i){"
            "uint256expected=i==sparkPrefixLength+padding?ONE:0;"
            'require(twoCommitment.secondaryStatementPointPrefixes[i]==expected,"TWO_COMMITMENT_MEMORY");}')
    matches(f, code, "for(uint256i;i<liftPrefixLength;++i){require("
            'twoCommitment.executionBytecodePointPrefix[i]==(i<padding?0:ONE),"TWO_COMMITMENT_MEMORY");}')
    f = d.functions[CORE + "validateFixedProgramPublicMemory"]
    for i, name in enumerate(("spark", "lift")):
        start, fields, each, value = f.body[4*i:4*i+4]
        matches(f, start, ("uint256" if i == 0 else "") +
                f"pos=twoCommitment.secondaryStatementPublicMemoryOffsets[{i}]")
        matches(f, fields, f"uint256[]memory{name}Point=claims.{name}Point")
        matches(f, each, f"for(uint256i;i<{name}Point.length;++i){{"
                f"pos=matchPublicMemoryExtension(publicMemory,pos,U.get({name}Point,i));}}")
        matches(f, value, f"matchPublicMemoryExtension(publicMemory,pos,claims.{name}Value)")
    f = d.functions[CORE + "matchPublicMemoryExtension"]
    matches(f, f.body[0], 'unchecked{require(pos<=publicMemory.length&&5<=publicMemory.length-pos,'
            '"FIXED_PROGRAM_MEMORY");for(uint256i;i<5;++i){uint256coefficient=(value>>(224-32*i))&0xffffffff;'
            'require(U.get(publicMemory,pos++)==coefficient,"FIXED_PROGRAM_MEMORY");}}')
    matches(f, f.body[1], "returnpos")
    return f"""def Abi.FixedPrograms.valid (f : Abi.FixedPrograms) (n : Nat) : Bool :=
  match f.programDimensions with
  | [spark, lift, code] =>
    f.modeTag == {d.constants[CORE + "TWO_COMMITMENT_MODE_TAG"]:#x} &&
    f.batchingPowBits == {d.constants[CORE + "TWO_COMMITMENT_BATCHING_POW_BITS"]} &&
    n != 0 && n < 256 && spark + 1 ≤ n && lift + 1 == spark && code == lift &&
    let total := (1 <<< spark) + (1 <<< lift) + (1 <<< code)
    let pad := n - spark - 1
    let a := pad + 1
    let b := pad + 2
    let cells := ((lift + 1) * 5 + 7) / 8 * 8
    f.secondaryActualDataLength == total && total ≤ 1 <<< n &&
    f.secondaryStatementPublicMemoryOffsets == [16 + cells, 8] &&
    f.secondaryStatementPointPrefixLengths == [a, b] &&
    f.secondaryStatementPointPrefixes == ((List.range (a+b)).map fun i =>
      if i == a + pad then 1 else 0) &&
    f.executionBytecodePointPrefix == ((List.range b).map fun i => if i < pad then 0 else 1)
  | _ => false

def checkMemory (p : Abi.Program) (b : Submission) : Bool :=
  let info := publicNodeInfo p b
  let offsets := p.fixedPrograms.secondaryStatementPublicMemoryOffsets
  let check := fun (i : Nat) (c : BClaim) =>
    ((c.1 ++ [c.2]).flatMap EF.toList).isPrefixOf (info.drop (offsets.getD i 0))
  check 0 b.spark && check 1 b.lift"""


def inputs(d: Deployment) -> str:
    return "\n\n".join([public_memory(d), observation(d), fixed(d), validation(d)])
