"""Lower the two interleaved claims and check WHIR statement destinations."""

from __future__ import annotations

from solidity_ast import Deployment, Function, Node, check, loop, matches
from solidity_layout import expression

GROUPED = "LeanVmGroupedExecution."


def columns(f: Function, branch: Node) -> tuple[str, str, str, str]:
    matches(f, branch["condition"], "kind==0")
    alloc, select, write = branch["trueBody"]["statements"]
    matches(f, alloc, "uint256[]memoryselectors=newuint256[](16)")
    first, second = loop(f, select, "8", "j")
    entries = []
    for stmt, index in ((first, "2*j"), (second, "2*j+1")):
        assign = stmt["expression"]
        matches(f, assign["leftHandSide"], "selectors[" + index + "]")
        check(assign["operator"] == "=", "memory selector must be assigned")
        entries.append(expression(f, assign["rightHandSide"], {"j": "j"}))
    matches(f, write, "groups[0][pos++]=Whir.Statement(n,point,selectors,Poly.slice(values,0,16),false)")
    code = branch["falseBody"]
    matches(f, code["condition"], "kind==1")
    check(not code.get("falseBody"), "additional slice")
    acc, instructions, split, write, alloc, prefix, suffix, offset, dim, fixed = code["trueBody"]["statements"]
    matches(f, acc, "uint256[]memoryacc=newuint256[](8)")
    matches(f, instructions, "uint256[]memoryinstructions=newuint256[](8)")
    inst, mul = loop(f, split, "8", "j")
    for stmt, dest in ((inst, "instructions"), (mul, "acc")):
        assign = stmt["expression"]
        matches(f, assign["leftHandSide"], dest + "[j]")
        check(assign["operator"] == "=", "bytecode claim must be assigned")
        src = assign["rightHandSide"]
        matches(f, src["baseExpression"], "values")
        entries.append(expression(f, src["indexExpression"], {"j": "j"}))
    matches(f, write, "groups[0][pos++]=Whir.Statement(n,point,consecutive((uint256(2)<<l.memoryLog)>>h,8),acc,false)")
    matches(f, alloc, "uint256[]memoryfixedPoint=newuint256[](h+4)")
    matches(f, prefix, "for(uint256j;j<h;++j){fixedPoint[j]=point[j];}")
    matches(f, suffix, "for(uint256j;j<4;++j){fixedPoint[h+j]=beta[j];}")
    matches(f, offset, "uint256fixedOffset=uint256(3)<<(l.bytecodeLog+4)")
    matches(f, dim, 'require(l.bytecodeLog+6<=n,"GROUPED_FIXED_DIM")')
    matches(f, fixed, "groups[1][2]=Whir.Statement(n,fixedPoint,consecutive(fixedOffset>>(h+4),8),instructions,false)")
    return entries[0], entries[1], entries[2], entries[3]


def statements(d: Deployment) -> str:
    f = d.functions[GROUPED + "consecutive"]
    alloc, _, fill = f.body
    matches(f, alloc, "out=newuint256[](count)")
    matches(f, fill, "unchecked{for(uint256i;i<count;++i){U.put(out,i,start+i);}}")
    f = d.functions[GROUPED + "single"]
    alloc, fill = f.body
    matches(f, alloc, "out=newuint256[](1)")
    matches(f, fill, "out[0]=value")
    f = d.functions[GROUPED + "buildStatements"]
    n, execution, fixed, helpers, public, region, cursor, claims, tables, end = f.body[:10]
    matches(f, n, "uint256n=l.variables")
    matches(f, execution, "groups[0]=newWhir.Statement[](11)")
    matches(f, fixed, "groups[1]=newWhir.Statement[](3)")
    matches(f, helpers, "groups[2]=newWhir.Statement[](5)")
    matches(f, public, "groups[0][0]=publicStatement")
    matches(f, region, "groups[0][1]=regionStatement")
    matches(f, cursor, "uint256pos=2")
    kind, height, point, values, branch, helper = loop(f, claims, "5")
    matches(f, kind, "uint256kind=l.order[i]")
    matches(f, height, "uint256h=l.heights[kind]")
    matches(f, point, "uint256[]memorypoint=claims.points[kind]")
    matches(f, values, "uint256[]memoryvalues=claims.values[kind]")
    low, high, inst, acc = columns(f, branch)
    matches(f, helper, "groups[2][i]=Whir.Statement(n,point,consecutive(l.helperOffsets[kind]>>h,"
                       "5*Grouped.groups(kind)),Poly.slice(values,Grouped.helperStart(kind),"
                       "5*Grouped.groups(kind)),false)")
    kind, height, base, boundary, count, width, shifted, row = loop(f, tables, "3", "table")
    matches(f, kind, "uint256kind=table+2")
    matches(f, height, "uint256h=l.heights[kind]")
    matches(f, base, "uint256base=l.tableOffsets[table]>>h")
    matches(f, boundary, "if(table==0){for(uint256boundary;boundary<2;++boundary){"
            "groups[0][pos++]=Whir.Statement(n,newuint256[](0),single(l.tableOffsets[0]+"
            "(boundary==0?0:(uint256(1)<<h)-1)),single(EF.fromBase(boundary==0?0:endingPc)),false);}}")
    matches(f, count, "uint256count=Grouped.columns(table)")
    matches(f, width, "uint256shifted=Grouped.shifts(table)")
    matches(f, shifted, "if(shifted!=0){groups[0][pos++]=Whir.Statement(n,claims.points[kind],"
            "consecutive(base,shifted),Poly.slice(claims.values[kind],count+5*Grouped.groups(kind),shifted),true);}")
    matches(f, row, "groups[0][pos++]=Whir.Statement(n,claims.points[kind],consecutive(base,count),"
            "Poly.slice(claims.values[kind],0,count),false)")
    matches(f, end, 'require(pos==groups[0].length,"GROUPED_STATEMENTS")')
    return f"""def slice (n memoryLog : Nat) (point : List EF) (c : Claim) : Option SparseStatement :=
  let h := c.1.logRows
  let p := pointAt point h
  if c.1.kind = 0 then
    some {{ totalNumVariables := n, point := p, values := (List.range 8).flatMap fun j =>
      [({low}, c.2.getD (2*j) 0), ({high}, c.2.getD (2*j+1) 0)] }}
  else if c.1.kind = 1 then
    let start := (2 <<< memoryLog) >>> h
    some {{ totalNumVariables := n, point := p, values := (List.range 8).map fun j =>
      (start + j, c.2.getD ({acc}) 0) }}
  else none

def instruction (n code : Nat) (point beta : List EF) (c : Claim) : Option SparseStatement :=
  if c.1.kind = 1 then
    let h := c.1.logRows
    let start := (3 <<< (code + 4)) >>> (h + 4)
    some {{ totalNumVariables := n, point := pointAt point h ++ beta,
           values := (List.range 8).map fun j => (start + j, c.2.getD ({inst}) 0) }}
  else none"""
