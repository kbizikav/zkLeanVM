"""Project the one- and three-column frontier loops to Merkle.level."""

from __future__ import annotations

import re

from solidity_ast import Deployment, Function, Node, check

MERKLE = "LeanVmMerkle."


def branch(f: Function, body: list[Node], lanes: int, side: str) -> None:
    # Mutating 'read' and 'lastCursor' before hashing is allowed: a hash
    # reads its two words from scratch, never directly from the frontier.
    stride = 32 * (lanes + 1)
    read, cursor = 0, 0
    scratch: dict[str, str] = {}
    hashes = []
    for s in body:
        text = f.compact(s)
        if m := re.fullmatch(r"mstore\(h([LR]),mload\(add\(read,(\d+)\)\)\)", text):
            scratch[m[1]] = str(read + int(m[2]))
        elif m := re.fullmatch(r"calldatacopy\(h([LR]),(.+),30\)", text):
            check(cursor == 0, "advanced sibling cursor before copying")
            scratch[m[1]] = m[2]
        elif m := re.fullmatch(r"mstore\(add\(write,(\d+)\),and\(keccak256\(hS,65\),not\(0xffff\)\)\)", text):
            hashes.append((int(m[1]), scratch.pop("L"), scratch.pop("R")))
        elif m := re.fullmatch(r"read:=add\(read,(\d+)\)", text):
            read += int(m[1])
        elif text == "lastCursor:=add(lastCursor,30)":
            cursor += 30
        elif text != "continue" or side != "odd" or s is not body[-1]:
            raise f.error(s, "unexpected frontier operation")
    pair = side == "pair"
    check(read == stride * (2 if pair else 1) and cursor == (0 if pair else 30),
          f"wrong consumption in {side} branch")
    cursors = ["lastCursor", "add(lastCursor,treeBytes)", "add(lastCursor,treeBytes2)"]
    expected = []
    for i in range(lanes):
        lane = 32 * (i + 1)
        a, b = str(lane), str(lane + stride) if pair else cursors[i]
        expected.append((lane, b, a) if side == "odd" else (lane, a, b))
    check(hashes == expected and not scratch, f"wrong {side} hash order in {f.name}")


def frontier(f: Function, lanes: int) -> None:
    asm = next(s for s in f.body if s["nodeType"] == "InlineAssembly")
    walk, *caller = asm["AST"]["statements"]
    stmts = walk["body"]["statements"]
    prefix = ["lethL:=add(hS,1)", "lethR:=add(hS,33)", "lastEnd:=end", "lastCursor:=cursor",
              "ifiszero(levels){leave}"]
    if lanes == 3:
        prefix.append("lettreeBytes2:=add(treeBytes,treeBytes)")
    check([f.compact(x) for x in stmts[:-1]] == prefix, "unexpected frontier initialization")
    levels = stmts[-1]
    head, write, loop, finish = levels["body"]["statements"]
    stride = 32 * (lanes + 1)
    check([f.compact(levels[k]) for k in ("pre", "condition", "post")] ==
          ["{}", "levels", "{levels:=sub(levels,1)}"] and
          [f.compact(x) for x in (head, write, finish)] ==
          ["mstore(lastEnd,not(0))", "letwrite:=first", "lastEnd:=write"],
          "unexpected frontier level")
    check([f.compact(loop[k]) for k in ("pre", "condition", "post")] ==
          ["{letread:=first}", "lt(read,lastEnd)", f"{{write:=add(write,{stride})}}"],
          "unexpected read/write stride")
    load, parent, odd, *even = loop["body"]["statements"]
    node = "node_" if lanes == 1 else "node"
    check([f.compact(x) for x in (load, parent, odd["condition"])] ==
          [f"let{node}:=mload(read)", f"mstore(write,shr(1,{node}))", f"and({node},1)"],
          "unexpected parent index")
    odd_body = odd["body"]["statements"]
    check(odd_body[-1]["nodeType"] == "YulContinue", "odd nodes must skip sibling search")
    branch(f, odd_body, lanes, "odd")
    switch, = [x for x in even if x["nodeType"] == "YulSwitch"]
    test = "sub" if lanes == 1 else "eq"
    check(f.compact(switch["expression"]) == f"{test}(mload(add(read,{stride})),add({node},1))",
          "unexpected sibling test")
    zero, other = switch["cases"]
    check(zero["value"]["value"] == "0" and other["value"] == "default", "unexpected switch")
    for c in (zero, other):
        code = [s for x in even for s in (c["body"]["statements"] if x is switch else [x])]
        branch(f, code, lanes, "pair" if (c is zero) == (test == "sub") else "even")
    check([f.compact(x) for x in caller[:4]] == ["letbuffer:=add(mload(0x40),32)",
          "mstore(buffer,1)", "mstore(add(buffer,32),0)", "mstore(add(buffer,64),0)"],
          "unexpected internal hash domain or padding")


def stride(d: Deployment) -> str:
    frontier(d.functions[MERKLE + "_openCanonicalBatch"], 1)
    frontier(d.functions[MERKLE + "_openCanonicalThree"], 3)
    f = d.functions[MERKLE + "openThreeBatches"]
    init, asm, width, size, nxt, end = f.body[7:13]
    check([f.compact(s) for s in (init, width, size, nxt, end)] == [
        "uint256internalNodes=height", "uint256rowBytes=leafScalars*4",
        "batchBytes=unique*rowBytes+(internalNodes+1-unique)*30", "nextOffset=offset+3*batchBytes",
        'require(nextOffset<=proof.length,"MERKLE_END")'], "unexpected three-batch size")
    loop, = asm["AST"]["statements"]
    check([f.compact(loop[k]) for k in ("pre", "condition", "post")] ==
          ["{letat:=add(frontier,128)letend:=add(frontier,shl(7,unique))}", "lt(at,end)",
           "{at:=add(at,128)}"], "unexpected adjacent key loop")
    x, *steps, finish = loop["body"]["statements"]
    check(f.compact(x) == "letx:=xor(mload(at),mload(sub(at,128)))" and
          f.compact(finish) == "internalNodes:=add(internalNodes,or(highest,gt(shr(highest,x),1)))",
          "unexpected highest-bit input")
    shifts = []
    for i, step in enumerate(steps):
        term = step["value"] if i == 0 else step["value"]["arguments"][1]
        shift, compare = term["arguments"]
        bits = 1 << int(shift["value"], 0)
        limit = compare["arguments"][1]
        value = "x" if i == 0 else "shr(highest,x)"
        rhs = f"shl({shift['value']},gt({value},{limit['value']}))"
        expected = "lethighest:=" + rhs if i == 0 else f"highest:=or(highest,{rhs})"
        check(int(limit["value"], 0) == 2**bits-1 and f.compact(step) == expected,
              "unexpected log2 threshold")
        shifts.append(bits)
    return f"""def highestBit (x : Nat) : Nat :=
  {shifts + [1]}.foldl (fun k n => if x >>> k > 2^n - 1 then k ||| n else k) 0

def stride (height width : Nat) (indices : List Nat) : Nat :=
  let keys := distinct indices
  let internalNodes := (keys.zip keys.tail).foldl
    (fun count (a,b) => count + highestBit (b ^^^ a)) height
  keys.length * (width * 4) + (internalNodes + 1 - keys.length) * 30"""
