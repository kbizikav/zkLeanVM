"""Read the two packed MDS sums in LeanVmAirLinear.fullRoundPair."""

from __future__ import annotations

from solidity_ast import Deployment, Function, Node, check, literal, loop, matches


def products(f: Function, steps: list[Node], dest: str, slot: str) -> str:
    """The two eight-term dot products have one initial add and six updates."""
    def term(n: Node) -> str:
        op = n["functionName"]["name"]
        scale = 1
        if op in ("mul", "shl"):
            factor, n = n["arguments"]
            value = int(literal(factor), 0)
            scale = 1 << value if op == "shl" else value
        check(n["functionName"]["name"] == "mload", "expected MDS scratch load")
        addr, = n["arguments"]
        offset = 0
        if f.compact(addr) != "base":
            check(addr["functionName"]["name"] == "add", "MDS pointer addition")
            base, distance = addr["arguments"]
            matches(f, base, "base")
            offset = int(literal(distance), 0)
        check(offset % 32 == 0 and offset // 32 <= (10 if slot == "t" else 7),
              "MDS scratch read past initialized words")
        coeff = "" if scale == 1 else f"{scale} * "
        loc = f"(i + {offset // 32})" if offset else "i"
        return f"{coeff}{slot} {loc}"

    terms = []
    for i, step in enumerate(steps):
        target, = step["variables" if i == 0 else "variableNames"]
        matches(f, target, dest)
        expr = step["value"]
        check(expr["functionName"]["name"] == "add", "MDS sum must add")
        prev, arg = expr["arguments"]
        if i == 0:
            terms.append(term(prev))
        else:
            matches(f, prev, dest)
        terms.append(term(arg))
    return " + ".join(terms[:4]) + " +\n    " + " + ".join(terms[4:])


def mds(d: Deployment) -> str:
    f = d.functions["LeanVmAirLinear.fullRoundPair"]
    _, assembly = f.body
    _, sbox, pack, bias, modulus, scratch, rc, rounds = assembly["AST"]["statements"]
    matches(f, scratch, "letscratch:=mload(0x40)")
    matches(f, rc, "letrc:=add(add(constants,32),shl(2,offset))")
    build, advance, combine = rounds["body"]["statements"]
    for step, name, count in ((rounds, "round", 2), (build, "j", 8), (combine, "i", 8)):
        matches(f, step["pre"], f"{{let{name}:=0}}")
        matches(f, step["condition"], f"lt({name},{count})")
        matches(f, step["post"], f"{{{name}:=add({name},1)}}")
    matches(f, advance, "rc:=add(rc,64)")
    matches(f, build["body"], "{leta:=sbox(state,rc,j)letb:=sbox(state,rc,add(j,8))"
            "letdst:=add(scratch,shl(5,j))letu:=add(a,b)mstore(dst,u)mstore(add(dst,256),u)"
            "lett:=sub(add(b,p48),a)mstore(add(dst,512),t)mstore(add(dst,1024),t)"
            "mstore(add(dst,768),sub(add(a,p48),b))}")
    code = combine["body"]["statements"]
    matches(f, code[0], "letbase:=add(scratch,shl(5,i))")
    matches(f, code[8], "base:=add(base,512)")
    s = products(f, code[1:8], "s", "u")
    n = products(f, code[9:16], "n", "t")
    dst, lo, hi = code[16:]
    matches(f, dst, "letdst:=add(state,shl(5,i))")
    matches(f, lo, "mstore(dst,pack(sub(add(s,n),p273)))")
    matches(f, hi, "mstore(add(dst,256),pack(sub(add(s,p273),n)))")
    matches(f, bias["variables"][0], "p273")
    matches(f, modulus["variables"][0], "p48")
    matches(f, sbox["body"]["statements"][-1],
            "s:=or(and(v,0xffffffff00000000ffffffff00000000ffffffff),"
            "or(shl(138,and(v,0xffffffff00000000)),shl(116,and(v,0xffffffff000000000000000000000000))))")
    matches(f, pack["body"], "{letp:=0x7f000001letlane:=0x3ffffffffffw:=shr(1,w)"
            "out:=or(or(or(shl(224,mod(and(shr(128,w),lane),p)),shl(192,mod(shr(212,w),p))),"
            "or(shl(160,mod(and(shr(64,w),lane),p)),shl(128,mod(and(shr(170,w),lane),p)))),"
            "shl(96,mod(and(w,lane),p)))}")
    return f"""def p48 : Word := {literal(modulus["value"])}

def p273 : Word := {literal(bias["value"])}

def pair (x : Nat → Word) (i : Nat) : Word × Word :=
  let u := fun k => x (k % 8) + x (k % 8 + 8)
  let t := fun k => x ((k + 8) % 16) + p48 - x (k % 16)
  let s := {s}
  let n := {n}
  (s + n - p273, s + p273 - n)

def gather (w : Word) : EF :=
  let a := w.toNat / 2
  ⟨natToF (a / 2^128 % 2^42), natToF (a / 2^212), natToF (a / 2^64 % 2^42),
   natToF (a / 2^170 % 2^42), natToF (a % 2^42)⟩"""


def post_column(f: Function, stmt: Node, stride: bool = False) -> int:
    arg = f.call(stmt, "LeanVmUnchecked.get")["arguments"][1]
    start = arg["leftExpression"]
    if stride:
        start = start["leftExpression"]
    return int(literal(start), 0)


def poseidon(d: Deployment) -> str:
    f = d.functions["LeanVmAir.poseidonConstraints"]
    constants, state, load, pairs, rc, matrix, partial, cubes, final, post, finish, feed, lo, hi, out = (
        f.body[2]["statements"][17:])
    matches(f, constants, "bytesmemoryconstants=C.values()")
    matches(f, state, "uint256[16]memorystate")
    start = post_column(f, load)
    matches(f, load, f"for(uint256i;i<16;++i){{_set(state,i,U.get(flat,{start}+i));}}")
    update, next_ = loop(f, pairs, "2", "r")
    matches(f, update, "state=_fullRoundPair(state,constants,C.INITIAL+r*32)")
    first = post_column(f, next_, stride=True)
    last = post_column(f, post)
    for step, index in ((next_, f"{first}+r*16"), (post, str(last))):
        matches(f, step, "for(uint256i;i<16;++i){uint256post=U.get(flat," + index +
                "+i);_zero(e,_get(state,i).sub(post));_set(state,i,post);}")
    matches(f, rc, "for(uint256i;i<16;++i){_set(state,i,_get(state,i).add("
            "E.fromBase(_constant(constants,C.SPARSE_FIRST_RC+i))));}")
    matches(f, matrix, "state=_matrix(state,constants,C.SPARSE_M_I)")
    cells = post_column(f, cubes)
    matches(f, partial, f"uint256[20]memorycubes=Linear.partialRounds(state,flat,{cells},constants,"
            "C.SPARSE_SCALAR_RC,C.SPARSE_FIRST_ROW,C.SPARSE_V)")
    matches(f, cubes, "for(uint256r;r<20;++r){_zero(e,_get(cubes,r).sub(U.get(flat," + str(cells) + "+r)));}")
    matches(f, final, "state=_fullRoundPair(state,constants,C.FINAL)")
    matches(f, finish, "state=_fullRoundPair(state,constants,C.FINAL+32)")
    matches(f, feed, "uint256feedforward=ONE.sub(U.get(flat,9))")
    matches(f, lo, "uint256gateLo=ONE.sub(U.get(flat,3))")
    matches(f, hi, "uint256gateHi=ONE.sub(U.get(flat,4)).sub(U.get(flat,3))")
    matches(f, out, "for(uint256i;i<8;++i){uint256difference=_get(state,i).add("
            f"feedforward.mul(U.get(flat,{start}+i))).sub(U.get(flat,94+i));"
            "_zero(e,i<4?difference:gateLo.mul(difference));"
            "_zero(e,gateHi.mul(_get(state,8+i).sub(U.get(flat,102+i))));}")
    return f"""def poseidon (flat betaEq : List EF) : List EF := Id.run do
  let slice := fun base n => (List.range n).map fun i => flat.getD (base + i) 0
  let mut out := poseidonHeader flat betaEq
  let mut state := slice {start} 16
  for r in [0:2] do
    state := Mds.round (Mds.round state (Fin.ofNat 8 (2*r))) (Fin.ofNat 8 (2*r+1))
    let post := slice ({first} + 16*r) 16
    out := out ++ List.zipWith (· - ·) state post
    state := post
  state := List.zipWith (· + ·) state (row Constants.sparseFirst)
  state := Constants.matrix.map fun m => dotProduct state (row m)
  for r in [0:20] do
    let cell := flat.getD ({cells}+r) 0
    out := out ++ [cube (state.headD 0) - cell]
    let first := if r < 19 then cell + const (Constants.scalars.getD r 0) else cell
    let rest := state.drop 1
    state := dotProduct (first :: rest) (row (Constants.firstRow.getD r [])) ::
      List.zipWith (fun x v => x + first*v) rest (row (Constants.tail.getD r []))
  state := Mds.round (Mds.round state 4) 5
  let post := slice {last} 16
  out := out ++ List.zipWith (· - ·) state post
  state := Mds.round (Mds.round post 6) 7
  let feedforward := 1 - flat.getD 9 0
  let gateLo := 1 - flat.getD 3 0
  let gateHi := 1 - flat.getD 4 0 - flat.getD 3 0
  for i in [0:8] do
    let diff := state.getD i 0 + feedforward * (slice {start} 16).getD i 0 - (slice 94 8).getD i 0
    out := out ++ [if i < 4 then diff else gateLo * diff,
      gateHi * (state.getD (i+8) 0 - (slice 102 8).getD i 0)]
  pure out"""
