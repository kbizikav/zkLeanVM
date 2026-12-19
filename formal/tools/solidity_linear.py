"""Read the two packed MDS sums in LeanVmAirLinear.fullRoundPair."""

from __future__ import annotations

from solidity_ast import Deployment, Function, Node, check, literal, matches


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
