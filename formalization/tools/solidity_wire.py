"""Normalize the inline assembly encoders and decoders into Wire layouts.

The writer cursor counts full ABI words plus a formal sum of opaque payload
sizes. The reader retains every offset load as a path. Only Lean resolves
these paths against the writer, including the values of all relative offsets.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import TypeAlias

from solidity_ast import Deployment, Function, Node, check, nodes

WORD = 32
Shape: TypeAlias = str | tuple["Shape", ...]


def shape(d: Deployment, typ: str) -> Shape:
    if typ.startswith("struct "):
        return tuple(shape(d, field.rsplit(" ", 1)[0]) for field in d.layouts[typ[7:]])
    if m := re.fullmatch(r"(.+)\[(\d+)\]", typ):
        return (shape(d, m[1]),) * int(m[2])
    check(typ in {"uint256", "bool", "bytes32", "bytes", "uint256[]"}, "unsupported type " + typ)
    return typ


@dataclass(frozen=True)
class Ptr:
    space: str
    slot: int = 0
    # Either the preceding payloads (writer), or the path to a tuple (reader).
    prefix: tuple[int, ...] = ()

    def shift(self, n: int) -> Ptr:
        check(n % WORD == 0, f"unaligned displacement {n}")
        return Ptr(self.space, self.slot + n // WORD, self.prefix)


@dataclass(frozen=True)
class Field:
    idx: int
    typ: str

    @property
    def dynamic(self) -> bool:
        return self.typ in {"bytes", "uint256[]"}


@dataclass(frozen=True)
class Relative:
    start: Ptr
    stop: Ptr


@dataclass(frozen=True)
class Read:
    address: Ptr


@dataclass(frozen=True)
class Size:
    field: Field


Value: TypeAlias = int | Ptr | Field | Relative | Read | Size
Env: TypeAlias = dict[str, Value]


def advance(p: Ptr, f: Field) -> Ptr:
    return Ptr(p.space, p.slot + 1, p.prefix + (f.idx,))


def add(x: Value, y: Value) -> Value:
    match x, y:
        case int(), int():
            return x + y
        case Ptr(), int():
            return x.shift(y)
        case Ptr(), Size(field):
            return advance(x, field)
        case Ptr("wire", 0, path), Read(Ptr("wire", k, parent)) if path == parent:
            return Ptr("wire", 0, path + (k,))
        case Ptr("wire", 0, ()), Ptr("calldata", n, path):
            return Ptr("wire", n, path)
    raise ValueError(f"unsupported address addition {x}, {y}")


class Assembly:
    def __init__(self, fn: Function) -> None:
        self.fn = fn
        self.mem: dict[Ptr, Value] = {}
        self.functions: dict[str, Node] = {}
        self.inputs: list[Field] = []
        self.paths: list[str] = []

    def input(self, t: Shape, name: str) -> Value:
        p = Ptr(name)
        if isinstance(t, tuple):
            for i, part in enumerate(t):
                self.mem[p.shift(i * WORD)] = self.input(part, f"{name}.{i}")
            return p
        f = Field(len(self.inputs), t)
        self.inputs.append(f)
        if not f.dynamic:
            return f
        self.mem[p] = f
        return p

    def load(self, p: Value) -> Value:
        if isinstance(p, Ptr):
            if p in self.mem:
                return self.mem[p]
            if p.space == "wire":
                return Read(p)
        raise ValueError(f"read outside the input or uninitialized memory: {p}")

    def store(self, p: Value, v: Value) -> None:
        if not isinstance(p, Ptr) or p.space not in {"dst", "wire", "scratch"}:
            raise ValueError(f"unexpected write address {p}")
        check(p not in self.mem, f"aliased write at {p}")
        self.mem[p] = v

    def output(self, t: Shape, v: Value) -> None:
        if isinstance(t, tuple):
            if not isinstance(v, Ptr):
                raise ValueError(f"expected tuple pointer, got {v}")
            for i, part in enumerate(t):
                self.output(part, self.load(v.shift(i * WORD)))
            return
        dynamic = t in {"bytes", "uint256[]"}
        if not dynamic and isinstance(v, Read):
            v = v.address
        elif not dynamic or not isinstance(v, Ptr):
            raise ValueError(f"expected field {t}, got {v}")
        check(v.space == "wire" and v.slot >= 0, f"unexpected output address {v}")
        kind = {"bytes": "bytes", "uint256[]": "array"}.get(t, "scalar")
        self.paths.append(f"⟨{list(v.prefix)}, {v.slot}, .{kind}⟩")

    def expr(self, n: Node, env: Env) -> Value:
        if n["nodeType"] == "YulLiteral":
            return int(n["value"], 0)
        if n["nodeType"] == "YulIdentifier":
            return env[n["name"]]
        if self.fn.compact(n) == "add(0x20,and(add(mload(buffer),31),not(31)))":
            f = self.load(env["buffer"])
            if isinstance(f, Field) and f.typ == "bytes":
                return Size(f)
        if self.fn.compact(n) == "add(0x20,shl(5,mload(a)))":
            f = self.load(env["a"])
            if isinstance(f, Field) and f.typ == "uint256[]":
                return Size(f)
        check(n["nodeType"] == "YulFunctionCall", "expected assembly expression")
        op = n["functionName"]["name"]
        args = [self.expr(x, env) for x in n["arguments"]]
        match op, args:
            case "mload", [p]:
                return self.load(p)
            case "add", [x, y]:
                return add(x, y)
            case "sub", [Ptr() as p, Ptr() as q]:
                return Relative(q, p)
            case "sub", [Ptr() as p, int(k)]:
                # Calldata arguments start four bytes past the selector.
                return p if k == 4 and p.space == "calldata" else p.shift(-k)
            case "mul", [int(x), int(y)]:
                return x * y
            case "lt", [int(x), int(y)]:
                return int(x < y)
            case "mstore", [p, v]:
                self.store(p, v)
                return 0
            case "mcopy", [Ptr() as dest, Ptr() as src, int(count)] if count % WORD == 0:
                for i in range(0, count, WORD):
                    field = self.load(src.shift(i))
                    check(isinstance(field, Field) and not field.dynamic, "expected static word")
                    self.store(dest.shift(i), field)
                return 0
            case "mcopy", [Ptr() as dest, Ptr() as src, Size(f)]:
                check(self.load(src) == f, "payload and length originate from different fields")
                self.store(dest, f)
                return 0
        if op in self.functions:
            fn = self.functions[op]
            local = {p["name"]: v for p, v in zip(fn["parameters"], args, strict=True)}
            self.run(fn["body"]["statements"], local)
            ret, = fn["returnVariables"]
            return local[ret["name"]]
        raise self.fn.error(n, "unsupported assembly expression " + self.fn.compact(n))

    def run(self, code: list[Node], env: Env) -> None:
        for s in code:
            match s["nodeType"]:
                case "YulFunctionDefinition":
                    self.functions[s["name"]] = s
                case "YulVariableDeclaration" | "YulAssignment":
                    v, = s.get("variables", s.get("variableNames"))
                    env[v["name"]] = self.expr(s["value"], env)
                case "YulExpressionStatement":
                    self.expr(s["expression"], env)
                case "YulForLoop":
                    self.run(s["pre"]["statements"], env)
                    for _ in range(6):
                        if self.expr(s["condition"], env) == 0:
                            break
                        self.run(s["body"]["statements"], env)
                        self.run(s["post"]["statements"], env)
                    else:
                        raise self.fn.error(s, "unexpected loop bound in ABI head")
                case "YulIf" if self.fn.compact(s["body"]) == "{revert(0,0)}":
                    # A failed bounds check has no successful return to simulate.
                    pure = {"gt", "add", "shl"}
                    check(all(n["functionName"]["name"] in pure for n in nodes(s["condition"])
                              if n["nodeType"] == "YulFunctionCall"), "impure bounds check")
                case _:
                    raise self.fn.error(s, "unsupported assembly statement")

    def layout(self, end: Value) -> list[str]:
        p = Ptr("dst")
        positions: dict[Ptr, int] = {}
        values: list[Value] = []
        while p != end:
            positions[p] = len(values)
            v = self.load(p)
            values.append(v)
            p = advance(p, v) if isinstance(v, Field) and v.dynamic else p.shift(WORD)
        check(len(values) == sum(a.space == "dst" for a in self.mem), "writes past return buffer")
        positions[p] = len(values)
        items = []
        for v in values:
            if isinstance(v, Relative):
                items.append(f".rel {positions[v.start]} {positions[v.stop]}")
            elif isinstance(v, int) and v % WORD == 0:
                items.append(f".offset {v // WORD}")
            elif isinstance(v, Field):
                items.append(f".{'block' if v.dynamic else 'word'} {v.idx}")
            else:
                raise ValueError(f"unexpected ABI payload {v}")
        return items


def expect(a: Assembly, code: list[Node], lines: list[str]) -> None:
    check(len(code) == len(lines), f"{a.fn.name}: unexpected assembly length")
    for s, line in zip(code, lines, strict=True):
        if a.fn.compact(s) != line:
            raise a.fn.error(s, "unexpected memory setup or return")


def claims(d: Deployment) -> tuple[list[str], list[str]]:
    t = shape(d, "struct LeanVmGroupedExecution.Claimed")
    enc = Assembly(d.functions["LeanVmExecutionClaims.returnClaimed"])
    asm, = enc.fn.body
    code = asm["AST"]["statements"]
    expect(enc, [code[2], code[-1]], ["letr:=mload(0x40)", "return(r,sub(at,r))"])
    env: Env = {"claimed": enc.input(t, "claimed"), "r": Ptr("dst")}
    enc.run(code[:2] + code[3:-1], env)
    wire = enc.layout(env["at"])

    dec = Assembly(d.functions["LeanVmGroupedTerminalVerifier.claimProof"])
    code = dec.fn.body[2]["AST"]["statements"]
    expect(dec, code[6:11], [
        "iflt(returndatasize(),0x3e0){revert(0,0)}",
        "returndatacopy(raw,0,returndatasize())",
        "claimed:=add(raw,and(add(returndatasize(),31),not(31)))",
        "letlayout:=add(claimed,0xe0)",
        "mstore(0x40,add(layout,0x100))",
    ])
    env = {"raw": Ptr("wire"), "claimed": Ptr("scratch"), "layout": Ptr("scratch", 7)}
    dec.run(code[11:], env)
    dec.output(t, env["claimed"])
    check({p.slot for p in dec.mem if p.space == "scratch"} == set(range(15)),
          "unexpected size of decoded claim head")
    return wire, dec.paths


def static_width(t: Shape) -> int:
    if isinstance(t, str):
        return 0 if t in {"uint256[]", "bytes"} else 1
    parts = [static_width(part) for part in t]
    return sum(parts) if all(parts) else 0


def constraints(d: Deployment) -> tuple[list[str], list[str]]:
    enc = Assembly(d.functions["LeanVmGroupedExecution.evaluate"])
    selector, asm = enc.fn.body
    code = asm["AST"]["statements"]
    expect(enc, [selector, *code[1:4], *code[-3:]], [
        "bytes4selector=ILeanVmConstraints.evaluate.selector",
        "letbuffer:=mload(0x40)", "mstore(buffer,selector)", "letargs:=add(buffer,4)",
        "ifiszero(staticcall(gas(),constraints,buffer,sub(at,buffer),0,0x20))"
        "{returndatacopy(buffer,0,returndatasize())revert(buffer,returndatasize())}",
        "ifiszero(eq(returndatasize(),0x20)){revert(0,0)}", "result:=mload(0)",
    ])
    ins = enc.fn.ast["parameters"]["parameters"][1:]
    types = [arg["typeDescriptions"]["typeString"] for arg in ins]
    fields = [shape(d, typ) for typ in types]
    env: Env = {arg["name"]: enc.input(t, arg["name"]) for arg, t in zip(ins, fields, strict=True)}
    env["args"] = Ptr("dst")
    enc.run([code[0]] + code[4:-3], env)
    wire = enc.layout(env["at"])

    dec = Assembly(d.functions["LeanVmConstraints.evaluate"])
    code = dec.fn.body[4]["AST"]["statements"]
    expect(dec, [*code[2:8], dec.fn.body[-1]], [
        "letm:=mload(0x40)", "letsize:=sub(calldatasize(),4)", "calldatacopy(m,4,size)",
        "letend:=add(m,size)", "l:=and(add(end,31),not(31))", "mstore(0x40,add(l,0x320))",
        "returnGrouped.evaluate(l,c,h,p)",
    ])
    # solc has already resolved top-level calldata offsets. A dynamic
    # array's .offset points past its length word.
    params = dec.fn.ast["parameters"]["parameters"]
    check(types == [a["typeDescriptions"]["typeString"] for a in params],
          "constraints argument types disagree")
    env = {"l": Ptr("scratch"), "m": Ptr("wire"), "end": Ptr("end")}
    slot = 0
    for arg, t in zip(params, fields, strict=True):
        check(arg["storageLocation"] == "calldata", "expected calldata argument")
        width = static_width(t)
        name = arg["name"]
        if width:
            env[name] = Ptr("calldata", slot)
        elif t == "uint256[]":
            env[name + ".offset"] = Ptr("calldata", 1, (slot,))
        else:
            env[name] = Ptr("calldata", 0, (slot,))
        slot += width or 1
    dec.run(code[:2] + code[8:], env)
    for name, t in zip(("l", "c", "h", "p"), fields, strict=True):
        dec.output(t, env[name])
    check({p.slot for p in dec.mem if p.space == "scratch"} == set(range(25)),
          "unexpected size of decoded constraints head")
    return wire, dec.paths


def declaration(name: str, ty: str, items: list[str]) -> str:
    lines: list[str] = []
    line = "  ["
    for i, item in enumerate(items):
        if len(line) + len(item) > 94:
            lines.append(line.rstrip())
            line = "   "
        line += item + (", " if i + 1 < len(items) else "]")
    return "\n".join([f"def {name} : {ty} :=", *lines, line])


def codecs(d: Deployment) -> str:
    out = []
    for name, (wire, paths) in (("reply", claims(d)), ("evaluation", constraints(d))):
        out.append(declaration(name, "Layout", wire))
        out.append(declaration(name + "Reads", "List Path", paths))
    return "\n\n".join(out)
