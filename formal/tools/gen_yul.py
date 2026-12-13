#!/usr/bin/env python3
"""A contract's optimized Yul (`forge inspect <contract> irOptimized`) as Lean: the code the
contract is deployed with, in the terms of `ZkLeanVM/Evm/Yul.lean`.

    gen_yul.py <contract.yul> <namespace> <out.lean>

Every declaration gets its own variable, numbered within its function (the parameters first),
so blocks are flattened and a loop's initialization goes before it. `memoryguard(x)` is `x`.
"""
import re
import sys

OPS = {"add", "sub", "mul", "div", "mod", "addmod", "mulmod", "lt", "gt", "slt", "sgt", "eq",
       "iszero", "and", "or", "xor", "not", "shl", "shr", "mload", "mstore", "mstore8", "mcopy",
       "keccak256", "calldataload", "calldatasize", "calldatacopy", "returndatasize",
       "returndatacopy", "callvalue", "gas", "staticcall", "pop", "revert"}
TOKEN = re.compile(r'\s+|//[^\n]*|/\*.*?\*/|(hex"[0-9a-fA-F]*"|"(?:[^"\\]|\\.)*"|:=|->|[{}(),:]|'
                   r'[A-Za-z_$][A-Za-z_$0-9.]*|0x[0-9a-fA-F]+|[0-9]+)', re.S)


def tokens(text):
    out, at = [], 0
    while at < len(text):
        m = TOKEN.match(text, at)
        assert m, text[at:at + 40]
        if m.group(1):
            out.append(m.group(1))
        at = m.end()
    return out


def deployed(text):
    """The code of the object a contract is deployed with: the one inside the first."""
    start = text.index('object "', text.index('object "') + 1)
    return text[text.index("code", start):]


class Parser:
    def __init__(self, toks):
        self.t, self.i = toks, 0
        self.funs = {}  # name: (index, params, rets, body tokens' place)
        self.imms = []

    def peek(self):
        return self.t[self.i]

    def take(self, want=None):
        tok = self.t[self.i]
        assert want is None or tok == want, (want, self.t[self.i - 5:self.i + 5])
        self.i += 1
        return tok

    # A first pass: where the functions are, and their numbers.
    def scan(self):
        depth, i = 0, 0
        while i < len(self.t):
            tok = self.t[i]
            if tok == "function":
                self.funs[self.t[i + 1]] = len(self.funs)
            i += 1

    def block(self, scope, fresh, out):
        """The statements of `{ .. }`, appended to `out`; functions defined in it are set
        aside (`self.defs`)."""
        self.take("{")
        scope = dict(scope)
        while self.peek() != "}":
            self.statement(scope, fresh, out)
        self.take("}")

    def names(self):
        out = []
        while True:
            out.append(self.take())
            if self.peek() != ",":
                return out
            self.take(",")

    def statement(self, scope, fresh, out):
        tok = self.peek()
        if tok == "{":
            self.block(scope, fresh, out)
        elif tok == "function":
            self.take()
            name = self.take()
            self.take("(")
            params = [] if self.peek() == ")" else self.names()
            self.take(")")
            rets = []
            if self.peek() == "->":
                self.take()
                rets = self.names()
            count = [0]

            def new(n, inner):
                inner[n] = count[0]
                count[0] += 1
                return inner[n]
            inner = {}
            for p in params + rets:
                new(p, inner)
            body = []
            self.block(inner, lambda n, s: new(n, s), body)
            self.defs[self.funs[name]] = (name, len(params), [inner[r] for r in rets], count[0], body)
        elif tok == "let":
            self.take()
            xs = self.names()
            if self.peek() == ":=":
                self.take()
                e = self.expr(scope)
                out.append(f".set [{', '.join(str(fresh(x, scope)) for x in xs)}] {e}")
            else:
                for x in xs:
                    out.append(f".set [{fresh(x, scope)}] (.lit 0)")
        elif tok == "if":
            self.take()
            c, body = self.expr(scope), []
            self.block(scope, fresh, body)
            out.append(f".cond {c} {listed(body)}")
        elif tok == "switch":
            self.take()
            c, cases, dflt = self.expr(scope), [], []
            while self.peek() in ("case", "default"):
                if self.take() == "case":
                    k, body = literal(self.take()), []
                    self.block(scope, fresh, body)
                    cases.append(f"({k}, {listed(body)})")
                else:
                    self.block(scope, fresh, dflt)
            out.append(f".switch {c} {listed(cases)} {listed(dflt)}")
        elif tok == "for":
            self.take()
            inner = dict(scope)
            self.take("{")
            while self.peek() != "}":
                self.statement(inner, fresh, out)
            self.take("}")
            c, post, body = self.expr(inner), [], []
            self.block(inner, fresh, post)
            self.block(inner, fresh, body)
            out.append(f".loop {c} {listed(post)} {listed(body)}")
        elif tok in ("break", "continue", "leave"):
            out.append({"break": ".brk", "continue": ".cont", "leave": ".leave"}[self.take()])
        elif self.t[self.i + 1] in (",", ":="):
            xs = self.names()
            self.take(":=")
            out.append(f".set [{', '.join(str(scope[x]) for x in xs)}] {self.expr(scope)}")
        else:
            out.append(f".expr {self.expr(scope)}")

    def expr(self, scope):
        tok = self.take()
        if self.peek() != "(":
            if tok in scope:
                return f"(.var {scope[tok]})"
            return f"(.lit {literal(tok)})"
        self.take("(")
        args = []
        while self.peek() != ")":
            args.append(self.expr(scope))
            if self.peek() == ",":
                self.take(",")
        self.take(")")
        if tok == "memoryguard":
            return args[0]
        if tok == "loadimmutable":
            name = self.t[self.i - 2].strip('"')
            if name not in self.imms:
                self.imms.append(name)
            return f"(.imm {self.imms.index(name)})"
        if tok == "return":
            return f"(.op .ret {listed(args)})"
        if tok in OPS:
            return f"(.op .{tok} {listed(args)})"
        assert tok in self.funs, tok
        return f"(.call {self.funs[tok]} {listed(args)})"


def literal(tok):
    if tok.startswith("0x"):
        return str(int(tok, 16))
    if tok.isdigit():
        return tok
    if tok in ("true", "false"):
        return str(int(tok == "true"))
    if tok.startswith('"'):  # a string: its bytes, then zeros to a word
        data = tok[1:-1].encode()
        assert len(data) <= 32 and "\\" not in tok, tok
        return str(int.from_bytes(data.ljust(32, b"\0"), "big"))
    raise ValueError(tok)


def listed(items, width=100):
    return "[" + ", ".join(items) + "]"


def wrapped(text, indent=4, width=100):
    """A long term on lines of about `width`, broken at spaces."""
    out, line = [], ""
    for word in text.split(" "):
        if line and len(line) + len(word) + 1 > width - indent:
            out.append(line)
            line = word
        else:
            line = f"{line} {word}" if line else word
    return ("\n" + " " * indent).join(out + [line])


def main():
    path, namespace, dest = sys.argv[1:]
    text = open(path).read()
    # (the names of the immutables: what the constructor sets them from)
    named = dict(re.findall(r'setimmutable\(\w+, "(\d+)", mload\(/\*\* @src [-\d:]+\s+"(\w+) = ', text))
    p = Parser(tokens(deployed(text)))
    p.scan()
    p.defs = {}
    p.take("code")
    count = [0]

    def fresh(n, scope):
        scope[n] = count[0]
        count[0] += 1
        return scope[n]
    body = []
    p.block({}, fresh, body)
    assert len(p.defs) == len(p.funs)
    out = f"""module

public import ZkLeanVM.Evm.Yul

@[expose] public section

/-!
# `{namespace.split('.')[-1]}`, as deployed

Written by `tools/gen_yul.py` (`./check-all.sh evm`) from the Solidity compiler's optimized Yul.
-/

namespace {namespace}

open ZkLeanVM.Evm

set_option maxRecDepth 65536

"""
    for k in sorted(p.defs):
        name, params, rets, nvars, stmts = p.defs[k]
        out += f"/-- `{name}` -/\ndef f{k} : Fun := ⟨{params}, {rets}, {nvars},\n    {wrapped(listed(stmts))}⟩\n\n"
    out += "def funs : Nat → Option Fun\n"
    out += "".join(f"  | {k} => some f{k}\n" for k in sorted(p.defs)) + "  | _ => none\n\n"
    out += f"def main : List Stmt :=\n    {wrapped(listed(body))}\n\n"
    out += "/-- The functions' names, by number. -/\ndef names : List String :=\n    "
    out += wrapped(listed([f'"{p.defs[k][0]}"' for k in sorted(p.defs)])) + "\n\n"
    out += "/-- The values the constructor fixes, by number: what they are named. -/\n"
    out += "def immutables : List String :=\n    "
    out += listed([f'"{named.get(i, i)}"' for i in p.imms]) + "\n\n"
    out += f"def contract (imm : Nat → Word) : Contract := ⟨{count[0]}, main, funs, imm⟩\n\n"
    out += f"end {namespace}\n"
    open(dest, "w").write(out)


if __name__ == "__main__":
    main()
