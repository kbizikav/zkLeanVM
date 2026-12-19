#!/usr/bin/env python3
"""Contracts' optimized Yul (`forge build --extra-output-files irOptimized`) as Lean: the code the
contracts are deployed with, in the terms of `ZkLeanVM/Evm/Yul.lean`.

    gen_yul.py <out.lean> <Name>=<contract.yul> ...

A function is a definition of its name (`$` as `_`) and is called by its number, among all the
contracts' functions: one that several contracts have (the same text, calling the same) is
written once. Every
declaration gets its own variable, numbered within its function (the parameters first),
so blocks are flattened and a loop's initialization goes before it; a `switch` is a chain of
`if`s on a variable of its own. `memoryguard(x)` is `x`.
"""
import re
import sys

OPS = {"add", "sub", "mul", "div", "mod", "addmod", "mulmod", "lt", "gt", "slt", "sgt", "eq",
       "iszero", "and", "or", "xor", "not", "shl", "shr", "mload", "mstore", "mstore8", "mcopy",
       "keccak256", "calldataload", "calldatasize", "calldatacopy", "returndatasize",
       "returndatacopy", "callvalue", "gas", "staticcall", "pop", "revert", "caller",
       "address", "chainid", "timestamp", "extcodesize", "sload", "sstore", "call",
       "log0", "log1", "log2", "log3", "log4"}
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
    def scan(self) -> None:
        # Nested objects carry their own functions, sometimes with the same names.
        depth = 0
        for i, tok in enumerate(self.t):
            if tok == "{":
                depth += 1
            elif tok == "}":
                depth -= 1
                if depth == 0:
                    return
            elif tok == "function":
                name = self.t[i + 1]
                if name in self.funs:
                    raise ValueError(f"Duplicate Yul function {name}")
                self.funs[name] = len(self.funs)
        raise ValueError("Unterminated deployed Yul object")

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
            out.append(f".ite {c} {listed(body)} []")
        elif tok == "switch":
            self.take()
            # a chain of `if`s on a variable of its own
            c, cases, chain = self.expr(scope), [], []
            at = fresh(f"switch {self.i}", scope)
            out.append(f".set [{at}] {c}")
            while self.peek() in ("case", "default"):
                if self.take() == "case":
                    k, body = literal(self.take()), []
                    self.block(scope, fresh, body)
                    cases.append((k, body))
                else:
                    self.block(scope, fresh, chain)
            for k, body in reversed(cases):
                chain = [f".ite (.op .eq [(.var {at}), (.lit {k})]) {listed(body)} {listed(chain)}"]
            out += chain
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


def parse(path):
    """A contract's deployed code: its functions by their number in it, its own statements,
    the number of its variables, its immutables' names."""
    text = open(path).read()
    # (the names of the immutables: what the constructor sets them from)
    named = dict(re.findall(r'setimmutable\(\w+, "(\d+)", mload\(/\*\* @src [-\d:]+\s+"(\w+) = ', text))
    # With no source annotation on the constructor's load, use the public getter.
    for name, key in re.findall(
            r'/\*\* @src [-\d:]+\s+"\w+ public immutable (\w+)" \*/ loadimmutable\("(\d+)"\)', text):
        if named.setdefault(key, name) != name:
            raise ValueError(f"Conflicting immutable {key}")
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
    return p.defs, body, count[0], [named.get(i, i) for i in p.imms]


CALL = re.compile(r"\(\.call (\d+) \[")


def main():
    dest, contracts = sys.argv[1], [c.split("=") for c in sys.argv[2:]]
    funs = {}  # a function's text, its calls by the callees' texts: (number, name, its Lean)
    taken = {"funs"}
    out = f"""module

public import ZkLeanVM.Evm.Yul

@[expose] public section

/-!
# The terminal verifier's contracts, as deployed

Written by `tools/gen_yul.py` (`./check-all.sh evm`) from the Solidity compiler's optimized Yul.
A function that several contracts have is here once, and the contracts share one table of
functions (`funs`): each calls only its own.
-/

namespace ZkEvm

open ZkLeanVM.Evm

set_option maxRecDepth 65536

"""
    mains = ""
    for contract, path in contracts:
        defs, body, nvars, imms = parse(path)
        texts = {}

        def number(k):
            """The function's number among all the contracts' (it is written out when first met)."""
            if k not in texts:
                name, params, rets, nvars, stmts = defs[k]
                lean = CALL.sub(lambda c: f"(.call {number(int(c.group(1)))} [", listed(stmts))
                texts[k] = f"⟨{params}, {rets}, {nvars},\n    {wrapped(lean)}⟩"
                if texts[k] not in funs:
                    # Optimizer-generated IDs change even for unrelated source edits.
                    base = re.sub(r"_\d{4,}$", "", re.sub(r"\W", "_", name))
                    lean_name = next(n for n in [base] + [f"{base}_{c}" for c in "bcdefghijklmnopqrstuvwxyz"]
                                     if n not in taken)
                    taken.add(lean_name)
                    funs[texts[k]] = (len(funs), name, lean_name)
            return funs[texts[k]][0]
        for k in sorted(defs):
            number(k)
        main_ = CALL.sub(lambda c: f"(.call {number(int(c.group(1)))} [", listed(body))
        mains += f"namespace {contract}\n\ndef main : List Stmt :=\n    {wrapped(main_)}\n\n"
        mains += "/-- The values the constructor fixes, by number: what they are named. -/\n"
        mains += "def immutables : List String :=\n    " + listed([f'"{i}"' for i in imms]) + "\n\n"
        mains += f"def contract (imm : Nat → Word) : Contract := ⟨{nvars}, main, funs, imm⟩\n\n"
        mains += f"end {contract}\n\n"
    for text, (k, name, lean) in funs.items():
        out += f"/-- `{name}` -/\ndef {lean} : Fun := {text}\n\n"
    out += "def funs : Nat → Option Fun\n"
    out += "".join(f"  | {k} => some {lean}\n" for k, _, lean in funs.values()) + "  | _ => none\n\n"
    open(dest, "w").write(out + mains + "end ZkEvm\n")


if __name__ == "__main__":
    main()
