"""Lower the fixed loops in LeanVmAir to expressions over EF.

Only the index calculations run in Python. All arithmetic on witness-derived
values, including multiplication by base constants, is emitted into Lean.
"""

from __future__ import annotations

from solidity_ast import Deployment, Function, Node, check

AIR = "LeanVmAir."


class Arithmetic:
    def __init__(self, fn: Function) -> None:
        self.fn = fn
        self.locals = {"ONE": "1"}
        self.arrays: dict[str, list[str]] = {}
        self.counter: dict[str, int] = {}
        self.lets: list[str] = []
        self.used: set[str] = set()
        self.out: list[str] = []

    def index(self, n: Node) -> int:
        match n["nodeType"]:
            case "Literal":
                return int(n["value"].replace("_", ""), 0)
            case "Identifier":
                return self.counter[n["name"]]
            case "Conditional":
                return self.index(self.branch(n))
            case "BinaryOperation" if n["operator"] == "+":
                return self.index(n["leftExpression"]) + self.index(n["rightExpression"])
        raise self.fn.error(n, "unsupported index")

    def branch(self, n: Node) -> Node:
        cond = n["condition"]
        if cond.get("operator") != "==":
            raise self.fn.error(n, "expected equality on an index")
        same = self.index(cond["leftExpression"]) == self.index(cond["rightExpression"])
        return n["trueExpression" if same else "falseExpression"]

    def load(self, name: str, i: int) -> str:
        if name in self.arrays:
            return self.arrays[name][i]
        if name in {"flat", "shift", "betaEq"}:
            return f"{name}.getD {i} 0"
        raise ValueError(f"expected array, got {name}")

    def scalar(self, n: Node) -> str:
        match n["nodeType"]:
            case "Identifier":
                return self.locals[n["name"]]
            case "Conditional":
                return self.scalar(self.branch(n))
            case "IndexAccess":
                return self.load(n["baseExpression"]["name"], self.index(n["indexExpression"]))
            case "FunctionCall":
                op = self.fn.target(n).split("(")[0]
                args = n["arguments"]
                if op in {"LeanVmUnchecked.get", AIR + "_get"}:
                    return self.load(args[0]["name"], self.index(args[1]))
                if op == "KoalaBearExt5.fromBase":
                    return f"const {self.index(args[0])}"
                if op == AIR + "_double":
                    return f"twice ({self.scalar(args[0])})"
                if len(args) == 2 and op in {"KoalaBearExt5.add", "KoalaBearExt5.sub",
                                             "KoalaBearPackedField.mul"}:
                    symbol = {"add": "+", "sub": "-", "mul": "*"}[op.split(".")[-1]]
                    return f"({self.scalar(args[0])} {symbol} {self.scalar(args[1])})"
                lhs = self.scalar(n["expression"]["expression"])
                if op == "KoalaBearExt5.square":
                    return f"({lhs} * {lhs})"
                if op == "KoalaBearExt5.mulBase":
                    return f"({lhs} * const {self.index(args[0])})"
                symbol = {"KoalaBearExt5Shared.add": "+", "KoalaBearExt5Shared.sub": "-",
                          "KoalaBearPackedField.mul": "*"}[op]
                return f"({lhs} {symbol} {self.scalar(args[0])})"
        raise self.fn.error(n, "unsupported AIR operation")

    def bind(self, name: str, value: str) -> str:
        # A later array update must not change an already emitted constraint.
        while name in self.used:
            name += "'"
        self.used.add(name)
        self.lets.append(f"let {name} := {value}")
        return name

    def store(self, name: str, i: int, value: str) -> None:
        self.arrays[name][i] = self.bind(f"{name}{i}", value)

    def assign(self, name: str, n: Node) -> None:
        if n["nodeType"] == "FunctionCall" and self.fn.target(n) == AIR + "_quinticProduct":
            a, b = [", ".join(self.arrays[x["name"]]) for x in n["arguments"]]
            var = self.bind(name, f"quinticMul [{a}] [{b}]")
            self.arrays[name] = [f"{var}.getD {i} 0" for i in range(5)]
        else:
            self.locals[name] = self.bind(name, self.scalar(n))

    def statement(self, s: Node) -> None:
        match s["nodeType"]:
            case "ForStatement":
                init = s["initializationExpression"]
                var = init["declarations"][0]["name"]
                cond = s["condition"]
                check("initialValue" not in init and cond["operator"] == "<" and
                      cond["leftExpression"]["name"] == var and
                      self.fn.compact(s["loopExpression"]) == "++" + var, "unexpected AIR loop")
                last = self.index(cond["rightExpression"])
                check(last <= 16, "unexpected array width")
                for i in range(last):
                    self.counter[var] = i
                    for child in s["body"]["statements"]:
                        self.statement(child)
                del self.counter[var]
                return
            case "VariableDeclarationStatement":
                var, = s["declarations"]
                if "initialValue" in s:
                    self.assign(var["name"], s["initialValue"])
                else:
                    length = self.index(var["typeName"]["length"])
                    check(length in (3, 5), "unexpected AIR array")
                    self.arrays[var["name"]] = ["0"] * length
                return
            case "ExpressionStatement":
                e = s["expression"]
                if e["nodeType"] == "Assignment" and e["operator"] == "=":
                    lhs = e["leftHandSide"]
                    rhs = e["rightHandSide"]
                    if lhs["nodeType"] == "IndexAccess":
                        self.store(lhs["baseExpression"]["name"],
                                   self.index(lhs["indexExpression"]), self.scalar(rhs))
                    else:
                        self.assign(lhs["name"], rhs)
                    return
                op = self.fn.target(e).split("(")[0]
                args = e["arguments"]
                if op == AIR + "_set":
                    self.store(args[0]["name"], self.index(args[1]), self.scalar(args[2]))
                    return
                check(args[0]["name"] == "e", "unexpected AIR destination")
                if op == AIR + "_bus":
                    check(args[1]["name"] == "betaEq", "unexpected bus weights")
                    m, domain, a, b, c = [self.scalar(v) for v in args[2:]]
                    self.out.extend([m, f"bus betaEq ({domain}) ({a}) ({b}) ({c})"])
                    return
                if op == AIR + "_bool":
                    value = self.scalar(args[1])
                    self.out.append(f"({value} * (1 - {value}))")
                    return
                if op == AIR + "_zero":
                    self.out.append(self.scalar(args[1]))
                    return
        raise self.fn.error(s, "unsupported AIR statement")

    def compile(self, name: str, *, header: bool = False) -> str:
        _, start, block, end = self.fn.body
        width = self.index(self.fn.call(start, AIR + "_start")["arguments"][0])
        self.fn.call(end, AIR + "_finish")
        for s in block["statements"]:
            if header and self.fn.calls(s, "LeanVmPoseidonAirConstants.values"):
                break
            self.statement(s)
        check(len(self.out) == (12 if header else width), "incorrect AIR result length")
        params = "flat betaEq" if header else "flat shift betaEq"
        code = [f"def {name} ({params} : List EF) : List EF :=", *self.lets]
        code.append("[" + ",\n   ".join(self.out) + "]")
        return "\n  ".join(code)


def arithmetic(d: Deployment) -> str:
    def source(name: str) -> str:
        f = d.functions[AIR + name]
        return f.compact(f.ast["body"])

    check(source("_double") == "{returnvalue.add(value);}" and
          source("_bool") == "{_zero(e,value.mul(ONE.sub(value)));}" and
          source("_bus") == "{_zero(e,multiplicity);_zero(e,U.get(betaEq,0).mul(a).add("
          "U.get(betaEq,1).mul(b)).add(U.get(betaEq,2).mul(c)).add(U.get(betaEq,15).mul(domain)));}",
          "check AIR helpers")
    execution = Arithmetic(d.functions[AIR + "executionConstraints"]).compile("execution")
    extension = Arithmetic(d.functions[AIR + "extensionConstraints"]).compile("extension")
    poseidon = Arithmetic(d.functions[AIR + "poseidonConstraints"]).compile("poseidonHeader", header=True)
    return "\n\n".join((execution, extension, poseidon))


def constants(d: Deployment) -> str:
    f = d.functions["LeanVmPoseidonAirConstants.values"]
    words = f.body[0]["expression"]["hexValue"]
    values = [int(words[i:i+8], 16) for i in range(0, len(words), 8)]
    sections = [
        ("INITIAL", "initial", 64, 1),
        ("FINAL", "final", 64, 1),
        ("SPARSE_FIRST_RC", "sparseFirst", 16, 1),
        ("SPARSE_M_I", "matrix", 16, 16),
        ("SPARSE_SCALAR_RC", "scalars", 19, 1),
        ("SPARSE_FIRST_ROW", "firstRow", 16, 20),
        ("SPARSE_V", "tail", 16, 20),
    ]
    check(len(words) % 8 == 0, "expected four-byte AIR constants")
    result = []
    for key, name, width, rows in sections:
        offset = d.constants["LeanVmPoseidonAirConstants." + key]
        chunk = values[offset:offset + width * rows]
        check(len(chunk) == width * rows, f"truncated AIR constants: {key}")
        table = []
        for i in range(0, len(chunk), width):
            row = chunk[i:i+width]
            parts = [", ".join(map(str, row[j:j+8])) for j in range(0, width, 8)]
            table.append("[" + ",\n    ".join(parts) + "]")
        if rows == 1:
            result.append(f"def {name} : List Nat :=\n  {table[0]}")
        else:
            body = ",\n   ".join(table)
            result.append(f"def {name} : List (List Nat) :=\n  [{body}]")
    return "\n\n".join(result)
