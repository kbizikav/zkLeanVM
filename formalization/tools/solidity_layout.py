"""Translate the five section widths and layout checks to natural-number arithmetic."""

from __future__ import annotations

from solidity_ast import Deployment, Function, Node, check, literal, loop, matches

GROUPED = "LeanVmGroupedLogUp."
WIDTHS = ("columns", "shifts", "groups", "helperStart", "claimCount")


def expression(f: Function, n: Node, env: dict[str, str]) -> str:
    def render(part: Node) -> str:
        return expression(f, part, env)

    match n["nodeType"]:
        case "Identifier" | "MemberAccess":
            return env[f.compact(n)]
        case "Literal":
            return literal(n)
        case "TupleExpression":
            item, = n["components"]
            text = render(item)
            return text if text.isdigit() else "(" + text + ")"
        case "Conditional":
            cond = n["condition"]
            if f.compact(cond) == "table==0" and env.get("table", "").isdigit():
                return render(n["trueExpression" if env["table"] == "0" else "falseExpression"])
            return f'if {render(cond)} then {render(n["trueExpression"])} else {render(n["falseExpression"])}'
        case "BinaryOperation":
            left, right = render(n["leftExpression"]), render(n["rightExpression"])
            op = n["operator"]
            if op in {">", ">="}:
                op, left, right = "<" + op[1:], right, left
            symbol = {"==": "=", "<": "<", "<=": "≤", "<<": "<<<", "&&": "&&",
                      "+": "+", "-": "-", "*": "*"}[op]
            return f"{left} {symbol} {right}"
        case "FunctionCall" if n["kind"] == "typeConversion":
            return literal(n)
        case "FunctionCall":
            method = f.target(n)
            check(method.startswith(GROUPED), "unexpected layout call")
            name = method.removeprefix(GROUPED)
            check(name in (*WIDTHS, "max"), "unexpected layout method")
            parts = [render(a) for a in n["arguments"]]
            return name + " " + " ".join(f"({p})" if " " in p else p for p in parts)
    raise f.error(n, "unsupported layout expression")


def width(d: Deployment, name: str) -> str:
    f = d.functions[GROUPED + name]
    ret, = f.body
    arg, = f.ast["parameters"]["parameters"]
    binder = arg["name"]
    text = expression(f, ret["expression"], {binder: binder})
    sep = "\n  " if len(text) > 50 else " "
    return f"def {name} ({binder} : Nat) : Nat :={sep}{text}"


def layout(d: Deployment) -> str:
    f = d.functions[GROUPED + "layoutOf"]
    mem, code, count, bounds, mh, ch, _, tables, memory, init, sort, top, _, base, step, helpers, stack = f.body
    matches(f, mem, "out.memoryLog=dimensions[1]")
    matches(f, code, "out.bytecodeLog=bytecodeLog")
    matches(f, count, "out.variables=variables")
    matches(f, mh, "out.heights[0]=out.memoryLog-3")
    matches(f, ch, "out.heights[1]=bytecodeLog-3")
    load, check_height, save, update = loop(f, tables, "3", "table")
    matches(f, load, "uint256h=dimensions[table+2]")
    matches(f, save, "out.heights[table+2]=h")
    matches(f, update, "maximumTable=max(maximumTable,h)")
    matches(f, init, "for(uint256i;i<5;++i){out.order[i]=i;}")
    inner, = loop(f, sort, "5")
    matches(f, inner, "for(uint256j=i+1;j<5;++j){uint256a=out.order[i];uint256b=out.order[j];"
            "if(out.heights[b]>out.heights[a]||(out.heights[a]==out.heights[b]&&b<a)){"
            "out.order[i]=b;out.order[j]=a;}}")
    matches(f, top, "out.maximum=out.heights[out.order[0]]")
    matches(f, base, "uint256tableOffset=(uint256(2)<<out.memoryLog)+(uint256(1)<<max(maximumTable,bytecodeLog))")
    matches(f, step, "for(uint256i;i<5;++i){uint256kind=out.order[i];uint256h=out.heights[kind];"
            "out.helperOffsets[kind]=helperOffset;helperOffset+=(5*groups(kind))<<h;"
            "if(kind>=2){out.tableOffsets[kind-2]=tableOffset;tableOffset+=columns(kind-2)<<h;}}")
    env = {"out.memoryLog": "d.memoryLog", "bytecodeLog": "d.bytecodeLog", "variables": "n",
           "helperOffset": "d.helpers.2", "tableOffset": "d.offsets.2", "maximumTable": "d.maximumTable"}

    def require(s: Node, **extra: str) -> str:
        return expression(f, f.call(s, "require")["arguments"][0], env | extra)

    tests = [require(bounds)]
    tests.extend(require(check_height, table=str(i), h="d." + table)
                 for i, table in enumerate(("execution", "extension", "poseidon")))
    tests.extend(require(s) for s in (memory, helpers, stack))
    result = "def valid (d : Dimensions) (n : Nat) : Bool :=\n  " + " &&\n  ".join(tests)
    return "\n\n".join([*(width(d, name) for name in WIDTHS), result])
